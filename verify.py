#!/usr/bin/env python3
"""Build a clean set of Lean modules, audit dependencies and replay the proofs."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
SRC = ROOT / "src"
AGGREGATE = "ArnoldAll"
LEAN = ["lean", "-j2", "-DwarningAsError=true"]


def source_graph():
    """Check the flat module list and resolve local imports before compiling."""
    names = (ROOT / "modules.txt").read_text(encoding="utf-8").splitlines()
    if not names or any(not re.fullmatch(r"[A-Za-z][A-Za-z0-9_]*", m) for m in names):
        raise SystemExit("Expected one simple module name per line in modules.txt")
    modules = set(names) | {AGGREGATE}
    files = {p.relative_to(SRC).as_posix() for p in SRC.rglob("*.lean")}
    if len(modules) != len(names) + 1 or files != {m + ".lean" for m in modules}:
        raise SystemExit("The module list is duplicated or differs from the source tree.")
    dependencies = {}
    for module in sorted(modules):
        code = (SRC / (module + ".lean")).read_text(encoding="utf-8")
        # A quick text check supplements the kernel dependency checks. The auditor
        # mentions 'axiom' in its diagnostic messages.
        forbidden = r"sorryAx|sorry|admit|native_decide|unsafe|implemented_by"
        if module != AGGREGATE:
            forbidden += r"|axiom"
        if re.search(r"\b(" + forbidden + r")\b", code):
            raise SystemExit("Inspect forbidden proof markers in " + module)
        imports = []
        for line in code.splitlines():
            if not re.match(r"^\s*import\b", line):
                continue
            match = re.fullmatch(r"import ([A-Za-z0-9_.]+) *", line)
            if not match:
                raise SystemExit(f"Use one module per import line in {module}: {line}")
            name = match.group(1)
            if not name.startswith(("Mathlib.", "Lean.")):
                imports.append(name)
        dependencies[module] = set(imports)
        missing = dependencies[module] - modules
        if missing:
            raise SystemExit(f"Missing local imports in {module}: {sorted(missing)}")
        if module == AGGREGATE:
            if sorted(imports) != sorted(names):
                raise SystemExit("The aggregate import differs from modules.txt")
            audit = re.search(r"let project : Array Name := #\[([^]]*)\]", code)
            if not audit or sorted(re.findall(r"`(\w+)", audit[1])) != sorted(names):
                raise SystemExit("The aggregate axiom audit differs from modules.txt")
    return names, dependencies


def run_lean(arguments, env, cwd=ROOT):
    process = subprocess.run(
        LEAN + arguments, cwd=cwd, env=env, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, encoding="utf-8",
    )
    if process.returncode or "PANIC" in process.stdout or "sorryAx" in process.stdout:
        raise RuntimeError(f"Lean failed for {arguments}\n{process.stdout}")
    return process.stdout


def verify(build, workers):
    names, dependencies = source_graph()
    version = subprocess.check_output(["lean", "--version"], encoding="utf-8").strip()
    if "version 4.24.0," not in version:
        raise SystemExit("Expected Lean 4.24.0. Found " + version)
    print(version, flush=True)
    print("Rebuilding", len(names), "modules from source, then auditing the combined import.", flush=True)
    env = os.environ.copy()
    # Resolve relative Lake paths before compiling in src/. Ignore this project's
    # usual Lake output even if someone previously ran 'lake build'.
    paths = [Path(p).resolve() for p in env.get("LEAN_PATH", "").split(os.pathsep) if p]
    local = (ROOT / ".lake/build/lib/lean").resolve()
    env["LEAN_PATH"] = os.pathsep.join([str(build)] + [str(p) for p in paths if p != local])
    env["LEAN_NUM_THREADS"] = "2"

    def compile_one(module):
        args = ["-o", str(build / (module + ".olean")), module + ".lean"]
        return run_lean(args, env, SRC)

    pending = set(dependencies)
    outputs = {}
    jobs = {}
    with ThreadPoolExecutor(max_workers=workers) as pool:
        while pending or jobs:
            for module in sorted(pending):
                if dependencies[module] <= outputs.keys():
                    pending.remove(module)
                    jobs[pool.submit(compile_one, module)] = module
            if not jobs:
                raise RuntimeError("Cyclic imports")
            for future in wait(jobs, return_when=FIRST_COMPLETED).done:
                module = jobs.pop(future)
                outputs[module] = future.result()
                print(f"[{len(outputs)}/{len(dependencies)}] {module} passed", flush=True)
    for module in names + [AGGREGATE]:
        if outputs[module].strip():
            print(outputs[module].strip(), flush=True)
    audit = re.search(r"Checked (\d+) distinct theorem declarations .* in (\d+) project modules\.",
                      outputs[AGGREGATE])
    if not audit or int(audit[2]) != len(names) or not int(audit[1]):
        raise SystemExit("Missing or incomplete aggregate audit")
    listing = run_lean(["Statements.lean"], env)
    if listing != (ROOT / "Statements.txt").read_text(encoding="utf-8"):
        raise SystemExit("The statement listing differs from Statements.txt")
    print("Checked the statement listing against Statements.txt", flush=True)
    print("Beginning second kernel check", flush=True)
    replay = run_lean(["--run", "ReplayProofs.lean", str(build)], env)
    print(replay, end="", flush=True)
    if f"Kernel replay passed. Audited {audit[1]} theorem declarations," not in replay:
        raise SystemExit("The two theorem audits did not agree.")
    print("PASS   compilation, aggregate import, kernel replay and axiom checks", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--workers", type=int, default=2, help="concurrent Lean processes")
    args = parser.parse_args()
    if args.workers < 1:
        parser.error("--workers must be positive")
    with tempfile.TemporaryDirectory(prefix="arnold-") as directory:
        verify(Path(directory).resolve(), args.workers)


if __name__ == "__main__":
    main()
