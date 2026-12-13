"""Regenerate the snapshot hashes from the current contents of Git-tracked files."""
from hashlib import sha256
from pathlib import Path
import subprocess

root = Path(__file__).resolve().parents[1]
paths = subprocess.check_output(["git", "ls-files", "-z"], cwd=root).decode("utf-8").split("\0")
lines = []
for name in sorted(p for p in paths if p and p != "SHA256SUMS"):
    if "\n" in name or "\\" in name:
        raise ValueError(f"Unsupported filename {name!r}")
    lines.append(f"{sha256((root / name).read_bytes()).hexdigest()}  {name}\n")
(root / "SHA256SUMS").write_bytes("".join(lines).encode("utf-8"))
