# Lean proofs for five entries in Arnold’s Problems

This repository gives machine-checked proofs for five questions from [*Arnold’s Problems*](https://doi.org/10.1007/b138219) and several extensions. Each entry below links to its Lean statement. The [four-page overview](notes/Arnold-verification.pdf) summarizes the results, and the [proof guide](GUIDE.md) connects the two manuscripts to the source files.

| Entry | Main result | Start reading |
| --- | --- | --- |
| 1987–14 | Smooth nonquadric bodies with algebraic cut volumes. For this family the minimum degree in volume is 12 for planes meeting the interior and 14 for all planes. | [Existence](src/TubeAnswer.lean) · [Sharp degrees](src/TubeMinimum.lean) |
| 1992–5 | Two holomorphic germs with finite multiplicity for every nonempty positive word and arbitrarily fast growth along a subsequence. | [Analytic theorem](src/GermsAnalytic.lean) · [Higher dimensions](src/GermsLocal.lean) |
| 1996–21 | A complete irreversible analytic flow whose reversible time maps occur exactly at rationals with odd reduced denominator. | [Flow](src/FlowEuclidean.lean) · [Times](src/Times.lean) |
| 2001–3(a) | Connected components at all real degrees. For index one, the sign distinguishes two components whenever that index occurs. | [Index criterion](src/LowIndex.lean) · [Classification](src/HyperbolicAll.lean) |
| 2002–3 | Above degree one the Hessian cross index determines the connected component. | [Cartesian statement](src/HyperbolicPlane.lean) · [Null lines](src/HyperbolicLines.lean) |

## Run the full check

Use Git, Bash, Python 3.9 or later, and [Elan](https://github.com/leanprover/elan) on Linux, macOS or Windows with WSL. From the repository root, run

```bash
bash scripts/check.sh --workers 2
```

The first run needs internet access and several gigabytes of free space. [lean-toolchain](lean-toolchain) selects Lean 4.24.0. [lake-manifest.json](lake-manifest.json) pins mathlib v4.24.0 and all eight transitive packages to Git commits. The script asks Lake for the external modules used here, then rebuilds all project proofs in a new temporary directory. No Python packages are required. On a smaller machine use `--workers 1`.

A successful run ends with

```text
PASS   compilation, aggregate import, kernel replay and axiom checks
```

The [recorded run](verification.log) checked **183 proof modules and 2,697 distinct theorem declarations**, including generated helpers. The [GitHub Actions workflow](.github/workflows/verify.yml) runs the full check on pushes, pull requests and manual dispatch. The Actions tab shows the result for each commit.

## What to inspect

1. Read the [formal statements and selected definitions](Statements.txt) next to the [tube manuscript](notes/Arnold-1987-14.pdf) or the [flow, Hessian and multiplicity manuscript](notes/Arnold-problems.pdf). For a specific claim, use the [page-by-page guide](GUIDE.md) or [module index](INDEX.md).
2. Inspect [the aggregate audit](src/ArnoldAll.lean). It checks the transitive axiom dependencies of every project theorem. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. A proof placeholder using `sorryAx` fails.
3. Inspect the [driver](verify.py) and [kernel replay](ReplayProofs.lean). The driver compares Lean’s output for [Statements.lean](Statements.lean) with the recorded listing. It then initializes a fresh environment with the external dependencies and asks the same Lean kernel to recheck the project declarations. Both audits must agree on the theorem count. The [guide](GUIDE.md) details the treatment of compiler-generated declarations.

The formal proofs sometimes take different routes from the notes. Reviewers should check whether each definition and theorem expresses the intended mathematical question. Historical priority remains unverified. The convex case 1990–27 and the polynomial questions 2001–3(b) and 2002–4 are outside this project.

## Other ways to review

After the first successful setup, repeat the full check without requesting the cache again.

```bash
lake env python3 verify.py --workers 2
```

For a persistent editor build and a direct look at the statement listing, run

```bash
lake build ArnoldAll
lake env lean Statements.lean
```

To check the recorded file hashes on Linux, run `sha256sum -c SHA256SUMS`. File hashes check the snapshot. Lean checks the proofs.

## Documents and feedback

The three PDFs have matching [LaTeX sources](notes). With a full TeX Live installation, use `bash scripts/notes.sh` to rebuild them. Typesetting is optional for checking the proofs.

This material was developed with AI assistance. For a reproducible reference, include the Git commit, the problem number and the fully qualified Lean theorem name. [Review guidance](CONTRIBUTING.md) explains how to report build failures or differences between a theorem and the corresponding text.
