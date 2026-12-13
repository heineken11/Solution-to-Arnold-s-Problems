# Reviewing the proofs

A useful review identifies one precise claim. Give the commit hash from `git rev-parse HEAD`, the Arnold problem number, the manuscript page and the fully qualified Lean name. The [guide](GUIDE.md) maps the pages to source files.

## Mathematical feedback

Please describe the hypothesis or conclusion in question. Include a counterexample, a missing case or a suggested Lean statement when available. For a priority question, include a bibliographic reference and the relevant theorem or page.

For example, when reviewing 1987–14 distinguish a polynomial identity in all raw coefficients from a relation at one fixed hyperplane. When reviewing 1992–5 specify whether the words use inverse letters. These choices affect the mathematical claim.

## Build failures

Include the operating system, output of `lean --version` and `lake --version`, the command you ran and the first error. Redact access tokens and private paths. On a machine with limited RAM, try `bash scripts/check.sh --workers 1`. The current run uses a temporary project build and may reuse external mathlib files.

## Changing a proof

- Keep one local module per file in `src/` and one import per line. A new module also needs entries in `modules.txt`, the roots of `lakefile.toml`, and the imports and audit list in `src/ArnoldAll.lean`.
- If a public statement intentionally changes, review the output of `lake env lean Statements.lean` after `lake build ArnoldAll`. Explain the change before updating `Statements.txt`.
- Run `bash scripts/check.sh --workers 2` and check its exit status. Update the record if the proof snapshot changes. Keep the report and guide consistent with the results.
- Stage the reviewed files, run `python3 scripts/checksums.py` and stage `SHA256SUMS`. The script reads the files listed by Git from the current working tree. Review the final diff before committing.
