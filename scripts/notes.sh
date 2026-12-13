#!/usr/bin/env bash
# Typeset all documents twice for references. Keep auxiliary files in build/.
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build/notes
for source in notes/*.tex; do
    stem=$(basename "$source" .tex)
    for pass in 1 2; do
        printf 'Typesetting %s, pass %s\n' "$source" "$pass"
        pdflatex -halt-on-error -no-shell-escape -interaction=nonstopmode \
          -output-directory=build/notes "$source" > "build/notes/$stem.console" ||
          { tail -n 40 "build/notes/$stem.console"; exit 1; }
    done
    cp "build/notes/$stem.pdf" notes/
done
