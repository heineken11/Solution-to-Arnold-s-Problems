#!/usr/bin/env bash
# Run from any directory. Only precompiled external dependencies are reused.
set -euo pipefail
cd "$(dirname "$0")/.."
export MATHLIB_NO_CACHE_ON_UPDATE=1
export PYTHONUTF8=1
lake --version
# Request just the direct mathlib imports and their transitive dependencies.
imports=$(awk '/^import Mathlib\./ {print $2}' src/*.lean | LC_ALL=C sort -u)
if [[ -z "$imports" ]]; then
    echo "No mathlib imports found" >&2
    exit 1
fi
# Module names consist of dotted identifiers. Preserve one name per argument.
modules=()
while IFS= read -r name; do modules+=("$name"); done <<< "$imports"
lake exe cache get "${modules[@]}"
lake env python3 verify.py "$@"
