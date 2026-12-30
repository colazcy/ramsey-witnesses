#!/usr/bin/env bash
# Rebuild each graph separately from the published files and check both encodings.
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/../.."

case "$#:${1-}" in
  0:|1:--all-python) run_python=yes ;;
  1:--cpp-only) run_python=no ;;
  *) echo "Usage: bash results/capped_lifts/reproduce.sh [--all-python | --cpp-only]" >&2
     exit 2 ;;
esac

mkdir -p .build
work=$(mktemp -d .build/capped.XXXXXXXX)
trap 'rm -rf -- "$work"' EXIT
python3 tools/build_capped_lifts.py --dest "$work"
for t in 16 17 18 20 21; do
  for name in recipe.json witness.g6 witness.matrix; do
    cmp "results/capped_lifts/r8_$t/$name" "$work/r8_$t/$name"
  done
done
echo 'Reconstructed all 15 files byte for byte.'

g++ -O3 -std=c++20 tools/check_capped_lifts.cpp -o "$work/check"
for t in 16 17 18 20 21; do
  d="results/capped_lifts/r8_$t"
  b=$(python3 -c 'import json, sys; print(len(json.load(sys.stdin)["base"]))' < "$d/recipe.json")
  "$work/check" "$d/witness.matrix" "$d/witness.g6" "$b" 8 "$t"
  if [[ $run_python == yes ]]; then
    python3 tools/check_capped_lifts_independent.py \
      "$d/witness.matrix" "$d/witness.g6" "$b" 8 "$t"
  fi
done
