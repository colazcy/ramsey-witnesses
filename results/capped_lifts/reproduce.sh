#!/usr/bin/env bash
set -euo pipefail
ROOT="$(cd "$(dirname "$0")/../.." && pwd)"
cd "$ROOT"
python3 tools/build_capped_lifts.py 16 17 18 20 21
mkdir -p .build
cxx=.build/check_capped_lifts
g++ -O3 -std=c++20 tools/check_capped_lifts.cpp -o "$cxx"
for t in 16 17 18 20 21; do
  d="results/capped_lifts/r8_${t}"
  b=$(python3 -c "import json; print(json.load(open('$d/recipe.json'))['old_order']//21)")
  "$cxx" "$d/witness.matrix" "$d/witness.g6" "$b" 8 "$t" | tee "$d/verify.txt"
  python3 tools/check_capped_lifts_independent.py \
    "$d/witness.matrix" "$d/witness.g6" "$b" 8 "$t" | tee "$d/audit_python.txt"
done
