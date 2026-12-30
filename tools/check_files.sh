#!/usr/bin/env bash
# Check the self-contained Lean distribution and the two copies of each graph.
set -euo pipefail
cd "$(dirname -- "${BASH_SOURCE[0]}")/.."
(cd lean && sha256sum --check --strict --quiet SHA256SUMS)
for t in 16 17 18 20 21; do
  for name in recipe.json witness.g6 witness.matrix; do
    cmp "results/capped_lifts/r8_$t/$name" "lean/graphs/r8_$t/$name"
  done
done
echo 'Lean manifest verified. All 15 files match the original witness paths.'
python3 lean/tools/check_graphs.py
