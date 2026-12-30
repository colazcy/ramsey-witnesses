# Five Ramsey graphs with Lean 4 proofs

Each graph below has clique number 7 and independence number t − 1.
Its order gives a lower bound on the two-colour Ramsey number R(8,t).
The last column links to the original graph before the extension.

| Bound | Vertices | Edges | Added | graph6 | Original graph |
|---|---:|---:|---:|---|---|
| R(8,16) ≥ 977 | 976 | 191357 | 10 | [r8_16](results/capped_lifts/r8_16/witness.g6) | [8-16-966-1](https://www.ramseygraphs.org/graph/8-16-966-1) |
| R(8,17) ≥ 1104 | 1103 | 243626 | 11 | [r8_17](results/capped_lifts/r8_17/witness.g6) | [8-17-1092-1](https://www.ramseygraphs.org/graph/8-17-1092-1) |
| R(8,18) ≥ 1273 | 1272 | 313893 | 12 | [r8_18](results/capped_lifts/r8_18/witness.g6) | [8-18-1260-1](https://www.ramseygraphs.org/graph/8-18-1260-1) |
| R(8,20) ≥ 1548 | 1547 | 452599 | 14 | [r8_20](results/capped_lifts/r8_20/witness.g6) | [8-20-1533-1](https://www.ramseygraphs.org/graph/8-20-1533-1) |
| R(8,21) ≥ 1717 | 1716 | 545650 | 15 | [r8_21](results/capped_lifts/r8_21/witness.g6) | [8-21-1701-1](https://www.ramseygraphs.org/graph/8-21-1701-1) |

We extend five of Poojan Vachharajani's ordered 21-point lifts. Choose a
maximum independent set in the base graph and add one vertex per centre.
Connect it to every vertex in the blocks over the centre and its neighbours.
Pair the new vertices consecutively, leaving the last one unmatched if needed.
The [general theorem](lean/Capped/Paper.lean) characterizes when the resulting
graph avoids both forbidden sets. For this construction the first successful
case needs ten centres.

**Version 2.0.0 adds the formal proofs.** The five labelled graphs, full
adjacency matrices and recipes are unchanged from the v1.0.0 witness archive.
No priority claim is made.

## Read the proof

* [English proof note](docs/CappedLifts.pdf) · [中文证明](lean/ProofNotes.pdf)
* [Five inequalities](lean/Capped/Five.lean) — `CappedKernelFive.all_five`
* [Exact graph parameters](lean/Capped/Exact.lean) and [edge counts](lean/Capped/Edges.lean)
* [All fifteen files](lean/FullMatrix.lean) — `CappedKernelFive.all_certificates`
* [Lean project guide](lean/README.md) and [reference run](lean/verification.log)

## Check the files

Run these commands from the repository root on 64-bit Linux with Bash,
GNU coreutils, `cmp` and Python 3.10 or newer.

```sh
bash tools/check_files.sh
```

This checks the Lean distribution's manifest and compares its inputs byte for
byte with the graphs at their original paths. Python then reconstructs the
graphs and checks all 4,559,210 unordered vertex pairs. For independent
searches in C++ and Python, see [the graph checks](results/capped_lifts/README.md).

## Replay the Lean proofs

Use Git and a full Lean 4.37.1 installation with Lake and the Lean checker
sources. Mathlib and its dependencies are pinned. The initial cache download
can be large.

```sh
cd lean
lake exe cache get
python3 verify.py --matrices --replay
```

With dependencies in place the reference run took about 21 minutes.
It compiled and replayed 66 modules, checked 115 axiom reports and rejected
eight damaged inputs. The proof uses only `propext`, `Classical.choice` and
`Quot.sound` as axioms. See the [replay instructions](lean/README.md) for
stack limits, memory requirements and the option to reuse a local Mathlib.

## Sources

Poojan Vachharajani's [version 1.0.1](https://doi.org/10.5281/zenodo.25695017)
supplies the seed graphs, the ordered lift, the twelve patterns and a bound
for long chains. The Lean foundations adapt work by Mayank Kejriwal.
[Provenance](lean/PROVENANCE.md) describes the changes and credits.
The upstream [Apache 2.0](lean/SEED_LICENSE) and
[MIT](lean/SMALL_RAMSEY_LICENSE) notices are included.

Codex assisted with the mathematical derivations, formalization, verification
and writing.

To rebuild the English note with Typst 0.15.1, run
`typst compile --creation-timestamp 1798588800 docs/CappedLifts.typ docs/CappedLifts.pdf`.
