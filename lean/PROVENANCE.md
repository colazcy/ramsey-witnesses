# Graph sources and changes

The starting graphs are from Poojan Vachharajani, *New lower bounds for
classical Ramsey numbers*, version 1.0.1, 27 December 2026.
[Source release](https://github.com/pj-mathematician/ramsey-lower-bounds/tree/v1.0.1)
and [results with file digests](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/results.tsv).
Copyright 2026 Poojan Vachharajani. See [the accompanying Apache 2.0 license](SEED_LICENSE).

All five graphs here are **modified constructions**. We keep the original
vertices in order and preserve the induced graph on them. We append one
vertex for each chosen independent centre, connect it to the blocks above
the centre's closed neighbourhood and match the appended vertices in
consecutive pairs. Each linked recipe gives the centre order, the base,
the original source path and the original graph6 SHA-256. The edge sets of
the resulting larger graphs are specified independently by
[CappedPaper.Rules](Capped/Rules.lean).

| t | Original graph6 | Original order | Added | Resulting order | Source and centres | Public graph list |
|---|---|---:|---:|---:|---|---|
| 16 | [R8_16_n966.g6](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/graphs/R8_16_n966.g6) | 966 | 10 | 976 | [recipe](graphs/r8_16/recipe.json) | [R(8,16)](https://www.ramseygraphs.org/cell/8/16) |
| 17 | [R8_17_n1092.g6](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/graphs/R8_17_n1092.g6) | 1092 | 11 | 1103 | [recipe](graphs/r8_17/recipe.json) | [R(8,17)](https://www.ramseygraphs.org/cell/8/17) |
| 18 | [R8_18_n1260.g6](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/graphs/R8_18_n1260.g6) | 1260 | 12 | 1272 | [recipe](graphs/r8_18/recipe.json) | [R(8,18)](https://www.ramseygraphs.org/cell/8/18) |
| 20 | [R8_20_n1533.g6](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/graphs/R8_20_n1533.g6) | 1533 | 14 | 1547 | [recipe](graphs/r8_20/recipe.json) | [R(8,20)](https://www.ramseygraphs.org/cell/8/20) |
| 21 | [R8_21_n1701.g6](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/graphs/R8_21_n1701.g6) | 1701 | 15 | 1716 | [recipe](graphs/r8_21/recipe.json) | [R(8,21)](https://www.ramseygraphs.org/cell/8/21) |

On 30 December 2026, the largest submissions in the “Graphs on file”
sections of the five linked pages had the original orders in this table.
Each carried the repository's `NOT CHECKED` flag. This observation concerns
the graph lists on that date. The repository's review status, a claim of
priority and the exact values of the Ramsey numbers are outside the proofs.

## Relation to previous proofs

* The [source note, sections 1 and 2](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/NOTE.md)
  gives the block construction, the three-vertex bound on a clique supported
  by independent blocks, and the m + 5 bound for chains of at least five blocks.
* The twelve ordered patterns already occur in
  [Pat8.lean](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/lean/SqPack/T13/Opus/Pat8.lean).
  Reading its `t0` through `t11` in order gives patterns
  2, 3, 5, 8, 4, 1, 11, 10, 9, 7, 12, 6 in the numbering used here.
  [PatKernel.lean](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/lean/SqPack/T13/Opus/PatKernel.lean)
  describes the forced-edge method. The present Lean project rechecks the
  pattern family and all five bases without importing the source project.
* For the capped graphs this project proves both directions of the
  criterion, the cutoff at ten centres, the exact optimum at every chain
  length, and the lower bounds for the enlarged graphs. The proofs do not
  assume any of the numerical conclusions in the source dataset.
* [Foundation.lean](Capped/Foundation.lean) adapts the Ramsey property,
  existence argument and lower-triangular graph representation from
  Mayank Kejriwal's SmallRamsey files `Ramsey`, `RamseySmall`, `RamseySearch`,
  `RamseyTable` and `RamseyWitness`. Copyright 2026 Mayank Kejriwal.
  See [the accompanying MIT license](SMALL_RAMSEY_LICENSE).

## Integrity

The five graph6 records, full matrices and recipes in `graphs` match the
fifteen files in the original v1.0.0 witness archive. The full distribution
includes the same files under `results/capped_lifts`. From its root, run
`bash tools/check_files.sh` to compare both sets byte for byte. The standalone
Lean project contains all the inputs needed to check the proofs.

The archive's `SHA256SUMS` lists the distributed files except for the
manifest itself. The separate “Proof and graph inputs SHA256” in the
verification log covers the ordered Lean module sources, the two audit
files and the 15 graph inputs, using the algorithm in `verify.py`.
It is independent of documentation, timestamps and the verification log.
