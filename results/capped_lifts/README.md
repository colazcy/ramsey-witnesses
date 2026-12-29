# New lower bounds from capped 21-block lifts

The main certificate is the 976-vertex graph in `r8_16`.  Its exact checks
give `omega(G)=7` and `omega(complement(G))=15`, hence

```
R(8,16) >= 977.
```

The same construction gives four further certificates that also exceed the
largest public graph currently listed in their cells.

| target | order | lower bound | current public order | gain in order |
|---|---:|---:|---:|---:|
| R(8,16) | 976 | 977 | 966 | 10 |
| R(8,17) | 1103 | 1104 | 1092 | 11 |
| R(8,18) | 1272 | 1273 | 1260 | 12 |
| R(8,20) | 1547 | 1548 | 1533 | 14 |
| R(8,21) | 1716 | 1717 | 1701 | 15 |
| R(8,22) | 1885 | 1886 | 1932 | not claimed |

The seed graphs are the 21-block ordered lifts in P. Vachharajani's public
repository.  For each seed, choose an independent set of `t-6` base points.
Add one new vertex for each chosen base point.  The new vertex is adjacent to
every vertex in a base block joined to its centre and to every vertex in its
own centre block.  The new vertices are paired by a matching.  The resulting
matrix and graph6 record are stored in each `r8_t/` directory.

## Independent checks

`check_capped_lifts.cpp` is a standalone exact checker.  It decodes graph6,
checks the matrix entry by entry, proves the blue bound through the quotient
and a finite 21-label dynamic program, and checks the red side with an exact
bitset branch-and-bound search over all possible first-block orbits.

The recorded runs are `r8_t/verify.txt`.  The executable is rebuilt by the
reproduction script.  A second implementation is
`tools/check_capped_lifts_independent.py`.  It repeats the graph6 and matrix
checks, recomputes the quotient and label dynamic program, and performs its
own integer-bitset Tomita search.  Its completed logs are
`r8_16/audit_python.txt`, `r8_17/audit_python.txt`, `r8_18/audit_python.txt`,
`r8_20/audit_python.txt`, and `r8_21/audit_python.txt`.  The default replay
checks the main certificate.  Use `bash results/capped_lifts/reproduce.sh
--all-python` to rerun the independent Python pass on all five claimed cells.

## Baseline comparison

The Ramsey Graph Repository pages were reread on 2026-12-29.  They list
orders 966, 1092, 1260, 1533, and 1701 as the newest submitted constructions
in the five cells claimed here.  Those entries are marked not yet machine
checked.  The new certificates exceed those orders by 10, 11, 12, 14, and
15 vertices.  The same pages now list a 1932-vertex (8,22) submission, so
the 1885-vertex `r8_22` file is retained only as a checked auxiliary example.
Links and the exact comparison are in `baselines.tsv`.
The reproduction script pins the six downloaded seed files by SHA-256 before
building anything, so a later change to the upstream `main` branch fails
explicitly instead of silently changing the certificate.

No priority claim is made for the seed graphs.  The new operation and the
certificates in this directory are the contribution of this work.
