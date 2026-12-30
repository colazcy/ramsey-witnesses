# Five Ramsey lower bounds from capped 21-point lifts

This is a standalone Lean 4 project. The five lower bounds are a single closed
theorem in [Capped/Five.lean](Capped/Five.lean). [FullMatrix.lean](FullMatrix.lean)
connects them to all fifteen files in [graphs](graphs). A five-page
[proof in Chinese](ProofNotes.pdf) explains the construction and the cutoff at
ten new vertices.

| Graph | Base order | Centres | Order | Edges | Clique number | Independence number | Bound |
|---|---:|---:|---:|---:|---:|---:|---|
| [r8_16](graphs/r8_16) | 46 | 10 | 976 | 191357 | 7 | 15 | R(8,16) ≥ 977 |
| [r8_17](graphs/r8_17) | 52 | 11 | 1103 | 243626 | 7 | 16 | R(8,17) ≥ 1104 |
| [r8_18](graphs/r8_18) | 60 | 12 | 1272 | 313893 | 7 | 17 | R(8,18) ≥ 1273 |
| [r8_20](graphs/r8_20) | 73 | 14 | 1547 | 452599 | 7 | 19 | R(8,20) ≥ 1548 |
| [r8_21](graphs/r8_21) | 81 | 15 | 1716 | 545650 | 7 | 20 | R(8,21) ≥ 1717 |

The orders, edge counts, clique numbers and independence numbers are exact
for these graphs. The conclusions about Ramsey numbers are lower bounds.
No priority claim is assumed or proved.

## Reproduce the proofs

Use 64-bit Linux, Git, Python 3.10 or newer, and a full distribution of
Lean 4.37.1 with Lake and the bundled Lean checker sources. The toolchain is
specified by [lean-toolchain](lean-toolchain). With Elan on the path, run
these commands from the unpacked project root.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
python3 verify.py --matrices --replay
```

The initial Mathlib download is separate from verification. This project pins
Mathlib at `58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`. The manifest also pins
its dependencies. Keep the files and LF line endings intact. If the same
Mathlib revision is already built in a local Git checkout, the following
command reuses it and needs no project-local dependency installation.

```sh
python3 verify.py --mathlib /path/to/mathlib4 --matrices --replay
```

Expect `PASS  66 modules, 115 axiom checks, 5 Ramsey bounds`, followed by the
elapsed time. The reference run is in [verification.log](verification.log).
The reference run used one Lean worker and took 1,281.65 seconds
(21 min 22 s) on 64-bit Linux with dependencies already installed.
The highest recorded child-process RSS was 6,735.3 MiB (6.58 GiB).
Allow headroom for the OS and the file cache.
The script raises the soft stack limit for the full text proofs to 3 GiB.
A lower hard limit will prevent that stage from running. Disable any shell
timeout shorter than the intended run. The checker output can be quiet for
several minutes during a replay.

For a shorter check, `python3 verify.py --replay` covers all five numerical
theorems, graph6 and recipe text, and the general theorem in 55 modules.
In this mode Python still compares the full matrices. Use `--matrices` for
the Lean proof of every ASCII matrix character as well. Without `--replay`,
Lean still checks every new proof at compilation. The extra replay runs
LeanChecker on the compiled project declarations in a second pass.

For interactive work after installing dependencies, the corresponding Lake
commands are

```sh
export LEAN_NUM_THREADS=1
lake --wfail build Capped FullMatrix
lake env lean Audit.lean
lake env lean FullAudit.lean
```

The verification script always starts with an empty project object directory,
including when graph files have changed. Plain `lake build` targets only
`Capped` and can reuse previous build artifacts.

## What to inspect

| Question | Lean entry point |
|---|---|
| What does R(s,t) mean? | [RamseyProp, ramsey, ramseyProp_exists, lt_ramsey](Capped/Foundation.lean) |
| Where are the five inequalities? | [CappedKernelFive.all_five](Capped/Five.lean) |
| What are the adjacency rules in ordinary graph notation? | [CappedPaper.Rules](Capped/Rules.lean) |
| What characterizes all successful lifts of this kind? | [CappedPaper.criterion and CappedPaper.lower_bound](Capped/Paper.lean) |
| How does the criterion apply to the five bases? | [CappedTheory.five_from_bases](Capped/BaseCases.lean) |
| Which vertices attain the two graph parameters? | [CappedKernelFive.r8_16_exact and its four counterparts](Capped/Exact.lean) |
| How are edges counted? | [CappedKernelFive.edgeFinset_card_triangle](Capped/Edges.lean) |
| How are both graph formats tied to the rules? | [CappedKernelFive.Certificate.rules_iff_files](FullMatrix/Certificates.lean) |
| Where is the joint theorem for all 15 files? | [CappedKernelFive.all_certificates](FullMatrix.lean) |

For example, the declarations for the largest case include
`CappedKernelRed.r8_21_patterns`, `CappedKernelQ21.checked`,
`CappedKernelFive.r8_21_witness`, `CappedKernelFive.r8_21_exact`,
`CappedKernelFive.r8_21_edges`, `CappedKernelFive.r8_21_lower` and
`CappedKernelFive.r8_21_certificate`. Substitute 16, 17, 18 or 20 for 21 in
these names to inspect the other cases.

## Construction and proof

Let B be a graph on the ordered vertices 0 through b−1. Choose z ≥ 1 distinct
pairwise nonadjacent centres, in any specified order. Put t = z + 6. Replace
each vertex u by 21 vertices numbered 21u + x, with x modulo 21. Within a
block the label difference must be coprime to 21 for an edge to occur.
For u < v, an edge of B joins both blocks completely. Otherwise the pair
(u,x), (v,y) is an edge exactly when y−x belongs to D = {3,6,7,12,14} modulo
21. Add vertices numbered 21b + i. Vertex i of this new part joins every
block in the closed neighbourhood of centre i. Pair the new vertices
consecutively, leaving the last one unpaired for odd z.

The lift G avoids an 8-clique and a t-point independent set **if and only if**
z ≥ 10, the centres are a maximum independent set of B, and B is triangle-free
and avoids the twelve ordered patterns. An embedding must preserve order
and all required edges. It need not be induced. The proof works for arbitrary
ordered bases and does not assume that the input graphs came from a search.

* **Cliques.** [RedBlocks](Capped/RedBlocks.lean) bounds the contribution of
  pairwise nonadjacent blocks by three. [RedReduce](Capped/RedReduce.lean)
  eliminates new vertices and repeated blocks in an 8-clique. In the remaining
  case a failure of the forward difference rule forces a base edge. After
  normalizing the first label to zero, [Words](Capped/Words.lean) counts exactly
  36 words, three per pattern. [RedLabels](Capped/RedLabels.lean) proves coverage,
  [RedPatterns](Capped/RedPatterns.lean) checks each base, and
  [RedIff](Capped/RedIff.lean) lifts any pattern or triangle to an 8-clique.
* **Quotients.** Each occupied block maps to one quotient vertex. Sending
  each new vertex to its centre preserves nonedges and is injective on
  independent sets. [Search](Capped/Search.lean) proves correctness of the
  checked projections and the branching interpreter. [Q20](Capped/Q20.lean)
  and [Q21](Capped/Q21.lean) check the two largest instances, with 82,889 and
  213,360 branch nodes respectively. [Independence](Capped/Independence.lean)
  also proves equality of the quotient and base independence numbers.
* **Independent sets.** [OptionCount](Capped/OptionCount.lean) counts the 410
  independent label subsets, including the empty set. [ChainExtraction](Capped/ChainExtraction.lean)
  constructs a `ChainCertificate` from any independent set.
  [Chain](Capped/Chain.lean) verifies 62 rows and 1,526 transitions and proves
  the sharp score for every length m. It is zero for m = 0, m + 6 for
  1 ≤ m ≤ 4 and m + 5 for m ≥ 5. For z ≥ 10, α(G) = α(B) + 5.
  [Short](Capped/Short.lean) gives independent sets of size z + 6 for z < 10.
  With maximum centres this smaller-z bound is attained exactly.
* **Two derivations.** [Five](Capped/Five.lean) passes the quotient bounds
  through the chain proof to the concrete row graphs.
  [BaseCases](Capped/BaseCases.lean) recovers the base independence numbers
  and invokes the general criterion. The two derivations share definitions,
  lemmas and certificates.

## Files and trust boundary

Each graph directory contains the labelled `witness.g6`, the full
`witness.matrix` and its `recipe.json`. The order and coordinate convention
are fixed. [Decode](Capped/Decode.lean) and [Matrix](Capped/Matrix.lean)
connect the abstract vertices to the strict lower-triangular lists used by
the numerical proofs. [RecipeFiles](Capped/RecipeFiles.lean) proves that
rendering the base adjacency, ordered centres, parameters, edge count and
printed source identifier reproduces the JSON text exactly.

[Graph6Check](Capped/Graph6Check.lean) and [FullMatrix/Check](FullMatrix/Check.lean)
generate ordinary proof terms for the text equalities. Their preprocessing
does not assert the result as an axiom. The equalities include headers where
applicable, padding bits, row boundaries, diagonal entries, both triangles
of the matrix, and final line feeds. At each stated order either graph
encoding is injective. The file boundary is the literal text read by
`include_str`. As usual one must trust the correspondence between the
files on disk and the input read by the toolchain.

The proof does not use `sorry`, `admit`, `native_decide` or local axioms.
The audit allows only `propext`, `Classical.choice` and `Quot.sound`.
[Audit.lean](Audit.lean) and [FullAudit.lean](FullAudit.lean) contain the
statement and axiom checks. The full verifier uses the unmodified
`src/lean/LeanChecker.lean` shipped with the pinned Lean release to give
the large matrix terms enough worker stack. It replays both project
libraries and uses the installed Lean and Mathlib dependencies. The
local-checkout option checks the Mathlib Git revision. It assumes a
trustworthy checkout and dependency build.

The Python checks reconstruct all 4,559,210 unordered vertex pairs, the
ordered patterns, the chain table and the branch certificates. The eight
negative tests alter temporary copies only. They exercise a changed graph6
edge, a wrong centre, an invalid projection, a bad instruction, an empty
forbidden pattern, a bad table transition, a diagonal entry and an upper
triangle entry. Search and Python are auxiliary. The five Lean inequalities
do not have correctness of a search program as a hypothesis.

The original seed SHA-256 in each recipe is provenance metadata. Lean checks
the printed identifier, and [check_graphs.py](tools/check_graphs.py)
reconstructs the uncapped graph6 and checks its digest. The hash computation,
external provenance and the history of public records are outside the
theorems. The archive manifest serves a separate integrity check.

## Attribution

The five starting graphs, ordered 21-label construction, upper bound for
long chains and ordered pattern method are due to Poojan Vachharajani.
See [the source note](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/NOTE.md),
[the original 12 patterns](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/lean/SqPack/T13/Opus/Pat8.lean)
and [the original graph list](https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/results.tsv).
The present construction adds matched vertices at independent centres.
[PROVENANCE.md](PROVENANCE.md) records the source data and changes.
The Ramsey and row-graph foundations adapt work by Mayank Kejriwal.
See [SEED_LICENSE](SEED_LICENSE) and [SMALL_RAMSEY_LICENSE](SMALL_RAMSEY_LICENSE).

Codex assisted with the mathematical derivations, the Lean formalization,
verification and proof notes. The optional notes can be typeset with Typst
0.15.1, Libertinus Serif and Noto Serif CJK SC via
`typst compile --creation-timestamp 1798588800 ProofNotes.typ ProofNotes.pdf`.
