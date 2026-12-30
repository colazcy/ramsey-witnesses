# Capped 21-point lifts

Each `r8_t` directory contains a graph6 record, the full adjacency matrix
and a JSON recipe with the ordered base and centres. The recorded C++ and
Python runs are in `verify.txt` and `audit_python.txt`. For a worked example,
see [the 976-vertex graph](STRUCTURE.md).

## Rebuild and check

From the repository root, use Bash, Python 3.10 or newer, GNU coreutils,
`cmp` and a C++20 compiler available as `g++`.

```sh
bash results/capped_lifts/reproduce.sh
```

The script rebuilds all five graphs in a temporary directory, compares
all fifteen files with the published versions and runs both checkers on
the published files. It prints the results without replacing the inputs or
reference logs. No downloads are needed. Use `--cpp-only` to skip the slower
Python searches. The previous spelling `--all-python` runs both checks.

Both implementations compare the matrix with graph6, compute a bound on
independent sets using a quotient and a dynamic program over 21 labels, and
search for cliques after verifying the simultaneous label shift. They also
check that a clique of size 7 and an independent set of size t − 1 exist.
The [Lean proofs](../../lean/README.md) use separate certificates.

To regenerate just the files in `.build/reconstructed`, run
`python3 tools/build_capped_lifts.py`. The generator also accepts
`--dest DIR` and a list of parameter values, for example `16 21`. With
`--from-graph6 DIR` it reads the corresponding original seed files from
that directory and checks their SHA-256 digests against the recipes.

## Comparison with the original graphs

[baselines.tsv](baselines.tsv) records the largest graph on file in each
cell of the Ramsey Graph Repository on 30 December 2026. All five were
marked `NOT CHECKED`. The comparison is by order, independent of which
bounds the site has verified or which graphs may have been uploaded later.

The seeds and the ordered block rule are due to Poojan Vachharajani.
The [source note](../../lean/PROVENANCE.md) links to each original file,
describes the added vertices and records the upstream terms.
