# Structural certificate for the 976-vertex graph

Let `B` be the 46-point triangle-free ordered base used by the public
966-vertex `(8,16)` graph.  Replace each base point `u` by
`(u,x)`, `x` in `Z/21`.  A block is joined internally at unit differences

```
{1,2,4,5,8,10,11,13,16,17,19,20} mod 21.
```

For `u<v`, a non-edge of `B` uses the forward difference set
`{3,6,7,12,14}`, while a base edge is a complete join.  This is the usual
21-label ordered lift.  The public base has independence number at most 10.

Choose the following ten independent base points

```
0, 1, 2, 4, 10, 14, 15, 17, 27, 29.
```

For each chosen centre `c`, add a vertex `z_c`.  It is joined to the whole
21-block over `u` exactly when `u=c` or `B(u,c)=1`.  Finally join `z_c` to
`z_d` precisely when `c,d` are the two ends of one of five disjoint matching
edges.  The resulting order is `46*21+10=976`.

The blue proof has two layers.  An independent set projects to an independent
set in the quotient consisting of the 46 old blocks and ten new vertices.
The quotient has no independent set of size 11.  For each fixed number of
new vertices, the possible labels in the old blocks are bounded by an exact
finite dynamic program over the 21 labels.  For ten old quotient points the
bound is 15.  The explicit 15-set is printed by the checker.

For the red proof, translate the labels in **all** old blocks by the same
amount so that a chosen label in the first occupied old block becomes zero.
This simultaneous translation fixes the new vertices and preserves all edges.
The checker enumerates every resulting neighbourhood and performs an exact
branch-and-bound search for a 7-clique.  It also checks a clique entirely in
the new-vertex part.  The search returns no 8-clique.  The orbit reduction is
proved by checking the label translation entry by entry before the search.

The checks establish both graph parameters directly. The corresponding Lean
proof is [r8_16_certificate](../../lean/FullMatrix.lean).
