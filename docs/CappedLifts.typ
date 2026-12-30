#set document(title: "Five Ramsey lower bounds from capped 21-point lifts")
#let ink = rgb("182934")
#let navy = rgb("173850")
#let teal = rgb("006960")
#let faint = rgb("eef5f4")
#let grey = rgb("475b6b")
#let up = "https://github.com/pj-mathematician/ramsey-lower-bounds/blob/v1.0.1/"
#let cap(body) = text(size: 8.6pt, weight: "bold", tracking: .8pt, fill: teal, body)
#let aside(body) = block(width: 100%, inset: (x: 11pt, y: 8pt),
  fill: faint, stroke: (left: 1.45pt + teal), above: 11pt, below: 11pt, body)
#let small(body) = text(size: 9.6pt, fill: grey, body)
#set page(paper: "a4", margin: (x: 2.35cm, top: 2.4cm, bottom: 2.2cm),
  header: [
    #cap[RAMSEY WITNESSES] #h(1fr) #small[Capped lifts  /  v2.0.0]
    #v(-3pt)
    #line(length: 100%, stroke: 0.4pt + grey)
  ],
  footer: context [
    #small[Five Ramsey lower bounds #h(1fr)
      Lean 4.37.1 #h(8pt) · #h(8pt) #counter(page).display("1 / 1", both: true)]
  ])
#set text(font: "Libertinus Serif", size: 11.6pt, lang: "en", fill: ink)
#set par(leading: .69em, spacing: .91em, justify: true)
#show heading.where(level: 1): it => block(above: 0pt, below: 12pt)[
  #text(size: 20pt, fill: navy, weight: "bold", it.body)]
#show heading.where(level: 2): it => block(above: 13pt, below: 6pt)[
  #text(size: 13.2pt, fill: navy, weight: "bold", it.body)]
#show link: set text(fill: teal)
#show raw: set text(size: 9pt)
#let gridtable(columns, ..cells) = {
  set text(size: 10.6pt)
  table(columns: columns, align: center + horizon,
    inset: (x: 4pt, y: 4pt), stroke: none,
    fill: (x, y) => if y == 0 { faint },
    table.hline(stroke: .7pt + teal), ..cells, table.hline(stroke: .5pt + grey))
}

#block(above: 0pt, below: 12pt)[
  #text(weight: "bold", size: 18pt, fill: navy)[Five Ramsey lower bounds from capped 21-point lifts]
]

How many vertices can we add to a Ramsey graph while keeping both forbidden sets out?
For five ordered lifts by Poojan Vachharajani, we can add one vertex for every member
of a maximum independent set in the base graph. The smallest example grows from
966 to 976 vertices. It still has clique number 7 and independence number 15.

#gridtable((.6fr, .65fr, .75fr, .6fr, .75fr, 1fr, .6fr, .6fr, 1.8fr),
  [$t$], [Base $b$], [Seed], [Add $z$], [Order], [Edges], [$omega$], [$alpha$], [Consequence],
  [16], [46], [966], [10], [976], [191357], [7], [15], [$R(8,16) >= 977$],
  [17], [52], [1092], [11], [1103], [243626], [7], [16], [$R(8,17) >= 1104$],
  [18], [60], [1260], [12], [1272], [313893], [7], [17], [$R(8,18) >= 1273$],
  [20], [73], [1533], [14], [1547], [452599], [7], [19], [$R(8,20) >= 1548$],
  [21], [81], [1701], [15], [1716], [545650], [7], [20], [$R(8,21) >= 1717$],
)

For a graph of order $n$ in the table, colour its edges red and its nonedges blue.
The resulting colouring of $K_n$ has no red $K_8$ and no blue $K_t$, so $R(8,t) > n$.
The graph parameters in the table are exact. The last column gives lower bounds.

== The ordered lift and the extra vertices

Let $B$ be a simple graph with vertices $0, dots, b-1$ in this order. Choose a list
of distinct, pairwise nonadjacent centres $c_0, dots, c_(z-1)$ with $z >= 1$. Set
$t=z+6$. The old vertices are $(u,x)$, with $u in V(B)$ and $x in ZZ_21$.
All label differences are taken modulo 21. Put $D={3,6,7,12,14}$.

+ Within each block $u$, two labels are adjacent if and only if their difference
  is coprime to 21.
+ Between blocks $u<v$, join $(u,x)$ and $(v,y)$ if and only if $u v in E(B)$
  or $y-x in D$. In particular, $3 in D$ while $-3 in.not D$.
+ Add a vertex $e_i$ for each centre $c_i$. Its old neighbours are exactly the
  vertices in the blocks over $c_i$ and over the neighbours of $c_i$ in $B$.
+ Among the new vertices add only the matching $e_0 e_1, e_2 e_3, dots$.
  If $z$ is odd, the last new vertex is unmatched.

The first two rules give Vachharajani’s seed graph. The last two give the extension.
In the files, $(u,x)$ has index $21u+x$ and $e_i$ has index $21b+i$.

#aside[
  *Criterion.* The extended graph $G$ satisfies $omega(G) < 8$ and $alpha(G) < z+6$
  if and only if $z >= 10$, $alpha(B)=z$, and $B$ is triangle-free and avoids
  the twelve ordered patterns defined on page 2.
]

The proof separates into a clique test on the ordered base and a bound on
independent sets. The latter explains why the construction first works at ten
centres. The theorem `CappedPaper.criterion` applies to any ordered base
with the specified centres.

== Reading the files

Each row of the table corresponds to a directory named `r8_t`. Its recipe
lists the binary adjacency rows of $B$ and the centres in matching order.
The first rule within a block and the second rule between blocks reconstruct
the seed exactly. The two remaining rules add the last $z$ rows and columns
of the matrix. Page 4 gives a worked example and the verification commands.

#pagebreak()
= How an eight-clique would arise

First consider a clique of old vertices whose occupied blocks form an independent
set in $B$. Such a clique has at most three vertices, even if a block occurs more
than once. Here is a small finite check of this fact, used in the original lift.

Order four candidate vertices by block index. Record, for each consecutive pair,
whether the block stays the same. These three bits determine equality of blocks
for all six pairs. Translate every label by the same amount to make the first
label zero. For each of the $2^3 dot 21^3$ choices of bits and remaining labels,
test the coprimality rule within a block and the forward difference rule between
blocks. Every choice fails at least one test. See `no_four` in
`Capped/RedBlocks.lean`.

== A clique meeting the new part

A triangle in $B$ already gives a nine-clique by taking labels $0,1,2$ in each
of its blocks. We may therefore assume that $B$ is triangle-free. Each open
neighbourhood in $B$ is then independent.

A clique containing $e_i$ uses at most three old vertices over its centre and
at most three over the centre’s open neighbourhood. A second new vertex cannot
meet the first centre’s block, since the centres are distinct and independent.
The matching excludes a third new vertex. Thus a clique meeting the new part
has size at most $max(1+3+3, 2+3) = 7$.

== A clique using a block twice

Suppose an old eight-clique contains two vertices of block $u$. Discard these
two and all vertices over the open neighbourhood of $u$. At most three vertices
were discarded from that neighbourhood, leaving at least three. Any pair left
must lie in distinct adjacent blocks of $B$. Otherwise those two vertices and
the two initially chosen in block $u$ contradict the four-vertex test. The
remaining blocks would give a triangle.

== Eight distinct blocks

Write $x_0, dots, x_7$ for the labels in increasing block order and translate
so that $x_0=0$. A pair with $i<j$ and $x_j-x_i in.not D$ forces the corresponding
base edge. Denote the set of these pairs by $P(x)$. An occurrence of $P(x)$ in
$B$ is an increasing sequence of eight base vertices containing all its edges.
Other edges are allowed.

Enumerate the labels from left to right. As soon as $i j$ is forced, every later
label must belong to $(x_i+D) union (x_j+D)$ to prevent a forced triangle.
This leaves 36 words giving twelve distinct edge sets, three words per set.
Conversely, an occurrence of any such pattern gives an eight-clique by using
its word. The word count, converse
and five avoidance checks are proved in Lean.

#gridtable((.6fr, 2.7fr, .6fr, 2.7fr),
  [Pattern], [Representative word], [Pattern], [Representative word],
  [1], [$(0, 3, 6, 9, 0, 12, 3, 6)$], [7], [$(0, 3, 9, 15, 0, 12, 3, 6)$],
  [2], [$(0, 3, 6, 9, 12, 3, 15, 6)$], [8], [$(0, 3, 15, 0, 6, 12, 3, 6)$],
  [3], [$(0, 3, 6, 9, 15, 0, 6, 12)$], [9], [$(0, 3, 15, 6, 0, 12, 3, 6)$],
  [4], [$(0, 3, 6, 9, 15, 0, 12, 6)$], [10], [$(0, 3, 15, 6, 12, 18, 3, 6)$],
  [5], [$(0, 3, 6, 12, 18, 3, 6, 9)$], [11], [$(0, 3, 15, 6, 18, 0, 3, 6)$],
  [6], [$(0, 3, 6, 18, 9, 0, 3, 6)$], [12], [$(0, 9, 12, 3, 15, 0, 6, 12)$],
)

#small[The ordered patterns originate in Vachharajani’s #link(up + "lean/SqPack/T13/Opus/Pat8.lean")[Pat8].
Run `python3 lean/tools/check_patterns.py` to print the twelve representatives.]

#pagebreak()
= Why ten centres suffice
#set par(leading: .59em, spacing: .75em)

Let an independent set $S$ occupy $m$ old blocks and contain $k$ new vertices.
Map each occupied block to its base vertex and each selected new vertex to its
centre. The occupied blocks form an independent set in $B$. No selected centre
can coincide with or be adjacent to any of these base vertices, and the selected
centres are mutually independent. Consequently, with $a=alpha(B)$,
$ m+k <= a, quad k <= ceil(z/2). $
The matching gives the second inequality.

== How much can the old blocks contribute?

Read the occupied blocks in base order. In a single block, an independent set
of labels lies in one row or one column of the $3 times 7$ grid of residues
modulo 3 and 7. Indeed, if two labels share a row and differ in column, any
third label avoiding both must lie in that row. The column argument is the
same. Including the empty set gives $1 + 3(2^7-1) + 7(2^3-1) - 21 = 410$
choices. Begin with $F=emptyset$. At each step choose
one of these sets $U$ disjoint from $F$, score $|U|$ and replace $F$ by
$F union (U+D)$. The sumset is taken modulo 21. These are exactly the forward
constraints between independent base blocks.

#aside[
  The maximum score $W(m)$ after $m$ steps is zero at $m=0$, is $m+6$ for
  $1 <= m <= 4$, and is $m+5$ for $m >= 5$. In particular, $W(4)=W(5)=10$.
]

For the upper bound, a 62-row certificate in `Capped/Chain.lean` assigns row $r$
a forbidden set $F_r$ and a score limit $C_r (m)$. Inductively, after $m$ steps
there is a row and a relabelling $phi$ with $F_r subset.eq phi(F)$ and score
at most $C_r (m)$. The initial row has empty forbidden set. Translations and
doublings preserve the label rules since $2D=D$. Every actual next choice,
after relabelling, is therefore an allowed choice $U$ at row $r$.

For every such $U$ the certificate gives a row $j$ and relabelling $psi$ with
$ F_j subset.eq psi(F_r union (U+D)), quad C_r (m)+|U| <= C_j (m+1). $
Composing the relabellings proves the induction step. Lean checks 1,526
transitions and verifies that all row limits are at most the stated $W(m)$.
It suffices to check $m=0,dots,5$ because all limits increase by one per step
from step five on. The short chains attain the first four
nonzero values as follows. Each parenthesis gives one block in base order.

#gridtable((.5fr, 4fr, .7fr),
  [$m$], [Labels chosen], [$W(m)$],
  [1], [$(0,3,6,9,12,15,18)$], [7],
  [2], [$(0,7) quad (2,5,8,11,17,20)$], [8],
  [3], [$(0,7) quad (1,15) quad (2,5,11,17,20)$], [9],
  [4], [$(0,7) quad (1,15) quad (9,16) quad (5,11,17,20)$], [10],
)
For $m>=5$ take label 0 in each block except the last, then take $1,4,10,13,16,19$.

== The cutoff

For $z>=10$ and $m>=5$, we have $|S|<=m+5+k<=a+5$. For $m<5$, we have
$|S|<=10+ceil(z/2)<=a+5$ since $a>=z$. Taking the long chain over a maximum
independent set in $B$ gives equality. Thus $alpha(G)=a+5$, which is below
$z+6$ exactly when $a=z$.

For $2<=z<=9$, choose every even-indexed new vertex and use the
$floor(z/2)$ odd-indexed centre blocks in increasing base order. The short
chains give $ceil(z/2)+floor(z/2)+6=z+6$ independent vertices. For $z=1$,
one old block already supplies seven. This proves the cutoff.

#pagebreak()
= From the construction to the graph files
#set par(leading: .69em, spacing: .91em)

For $t=16$ the base has 46 vertices. The centres, in order, are
$ 0, 1, 2, 4, 10, 14, 15, 17, 27, 29. $
A branching certificate rules out eleven independent base vertices. The base
passes the triangle and pattern tests. Thus $G$ has $21 dot 46+10=976$ vertices
and $alpha(G)=15$. The vertices $0,75,87,91,234,250,409$ form a seven-clique,
which together with page 2 gives $omega(G)=7$.

For the remaining four bases the same checks give independence numbers
11, 12, 14 and 15, respectively. The five base cases
verify every hypothesis of the criterion. Explicit sets
attain the graph parameters on page 1.

To bound independence, the branching checker chooses a
vertex and splits on whether the set contains it. Including the vertex excludes
its closed neighbourhood. If the vertex has at most one remaining neighbour,
some maximum independent set contains it, by a swap if needed. In this case
the checker only needs the inclusion branch. Lean proves the search rule and
checks the supplied choices of vertices and branches.

== What the kernel checks

The numerical theorem `CappedKernelFive.all_five` in `Capped/Five.lean`
states the five lower bounds without assumptions on the search or on the
seed graphs. The Ramsey definition uses the least
order forcing a clique or an independent set of the specified sizes.

The theorem `CappedKernelFive.all_certificates` in `FullMatrix.lean` links
each inequality to a recipe, a graph6 record and a full adjacency matrix.
For the fixed vertex order the four adjacency
rules and both encodings determine the same labelled graph. The literal
text equalities include graph6 padding, both triangles of each matrix, the
diagonal, and final line feeds. Lean checks the source identifier printed in
each recipe. Python reconstructs the seed and checks the SHA-256 digest.

== Reproduction

Use the full archive `ramsey-witnesses-v2.0.0.tar.gz`.
From the repository root on 64-bit Linux, with Git, Python 3.10 or newer and
Lean 4.37.1 including its checker sources, run

#block(width: 100%, inset: 9pt, fill: faint)[
  ```sh
  bash tools/check_files.sh
  cd lean
  lake exe cache get
  python3 verify.py --matrices --replay
  ```
]

The reference run in `lean/verification.log` compiled and replayed 66
modules, audited 115 declarations and rejected eight corrupted inputs.
The axiom audit admits only `propext`, `Classical.choice` and `Quot.sound`.
With dependencies installed, the run took about 21 minutes. See
`lean/README.md` for memory and stack requirements.

== Sources and contributions

#small[P. Vachharajani, #link("https://doi.org/10.5281/zenodo.25695017")[_New lower bounds for classical Ramsey numbers_], version 1.0.1 (2026), supplies the seeds, the ordered lift, the twelve patterns and the long-chain upper bound. This note treats the matched extension and its exact cutoff. The Lean foundations adapt M. Kejriwal’s SmallRamsey. See `lean/PROVENANCE.md` for the original files and notices. Codex assisted with the derivations, Lean proofs, verification and writing.]
