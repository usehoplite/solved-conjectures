# Reciprocal covers: a strong-connectivity obstruction and a surviving reduction

## Status and scope

Research note, 30 November 2026. **The deterministic reciprocal-cover proposal is
false, including for strongly connected oriented digraphs.** This note proves
a bridge obstruction, gives an explicit 70-vertex instance and an infinite family, and
records the exact surviving mixed-strategy obligation. It does **not** disprove
or prove the Small Quasi-kernel conjecture. No Lean verification is claimed.

The existing [SQK notebook](../../docs/small-quasi-kernel-research.md) records the
source-matched open target and rejected algorithms. The weighted-coverage lane
first found the disconnected obstruction below; its primary writeup is
[`WEIGHTED-COVERAGE.md`](WEIGHTED-COVERAGE.md). This note independently checks
that obstruction and adds the strong-connectivity extension. The supporting Paley calculations are exact
finite certificates for specified counterexamples, not finite evidence for a
universal positive claim.

## Definitions

All digraphs are finite and loopless; digons are allowed. A complete
quasi-kernel is an independent vertex set reaching **every** vertex from the
set by at most two directed arcs. Write $`C_D(Q)=Q\cup N_D^+(Q)`$ for its closed
out-neighborhood. The proposed property $`R(D)`$ asks for a complete
quasi-kernel $`Q_v`$ for each vertex $`v`$, such that

```math
v\in C_D(Q_v),\qquad
u\in C_D(Q_v)\ \text{or}\ v\in C_D(Q_u)\quad(u\ne v).
```

The domination number $`\gamma(T)`$ of a tournament is the minimum cardinality
of a set whose closed out-neighborhood is the entire tournament. This is
one-step domination, not two-step quasi-kernel coverage.

## Independent review of the disconnected obstruction

Let $`D=C_3\sqcup T`$, where $`T`$ is a tournament with $`\gamma(T)>3`$.
Every complete quasi-kernel must select exactly one vertex from each component:
independence permits at most one in each tournament, and neither component can
reach the other. Its closed out-neighborhood misses one triangle vertex.

If reciprocal choices existed, for each $`v\in T`$ choose a triangle vertex
$`u`$ missed by $`C_D(Q_v)`$. Reciprocity forces $`v\in C_D(Q_u)`$. Consequently
the three tournament vertices selected by the three triangle-labelled
quasi-kernels would dominate $`T`$, a contradiction.

For the explicit Paley tournament on $`\mathbb Z/19\mathbb Z`$, put $`i\to j`$
when $`j-i`$ belongs to

```math
\{1,4,5,6,7,9,11,16,17\}.
```

Every triple can be normalized to $`\{0,1,x\}`$ by choosing one of its arcs
and using translation and division by its nonzero square difference. For
$`x=2,3,\ldots,18`$, respectively, the following vertices beat all of
$`0,1,x`$:

```text
x:  2  3  4  5  6  7  8  9 10 11 12 13 14 15 16 17 18
z: 14 13  3 13 14  3  3  3  3 13  3 15  3 14 15 13 13
```

Thus no triple dominates. The quadruple $`\{0,1,2,8\}`$ does dominate.
An independent arithmetic check also counted 57, 513 and 399 triples with
closed coverage 16, 17 and 18, respectively, exhausting all 969 triples.
Regularity makes every vertex a king, so uniform independent choices from
the two components give coverage probabilities $`2/3`$ and $`10/19`$.
This falsifies only $`R`$, not weighted half-coverage or SQK.

## Bridge obstruction: strong connectivity does not repair R

**Proposition.** Let $`T`$ be any strongly connected tournament with
$`\gamma(T)>4`$, and choose an arc $`t\to s`$ of $`T`$. Add a disjoint
directed triangle
$`a\to b\to c\to a`$ and exactly the two cross-arcs $`t\to a`$ and
$`a\to s`$. The resulting digraph $`D`$ is oriented, strongly connected,
source-free, and does not satisfy $`R(D)`$.

**Proof.** The path $`t\to a\to s`$ joins the two strongly connected
subdigraphs in both directions, so $`D`$ is strongly connected and hence
source-free. No opposite arcs are introduced. An independent set has at most one
vertex in each of the two tournaments. A singleton in $`T`$ cannot reach
$`c`$ in at most two arcs: its only possible entry into the triangle is
$`t\to a`$. A singleton $`a`$ reaches at most $`C_T(\{s\})`$ inside $`T`$;
$`c`$ reaches only $`s`$ there; and $`b`$ reaches none of $`T`$ within two
arcs. None reaches all of $`T`$, since $`\gamma(T)>4`$. Therefore every
complete quasi-kernel has exactly the form

```math
Q=\{x,w\},\qquad x\in\{a,b,c\},\quad w\in V(T),
\qquad (x,w)\notin\{(a,t),(a,s)\}.
```

Its one-step coverage inside the tournament is

```math
C_D(Q)\cap V(T)=C_T(\{w\})\cup
\begin{cases}
\{s\},&x=a,\cr
\varnothing,&x\ne a.
\end{cases}
```

The full closed out-neighborhood contains all three triangle vertices only
when $`x=b,w=t`$: a chosen $`a`$ misses $`c`$, a chosen $`c`$ misses $`b`$, and a
chosen $`b`$ covers the remaining vertex $`a`$ only through $`t\to a`$.

Suppose $`R(D)`$ holds. For a label $`v\in V(T)\setminus C_T(\{t\})`$,
the rooted set $`Q_v`$ cannot be $`\{b,t\}`$, because that set does not
cover $`v`$. Thus some $`u\in\{a,b,c\}`$ is missing from $`C_D(Q_v)`$.
Reciprocity gives $`v\in C_D(Q_u)`$. If $`w_u`$ denotes the tournament
vertex of $`Q_u`$, the coverage formula and $`s\in C_T(\{t\})`$ imply
$`v\in C_T(\{w_u\})`$. Therefore

```math
V(T)=C_T(\{t\})\cup C_T(\{w_a\})\cup
C_T(\{w_b\})\cup C_T(\{w_c\}),
```

contradicting $`\gamma(T)>4`$. Repeated choices of $`w_u`$ only decrease
the size of the dominating set. This proves the proposition.

### Explicit tournament and exact certificate

Take the Paley tournament $`P_{67}`$: the vertices are residues modulo 67,
and $`i\to j`$ exactly when $`j-i`$ is a nonzero square. Its square residues
are

```text
1,4,6,9,10,14,15,16,17,19,21,22,23,24,25,26,29,
33,35,36,37,39,40,47,49,54,55,56,59,60,62,64,65
```

Since $`-1`$ is not a square, exactly one arc joins each pair. Every vertex
has out-degree 33. In any regular tournament every vertex is a king: if
$`v`$ cannot reach $`u`$ within two arcs, then $`u`$ beats both $`v`$ and
every out-neighbor of $`v`$, giving $`u`$ strictly larger out-degree. In
particular $`P_{67}`$ is strongly connected.

Every four-element set can be normalized to $`\{0,1,c,d\}`$ with
$`2\le c<d\le66`$: choose any arc in the set, translate its tail to zero,
and divide by its square difference. This affine map preserves all arcs.
The common predecessors of 0 and 1 are

```text
3,8,12,13,28,31,32,42,43,44,45,46,51,52,53,58
```

For each of the 2080 possible pairs $`c,d`$, at least one of these 16 vertices
also beats both $`c`$ and $`d`$. The exact witness-count histogram is:

```text
number of common predecessors:   1   2   3   4   5  6 7
number of normalized quadruples:60 300 596 726 306 86 6
```

The [certificate checker](reciprocal_obstruction.py) verifies every intersection
using integer bitsets. A common predecessor is outside the four-set and is not
dominated by it. Hence no four-set dominates. Smaller dominating sets could
be extended to four-sets, so they are excluded too. The set
$`\{0,1,2,3,20\}`$ dominates; thus $`\gamma(P_{67})=5`$.

Set $`t=0,s=1`$ and apply the proposition. This gives a fully specified
**70-vertex strongly connected oriented counterexample to R**. The checker also
verifies strong connectivity and all possible independent sets, using the
fact that each part is a tournament: only the empty set, 70 singletons and
201 cross-part pairs need consideration. Exactly 199 pairs are complete
quasi-kernels; the excluded pairs are $`\{a,t\}`$ and $`\{a,s\}`$.

### Infinite explicit family and separation from the actual conjecture

For every odd positive integer $`k=2r+1`$, replace each vertex of $`P_{67}`$
by the cyclic tournament on $`\mathbb Z/k\mathbb Z`$ with arcs of differences
$`1,\ldots,r`$, keeping all cross-class arcs in
the direction prescribed by $`P_{67}`$. Call the tournament $`T_k`$ and put
$`m=67k`$. This specifies all its arcs, including the case $`k=1`$.

It is regular of out-degree $`33k+(k-1)/2=(m-1)/2`$, hence strongly connected
and all its vertices are kings. Any dominating set in $`T_k`$ projects to a
dominating set of $`P_{67}`$: an unselected base class must receive an arc
from a selected base class. Consequently $`\gamma(T_k)\ge5`$. Applying the
same bridge construction, with $`t=(0,0),s=(1,0)`$, gives a strongly connected
oriented counterexample to $`R`$ on $`67k+3`$ vertices for every odd positive
$`k`$.

These graphs satisfy SQK with a two-vertex quasi-kernel. They also satisfy
weighted half-coverage. Indeed all $`3m-2`$ cross-part pairs except
$`\{a,t\}`$ and $`\{a,s\}`$ are complete quasi-kernels, since each chosen
vertex is a king in its own part. Sample these pairs uniformly. Each tournament
vertex other than $`s`$ is covered by at least $`3(m+1)/2-2=(3m-1)/2`$ pairs:
before excluding the two forbidden pairs its tournament coordinate covers it
for $`3(m+1)/2`$ choices. The counts for $`a,b,c,s`$ are respectively
$`2m-1,2m-2,2m,2m-1`$, all at least that minimum. Every vertex therefore has
coverage probability at least

```math
\frac{3m-1}{2(3m-2)}=\frac12+\frac1{2(3m-2)}>\frac12.
```

For the 70-vertex example this is $`100/199`$. Taking expectations proves
the corresponding lower bound for every nonnegative weight function.

## Surviving route: compose half-cover distributions, not deterministic labels

Call $`W(D)`$ the existence of a distribution on complete quasi-kernels
whose closed out-neighborhood contains each vertex with probability at
least $`1/2`$. Finite minimax makes this equivalent to the weighted
half-coverage formulation in the existing notebook.

**Source-component composition lemma.** If every strongly connected induced
subdigraph of $`D`$ satisfies $`W`$, then $`D`$ satisfies $`W`$.

**Proof.** Induct on the number of vertices. The empty digraph has its point
mass on the empty set, and a strongly connected digraph is the hypothesis.
Otherwise take a proper source strongly connected component $`S`$: no arc
enters $`S`$ from outside. Sample a complete quasi-kernel $`P`$ of $`D[S]`$
from a half-cover distribution. Put

```math
B=N_D^+(P)\setminus S,\qquad H=D[V(D)\setminus(S\cup B)].
```

Conditionally on $`P`$, sample a complete quasi-kernel $`Q'`$ of $`H`$ from
an inductively supplied half-cover distribution, and return $`P\cup Q'`$.
Every strongly connected induced subdigraph of $`H`$ is one of $`D`$, so
the induction hypothesis applies; $`H`$ has fewer vertices.

The union is independent: there are no arcs from $`Q'`$ into the source
component, and all out-neighbors of $`P`$ outside that component were removed.
It is complete: $`P`$ reaches $`S`$ within two arcs and $`B`$ within one;
$`Q'`$ reaches the residual within two. A vertex of $`S`$ is one-step covered
with probability at least $`1/2`$ by the choice of $`P`$. A vertex outside
$`S`$ is covered certainly when it belongs to $`B`$, and conditionally with
probability at least $`1/2`$ whenever it survives in $`H`$. This proves $`W(D)`$.

Removing **the entire source component**, rather than just the selected
set's closed out-neighborhood, is essential to this lifting argument. The
lemma selects already-complete quasi-kernels; it makes no false claim that
an arbitrary independent set can be extended while preserving coverage.

### Exact remaining sufficient lemma

The weighted lane's surviving candidate replaces each deterministic $`Q_v`$
by a distribution $`\mu_v`$ on complete quasi-kernels. It requires

```math
\Pr_{Q\sim\mu_v}[v\in C_D(Q)]=1,
\qquad
\Pr_{Q\sim\mu_v}[u\in C_D(Q)]
+\Pr_{Q\sim\mu_u}[v\in C_D(Q)]\ge1\quad(u\ne v).
```

**Unproved obligation:** construct these rooted distributions for every
finite strongly connected digraph. There is no claim here that such a
construction exists, or that rooted mixed reciprocity itself is closed
under strongly connected component composition.

If this precise lemma were proved, for nonnegative weights $`f`$ of positive
total $`F`$, summing diagonal and unordered-pair contributions would give

```math
\sum_v f(v)\,\mathbb E_{Q\sim\mu_v} f(C_D(Q))
\ge\frac{F^2+\sum_v f(v)^2}{2}.
```

Thus some complete quasi-kernel covers more than half the total weight.
Finite minimax gives $`W`$ on strongly connected digraphs, and the proved
source-component lemma then gives $`W`$ on all finite digraphs. This is a
noncircular sufficient target, not a solution: its rooted-distribution
construction is exactly what remains missing. The deterministic analogue
cannot replace it, even on a single source strongly connected component.

## Reproduction and verification limits

Independent review by the `review-strong-reciprocal-obstruction` delegate
accepted the final oriented bridge argument, complete-pair classification,
uniform coverage calculation, and source-component composition. The reviewer
also independently checked the 199 complete pairs and all marginal counts in
the 70-vertex instance; the minimum $`100/199`$ occurs at 16 vertices. This is
a mathematical/code review receipt, not a Lean or external-refereeing claim.

Run:

```sh
python3 research/small-quasi-kernel/reciprocal_obstruction.py
```

The checker needs only the Python standard library. It verifies the fixed
Paley67 arithmetic, strong connectivity, complete-quasi-kernel classification,
exceptional triangle coverage, and exact $`100/199`$ marginal. The bridge
contradiction, infinite blowup family, and source-component composition are
written mathematical arguments, not Lean proofs. No general SQK test, random
screen, reciprocal-selector solver, Lean/index change, or publication claim
is part of this note.
