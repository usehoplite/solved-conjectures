# Maximizing designated coverage before bonus coverage is insufficient

Research checkpoint, 30 November 2026. **The proposed restricted repayment
inequality is false.** This note gives an explicit 43-vertex strongly connected
oriented tournament and integer pair weights with restricted total 826 against
required total 903. The actual mixed-rooted dual holds, with total 1006, and
there is even a deterministic reciprocal selector. Neither SQK nor unrestricted
mixed rooted reciprocity is refuted or proved. No Lean verification is claimed.

## Exact restriction and source dependency

Use outward kernels and complete outward quasi-kernels throughout. KP means
that every induced subset has an independent outward dominating set, as in
[the previous designated-set note](KERNEL-PERFECT-DUAL.md). The primary
[Ai–Liu–Peng paper, Lemmas 13–14](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p53/pdf/)
was reread with all arcs reversed. Maximal KP sets outward-dominate the graph;
an outward kernel of such a set is consequently a complete global quasi-kernel.
This is a prior dependency, not a new theorem claimed here.

For symmetric nonnegative pair weights, let $`K_v`$ be the largest incident
weight of a KP induced set $`P`$ containing root $`v`$, excluding the root's
own weight. Among optimal sets take all inclusion-maximal ones, and among all
of their outward kernels $`Q`$ maximize the bonus

```math
B_v=\max\sum_{u\in N^+[Q]\setminus P}y_{uv}.
```

Since every eligible $`P`$ has the same designated weight $`K_v`$ and lies in
$`N^+[Q]`$, the restricted value $`R_v=K_v+B_v`$ is exactly the maximum total
incident coverage of these completions. The genuine rooted maximum $`M_v`$
allows **all** complete quasi-kernels covering $`v`$, and satisfies
$`M_v\ge R_v`$. The challenged claim is

```math
\sum_v R_v\ge Y,\qquad Y=\sum_{u\lt v}y_{uv}.
```

No adverse tie-breaking is used below: the bonus is maximized over every tie.

## Construction

Let $`A,B,C`$ be disjoint tournaments of orders 13, 11 and 19. Put every arc
from $`A`$ to $`B`$, from $`B`$ to $`C`$, and from $`C`$ to $`A`$.

- In $`A=\mathbb Z/13\mathbb Z`$, orient $`i\to j`$ when $`j-i`$ modulo 13
  belongs to $`\{1,2,3,4,5,6\}`$.
- In $`B=\mathbb Z/11\mathbb Z`$, use differences $`\{1,2,3,4,5\}`$.
- In $`C=\mathbb Z/19\mathbb Z`$, use the nonzero quadratic residues
  $`\{1,4,5,6,7,9,11,16,17\}`$.

All auxiliary pair weights are one, including pairs within the modules. There
are $`43\cdot42/2=903`$ weighted pairs. All three modules are regular and
vertex-transitive. Their largest transitive induced subsets have sizes

```math
\alpha_A=7,\qquad\alpha_B=6,\qquad\alpha_C=5.
```

For a carousel on $`2r+1`$ vertices, a transitive subset's source has at most
$`r`$ out-neighbors, giving size at most $`r+1`$. The consecutive vertices
$`0,1,\ldots,r`$ attain it. For Paley19, $`\{0,1,3,4,9\}`$ is transitive,
and every one of the 27,132 six-element subsets contains a directed cycle.
The latter is the sole finite certificate needed for the size bound; the
[standard-library checker](bonus_restriction_certificate.py) checks all those
subsets by repeatedly removing a source. A larger transitive set would contain
a transitive six-set. Translation puts a maximum set through every root in
each module.

## Every optimal completion and its coverage

A tournament is KP exactly when transitive: a directed triangle has no kernel,
every nontransitive tournament contains such a triangle, and every transitive
induced subtournament has a source kernel. Moreover a transitive subset of
our graph meets at most two modules, since one vertex from each forms a directed
triangle. Conversely, a union of transitive sets from two modules is transitive.
Its unique outward kernel is the source in the module pointing to the other.

With unit weights, maximizing designated weight is maximizing cardinality.
The possible best sizes for the two-module choices are

```math
\alpha_A+\alpha_B=13,
\qquad\alpha_A+\alpha_C=12,
\qquad\alpha_B+\alpha_C=11.
```

Hence roots in either $`A`$ or $`B`$ force their optimal designated set into
$`A\cup B`$, using a maximum transitive subset of each. Its kernel lies in
$`A`$. Roots in $`C`$ instead force $`A\cup C`$, with kernel in $`C`$.
All these sets are inclusion-maximal: adjoining any vertex would give a
larger rooted transitive set, contradicting optimality. Every optimal tie has
the same kernel module and the same total coverage count.

A vertex in $`A`$ covers itself, six vertices in $`A`$, and all 11 vertices
of $`B`$, for closed coverage 18. Similarly the closed coverage counts of
vertices in $`B,C`$ are respectively 25 and 23. Thus

```math
(K_v,B_v,R_v)=
\begin{cases}
(12,5,17),&v\in A\cup B,\cr
(11,11,22),&v\in C.
\end{cases}
```

The root is already covered and is excluded from incident pair weight.
Summing gives the strict failure

```math
\sum_v(K_v+B_v)=24\cdot17+19\cdot22=826\lt903=Y.
```

The deficit is 77. This includes **all** optimal designated sets and their
kernels, not just a selected bad completion. Even allowing any complete
quasi-kernel covering such a designated set would not help here: it is a
singleton, and an outside singleton dominating the transitive set could be
adjoined as a new source, contradicting maximality. An inside singleton
covering it must be its unique source.

## Why the actual dual and SQK survive

Every vertex of a regular tournament is a king: if a vertex cannot reach
another within two arcs, that other vertex beats it and all its out-neighbors,
contradicting equal degrees. Consequently every vertex reaches its own module
within two arcs. It reaches the next module directly and the previous module
via any vertex in the next module. Every singleton is therefore a complete
quasi-kernel of the 43-vertex graph, which is strongly connected and source-free.
These are all its complete quasi-kernels, because it is a tournament.

A root in $`A`$ can be covered by a singleton in $`A`$ or $`C`$, and the
larger closed coverage is 23. A root in $`B`$ can use $`A`$ or $`B`$, and a
root in $`C`$ can use $`B`$ or $`C`$. It follows exactly that

```math
M_v=
\begin{cases}
22,&v\in A,\cr
24,&v\in B\cup C,
\end{cases}
\qquad
\sum_v M_v=13\cdot22+30\cdot24=1006\ge903.
```

Even deterministic reciprocity holds: choose $`Q_v=\{v\}`$. Each pair has a
tournament arc, supplying at least one direction of one-step coverage. SQK
holds with a singleton, far below half the order.

## Banks winners do not explain away this failure

In the outward tournament convention a Banks winner is the source of an
inclusion-maximal transitive subtournament. Every vertex of each module is
such a source. Indeed, a maximal transitive subset exists, and translating
one of its sources by vertex-transitivity gives every vertex as a source.

For any vertex in a module, take such a maximal transitive subset with that
source and a maximal transitive subset in the next module. Their union is
maximal in the entire graph: additions within either module are impossible
by internal maximality, and any vertex of the third module forms a directed
triangle with the two occupied modules. Its source is the original vertex.
Thus **every vertex of the whole graph is a Banks winner**, as well as a king.
No exclusion of non-Banks kings is needed for the counterexample.

The failure comes from the **root-dependent priority order**: first maximize
transitive designated size, then optimize its completed coverage. For example,
a root in $`B`$ would get incident coverage 24 from a $`B`$-source completion
in $`B\cup C`$, but that designated set has size only 11, losing to size 13
in $`A\cup B`$ and its incident coverage 17. Maximality and the inclusion of
all ties cannot repair this loss. Any remaining bonus proof must allow the
tradeoff between designated and bonus coverage rather than impose this
lexicographic restriction.

## Verification and scope

The independent `review-bonus-restriction` delegate accepted the module
decomposition, all restricted and unrestricted totals, and the Banks argument.
Its separate source-deletion dynamic program checked all 524,288 Paley19
subsets, obtaining transitive-set counts by sizes zero through five of
1, 19, 171, 684, 1026 and 342, with none larger. This independently verifies
the size bound using a different exhaustive calculation from the six-set
checker below. The review is not Lean verification.

Run:

```sh
python3 research/small-quasi-kernel/bonus_restriction_certificate.py
```

The checker certifies the Paley19 transitive bound, module regularity, every
singleton's two-step completeness, all genuine root maxima, all reciprocal
pairs for the own-root selector, and the restricted totals using the proved
module decomposition. It does not enumerate all subsets of the 43-vertex
graph or claim a finite screen proves a universal statement. The graph and
integer weights explicitly refute the specified restricted inequality.
Unrestricted bonus strategies, the actual mixed dual, and full SQK remain
unresolved by this result. No dependencies, Lean, indexes or unrelated files
are changed.
