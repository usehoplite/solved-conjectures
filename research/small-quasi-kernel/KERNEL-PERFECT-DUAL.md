# Dense dual support: a barrier to designated kernel-perfect sets alone

Research checkpoint, 30 November 2026. **The universal mixed-rooted dual and
Small Quasi-kernel conjecture remain unproved.** This note rules out a precise
attempt to extend the existing pseudoforest assignment proof to dense support.
The obstruction is realized by an infinite family of actual strongly connected
oriented digraphs, but it obstructs only the designated-set lower bound, **not
the actual dual inequality**. There is no Lean verification or novelty claim
for the tournament facts used in the argument.

## Source and direction convention

The source is Jiangdong Ai, Xiangzhou Liu and Fei Peng, *A Variable Version of
the Quasi-Kernel Conjecture*, Electronic Journal of Combinatorics 32(2), P2.53,
20 June 2025, [Lemma 14, page 9](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p53/pdf/),
DOI [10.37236/13653](https://doi.org/10.37236/13653). The primary PDF's
definitions, Lemmas 13–14 and proof were read directly for this checkpoint.

The paper uses inward kernels and quasi-kernels: vertices reach the chosen
independent set. Here every reachability statement is **from** the chosen set.
Accordingly, an outward kernel is an independent set whose closed
out-neighborhood is the whole induced graph, and an outward-kernel-perfect set
is one for which every induced subset has such a kernel. Equivalently, its
arc reversal is kernel-perfect in the paper's convention. We abbreviate this
property to KP below; no reversal-invariance assumption about arbitrary
kernel-perfect digraphs is needed.

After reversing all arcs, Lemma 14 states that a designated KP set $`P`$ is
contained in the closed out-neighborhood of a complete global quasi-kernel
$`Q`$, with the additional avoidance property

```math
P\subseteq N_D^+[Q],\qquad Q\cap N_D^+(P)=\varnothing.
```

Here the open neighborhood of a set excludes that set itself, as in the
primary paper's distance-one definition. This prior theorem is used as a
dependency, not reproved or claimed as a discovery.

## The specific sufficient strategy being tested

Use the exact dual of [the mixed-rooted checkpoint](MIXED-ROOTED.md). For
nonnegative symmetric pair weights $`y_{uv}`$, put

```math
M_v(y)=\max_{\substack{Q\text{ complete quasi-kernel},\ v\in N_D^+[Q]}}
\sum_{u\ne v}y_{uv}\,1_{u\in N_D^+[Q]}.
```

The unresolved target is $`\sum_v M_v(y)\ge\sum_{u<v}y_{uv}`$. Define the
smaller, explicitly designated-set certificate

```math
K_v(y)=\max_{\substack{v\in P\subseteq V(D),\ D[P]\text{ is KP}}}
\sum_{u\in P\setminus\{v\}}y_{uv}.
```

Lemma 14 gives $`K_v(y)\le M_v(y)`$. Thus proving the same dual inequality
with $`K_v`$ in place of $`M_v`$ would suffice. The existing pseudoforest
argument uses only two-element designated sets, which are always KP. A
natural dense-support extension assigns several incident edges to each root
$`v`$ and requires its assigned neighbors together with $`v`$ to induce a KP
set. Such an assignment would charge all edge weights to the $`K_v`$.

**Barrier theorem.** This designated-set strengthening fails by an unbounded
factor, even on regular tournaments where the actual dual holds with equality
and deterministic rooted reciprocity is immediate. Allowing distributions
over designated KP sets does not repair it.

The qualification matters: the theorem does not rule out exploiting the
extra vertices covered by Lemma 14's output or its avoidance property.

## Base obstruction: Paley7 with complete auxiliary support

Let $`T`$ have vertices $`\mathbb Z/7\mathbb Z`$ and arcs $`x\to x+d`$ for
$`d\in\{1,2,4\}`$. Give every unordered pair auxiliary weight one.

A tournament is KP exactly when it is transitive. A directed triangle has
no outward kernel, because an independent set in a tournament is a singleton
and no triangle vertex dominates the other two. Every nontransitive tournament
contains an induced directed triangle: a shortest directed cycle of length
greater than three has a chord producing a shorter directed cycle. Conversely
every nonempty induced subset of a transitive tournament has a source, which
is its outward kernel.

The out-neighbors of 0 in $`T`$ are $`1,2,4`$ and form a directed triangle;
translations give the same fact at every vertex. A transitive four-set would
have a source with three transitive out-neighbors, which is impossible.
The set $`\{0,1,2\}`$ is transitive, and its translates contain every possible
root. Therefore the maximum rooted KP-set size is exactly three, giving

```math
K_v(y)=2,\qquad \sum_v K_v(y)=14\lt21=\sum_{u\lt v}y_{uv}.
```

In contrast, $`T`$ is regular of out-degree three and every vertex is a king.
Indeed, in any regular tournament, if $`v`$ cannot reach $`u`$ within two
arcs, then $`u`$ beats $`v`$ and every out-neighbor of $`v`$, contradicting
regularity. Every complete quasi-kernel of $`T`$ is consequently a singleton,
and every such singleton has closed out-neighborhood size four. Each rooted
domain is nonempty, for example by taking the root itself. Hence

```math
M_v(y)=3,\qquad \sum_v M_v(y)=21=\sum_{u\lt v}y_{uv}.
```

Point mass at the root is a deterministic reciprocal selector: the tournament
arc between each two roots supplies one direction of coverage. Thus this
example is not an obstruction to either the actual mixed dual or the earlier
deterministic property. It specifically exposes the coverage lost when a
proof credits only designated kernel-perfect sets.

## Infinite family with asymptotically vanishing certified fraction

For $`k\ge1`$, let $`T_k`$ be the lexicographic power of $`T`$. Its vertices
are $`k`$-tuples of residues modulo seven; orient an arc according to the
first coordinate where its endpoints differ, using $`T`$ at that coordinate.
Then $`n=7^k`$, and the out-degree of every vertex is

```math
3\sum_{j=0}^{k-1}7^j=\frac{7^k-1}{2}=\frac{n-1}{2}.
```

It is a regular tournament, hence every vertex is a king. In particular it is
strongly connected and source-free. Translations in each coordinate are
automorphisms and act transitively on vertices.

**Claim.** The largest transitive induced subset of $`T_k`$ has size $`3^k`$.
For the upper bound, project such a subset onto its occupied first-coordinate
classes. Choosing one representative in each class shows that the projection
is transitive in $`T`$, so at most three classes are occupied. Each fiber is
a transitive subset of $`T_{k-1}`$, with size at most $`3^{k-1}`$ by induction.
This gives the bound $`3^k`$. For the lower bound use
$`\{0,1,2\}^k`$: ordering the coordinates lexicographically in the transitive
base order gives a transitive set of exactly that size. The base case was
proved above. Coordinate translations put a maximum set through every root.

With unit weights on all auxiliary pairs, the exact values are therefore

```math
K_v(y)=3^k-1,\qquad M_v(y)=\frac{7^k-1}{2}.
```

The ratio of the designated certificate to the required edge weight is

```math
\frac{\sum_v K_v(y)}{\sum_{u\lt v}y_{uv}}
=\frac{2(3^k-1)}{7^k-1}\longrightarrow0.
```

This ratio is already $`2/3`$ at $`k=1`$. It is strictly below one for all
$`k\ge1`$, since $`7^k>2\cdot3^k-1`$.
No positive constant-factor guarantee for this designated certificate can
hold universally. Meanwhile the actual dual is exactly tight for every
$`T_k`$ and these unit weights.

## Consequences for edge assignments and randomization

Consider assigning each positive support edge to one of its endpoints. Let
$`A_v`$ be the other endpoints of edges assigned to $`v`$. If every
$`D[\{v\}\cup A_v]`$ is KP, then $`|A_v|\le3^k-1`$ on $`T_k`$. Summing
gives a total assignment capacity of $`7^k(3^k-1)`$, strictly below the
$`7^k(7^k-1)/2`$ edges that must be assigned. Thus no such assignment exists.
This obstruction concerns the chosen auxiliary support graph, not an
orientation constraint on the arcs of the original digraph.

More generally, allow a distribution on rooted designated KP sets $`P_v`$.
Even if every pair is only required to receive total expected credit at least
one, summing those inequalities would require

```math
\sum_v\mathbb E\bigl[|P_v|-1\bigr]\ge\binom{7^k}{2}.
```

The same capacity bound contradicts this. Fractional endpoint assignments
whose per-root credit vectors are dominated by convex combinations of these
designated incidence vectors fail for the same reason. These statements allow
arbitrary root-dependent distributions, not only a common random ordering.

## Exact gap left for a structural proof

Lemma 14 remains useful, but its **output coverage beyond the designated set**
must enter any proposed universal dense-support proof based on it. On this
family, every root gains $`(7^k-1)/2-(3^k-1)`$ unit-weight coverage beyond the
largest designated-set bound. A valid proof could exploit those additional
vertices, the avoidance clause, or coupled exchanges among complete
quasi-kernels; none is controlled by a KP assignment certificate alone.

This is not another LP reformulation offered as progress, and not the abstract
four-point two-set example: the source digraph is explicit, the failure is
proved for every $`k`$, and the exact loss of the proposed sufficient bound is
quantified while the true dual is separately certified. It does not establish
a general lower bound on $`\sum_v M_v(y)`$ or an actual digraph violating it.
The remaining obligation is still the original mixed dual for unrestricted
nonnegative pair weights; no universal extension mechanism was obtained.

## Reproducible certificate and scope

The independent `review-kp-dual-barrier` delegate checked the primary source,
arc reversal, lexicographic proof, exact values of both root maxima, and the
fractional capacity argument, accepting them with the designated-credit
limitation stated above. A separate forbidden-triangle subset enumeration
also confirmed the Paley7 maximum size three through every root. This is
mathematical and arithmetic review, not Lean verification.

Run the standard-library checker:

```sh
python3 research/small-quasi-kernel/dual_support_barrier.py
```

It checks all 128 designated subsets of the fixed seven-vertex tournament
directly from the outward-kernel and kernel-perfect definitions, independently
checks acyclicity, and verifies every rooted designated maximum and actual
quasi-kernel maximum. The infinite family rests on the lexicographic proof,
not on larger finite screens. Displayed ratios for higher powers are formula
evaluations only. No dependencies, Lean files, indexes or other research
artifacts are changed.
