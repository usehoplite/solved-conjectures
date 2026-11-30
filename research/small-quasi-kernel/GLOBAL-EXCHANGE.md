# Global exchange and Hall matching: exact obstructions

## Status and scope

Research note, 30 November 2026. **No solution of the Small Quasi-kernel
Conjecture, no new published theorem, and no Lean verification are claimed.**
This bounded lane tested three proposed exchange/matching strengthenings of the
conjecture and found exact counterexamples to all three. The obstructions are
source-free oriented graphs, so allowing digons does not remove them.

The target remains: every finite loopless source-free digraph has an independent
set $`Q`$ reaching every vertex **from** $`Q`$ in at most two arcs, with
$`2|Q|\leq |V|`$. The empty graph is included. A minimum quasi-kernel below means
minimum **cardinality**, not merely inclusion-minimal. When specified, ties are
broken by maximizing the closed out-neighborhood.

The [prior notebook](../../docs/small-quasi-kernel-research.md) and coordinator's
source/duplicate audit were reused. The permanent-branch policies were fetched
and compared; they agreed. No catalogue, issue, publication, or Lean file was
changed in this lane.

Relevant primary-source distinctions:

- [Spiro, arXiv:2611.22881v1](https://arxiv.org/html/2611.22881v1),
  Claims 3.5–3.6, already uses a minimum quasi-kernel and a global replacement
  argument. The witness-selection step is not a matching saturating the whole
  minimum quasi-kernel. Its later sublinear bound is not reproved here.
- [Ai–Gutin–Liu–Meng, arXiv:2610.23487v1](https://arxiv.org/html/2610.23487v1),
  Lemmas 2.1, 3.1–3.2, uses private out-neighbors and mixed-direction matchings
  in a different decomposition. Its transfer theorem assumes weighted
  closed-out-neighborhood coverage. That assumption is not available as a
  proved universal premise.
- [Clow, arXiv:2601.11847v1](https://arxiv.org/html/2601.11847v1),
  Proposition 2.3, already uses tournaments with attached private sinks to
  obstruct a local criterion. The elementary sink attachments used below are
  related diagnostics, not asserted to be a novel construction.

## 1. A family whose minimum quasi-kernels can be classified completely

Take a directed triangle $`a\to b\to c\to a`$. Attach pairwise disjoint sink
classes $`L_a,L_b,L_c`$ of sizes $`m_a,m_b,m_c`$, respectively. Add precisely the
arcs from each core vertex to its own sink class, and no other arcs.
Every vertex has positive indegree. The sink classes have no outgoing arcs.

Every quasi-kernel contains exactly one core vertex. It contains at least one
because no sink reaches a core vertex, and at most one because the triangle's
three vertices are pairwise adjacent.

If it contains $`a`$, it must contain every vertex of $`L_c`$: the shortest path
from $`a`$ to such a sink has length three, and other sinks cannot reach it.
Conversely,

```math
Q_a=\{a\}\cup L_c
```

is a quasi-kernel. It is independent, because the only arcs incident with
$`L_c`$ come from $`c`$. The core is reached by the triangle in at most two arcs;
$`L_a`$ is reached in one arc; $`L_b`$ is reached in two arcs; and $`L_c`$ is
selected. Any optional selected sinks can be deleted. Cyclically, the only
minimum quasi-kernels are the smallest of

```math
Q_a=\{a\}\cup L_c,\qquad
Q_b=\{b\}\cup L_a,\qquad
Q_c=\{c\}\cup L_b.
```

Their sizes are $`1+m_c,1+m_a,1+m_b`$. For equal class size $`k`$, all three are
minimum, all have size $`k+1`$, and all closed out-neighborhoods have size
$`2k+2`$. Thus the maximum-coverage tie-break cannot distinguish them.

These are not counterexamples to the named conjecture: a smallest displayed set
has size at most $`|V|/3`$.

## 2. Variant I: match each selected vertex to a predecessor or private witness

The proposed strengthening was that some minimum, maximum-coverage
quasi-kernel has an injection to its complement along incoming arcs. Hall would
then give the half-order bound.

Already take $`k=1`$, so there are six vertices. For $`Q_a=\{a\}\cup L_c`$,
the entire selected set has the sole predecessor $`c`$:

```math
N^-(Q_a)=\{c\},\qquad |Q_a|=2.
```

Hall fails. By cyclic symmetry it fails for every minimum quasi-kernel,
including every maximum-coverage choice.

Nor can each selected vertex be assigned an external private vertex reached in
at most two steps. A selected sink $`s\in L_c`$ reaches only itself. Its private
reachability witness is exactly $`s`$, not a vertex in the complement. This also
refutes outgoing-arc and outgoing-two-step matching proposals.

The general fact that every member of an inclusion-minimal quasi-kernel has
some private two-step witness remains true: otherwise delete that member.
The false extra assertion is that the witness can always be chosen outside
$`Q`$.

## 3. Variant II: allow either arc direction, or even arbitrary directed paths

Now match using adjacency in the underlying undirected graph. Set $`k=2`$,
so there are nine vertices. For every minimum quasi-kernel $`Q_a`$, take
$`S=L_c`$. Its external adjacency neighborhood is only

```math
N(S)=\{c\},\qquad |S|=2.
```

Again Hall fails for every minimum and maximum-coverage choice.

Even arbitrary directed comparability does not fix the strengthening. With
$`k=3`$, let a pair be eligible if a directed path of any length exists in either
direction. A sink is comparable only with itself and the three core vertices.
For $`S=L_c\subseteq Q_a`$, only $`b,c`$ are eligible vertices outside $`Q_a`$.
There are three selected sinks and only two such vertices. Hence a matching
based on any directed-distance relation, however large the radius, can fail.
A successful certificate must sometimes pair incomparable vertices, not merely
look farther along arcs.

## 4. Variant III: add genuinely global exchanges between complete quasi-kernels

Augment adjacency by declaring $`q\in Q`$ and $`v\notin Q`$ eligible when some
complete quasi-kernel $`Q'`$ omits $`q`$, includes $`v`$, and has
$`|Q'|\leq |Q|+b`$, for a fixed allowed slack $`b\geq0`$. This permits arbitrary
simultaneous exchanges, not just one-for-one swaps. The case $`b=0`$ permits
all other cardinality-minimum quasi-kernels.

Use the same triangle with sink class sizes

```math
(m_a,m_b,m_c)=(M,M,2),\qquad M>b+2.
```

The unique minimum quasi-kernel is $`Q_a`$, of size three. Any complete
quasi-kernel omitting even one member of $`L_c`$ must change its selected core
vertex, and consequently contains an entire sink class of size $`M`$. Its size
is at least $`M+1>3+b`$.

Therefore the selected pair $`L_c`$ gains **no** global-exchange neighbors at
this slack. Its augmented neighborhood is still just $`\{c\}`$, and Hall
still fails. Several consecutive exchanges staying below the same size cap
cannot help: every intermediate complete quasi-kernel retains both sinks.
The required intermediate size excess can be arbitrarily large.

A small instance has $`M=3`$: eleven vertices, unique minimum
$`\{a\}\cup L_c`$ of size three, while every quasi-kernel deleting either of
its selected sinks has size at least four.

This obstruction does not rule out a method conditioned on the hypothetical
inequality $`2|Q|>|V|`$. All the graphs above have small quasi-kernels. It rules
out the stated **universal stronger Hall lemmas**, not every possible use of
matching in a minimal-counterexample proof.

## 5. Exact preservation criterion: where an exchange proof must do work

Write $`R_2(X)`$ for the vertices reachable from $`X`$ in at most two arcs,
including $`X`$. All paths here are in the original digraph; changing the
selected set does not delete graph vertices.

Let $`Q`$ be a quasi-kernel, $`A\subseteq Q`$, and $`T=Q\setminus A`$. Let
$`R\subseteq V\setminus T`$ be a proposed replacement. Then $`T\cup R`$ is
a quasi-kernel **if and only if** both conditions hold:

1. $`R`$ is independent and there is no arc in either direction between
   $`R`$ and $`T`$.
2. The lost set $`U_Q(A)=V\setminus R_2(T)`$ is contained in $`R_2(R)`$.

For independence, $`T`$ is already independent, and the first condition checks
precisely the two remaining kinds of pairs. For reachability,

```math
R_2(T\cup R)=R_2(T)\cup R_2(R),
```

so the second condition is precisely what is missing. Under these conditions,
$`|R|\lt |A|`$ contradicts cardinality-minimality of $`Q`$.

The family shows both hazards explicitly. Replacing only $`L_c`$ by $`c`$
leaves $`a`$ selected and violates independence because $`c\to a`$. Removing
$`a`$ as well restores independence, but the candidate $`\{c\}`$ fails to
reach $`L_b`$ in two steps. Restoring those sinks produces $`Q_c`$, which may
be arbitrarily larger than the original minimum. Neither preservation step
can be omitted.

## 6. Module-aware repair cost and the next lemma

There is an exact way to expose this cost, beyond the triangle examples. Let
$`H`$ be any source-free digraph, and attach $`m_v\geq0`$ private sinks to each
$`v\in V(H)`$, obtaining $`D`$. Let $`\mathcal Q(H)`$ denote all complete
quasi-kernels of $`H`$ and $`\gamma_2(D)`$ their minimum size in $`D`$.
Then

```math
\gamma_2(D)=
\min_{K\in\mathcal Q(H)}
\left(|K|+\sum_{v\notin N_H^+[K]}m_v\right).
```

**Proof.** The core part $`K`$ of any quasi-kernel of $`D`$ must itself be an
independent quasi-kernel of $`H`$, since sinks cannot help reach a core vertex.
Every leaf of a vertex outside $`N_H^+[K]`$ must be selected. Conversely,
adjoining precisely those leaves to $`K`$ preserves independence: their
parents are not in $`K`$, and sinks have no other neighbors. All core vertices
are already two-reached. Every unselected leaf has its parent in
$`N_H^+[K]`$, so it is reached in at most two arcs. Every selected leaf is
reached in zero arcs. This proves both inequalities and the identity.

The optimization is over **all** complete core quasi-kernels, not only
cardinality-minimum ones. For example, take the four-vertex core with arcs
$`0\to1,0\to2,1\to3,2\to0`$. Its unique minimum is $`\{0\}`$, whose closed
out-neighborhood misses vertex 3. Attaching two sinks to 3 gives it lift cost
three. The larger core quasi-kernel $`\{2,3\}`$ gives a lift of size two.

If $`m(X)=\sum_{v\in X}m_v`$, $`C(K)=N_H^+[K]`$, and
$`F(K)=|K|+m(V(H)\setminus C(K))`$, a complete exchange $`K\rightsquigarrow K'`$
has the exact cost difference

```math
F(K')-F(K)=|K'|-|K|
-m(C(K')\setminus C(K))+m(C(K)\setminus C(K')).
```

Thus a useful next lemma must control the **gain minus loss of covered
multiplicity**, together with the size change. Merely increasing coverage at
some vertices, or saturating the selected set's adjacency graph, is
insufficient.

A precise next target is a surplus-sensitive repair lemma: for a hypothetical
minimum $`Q`$ with $`2|Q|>|V|`$, find $`A\subseteq Q`$ and an independent
$`R`$ anticomplete to $`Q\setminus A`$ such that
$`U_Q(A)\subseteq R_2(R)`$ and $`|R|\lt |A|`$, using a bound on global repair
cost rather than on the number of immediate neighbors. The sink identity is
a necessary diagnostic for any proposed bound: on this subclass it must imply

```math
\min_{K\in\mathcal Q(H)}F(K)
\leq \frac{|V(H)|+m(V(H))}{2}.
```

This is an unresolved proof obligation, not a partial proof of the target.
Indeed, scaling the multiplicities makes its relation to weighted
half-coverage explicit. No universal weighted half-coverage theorem or
repair inequality was obtained in this lane. The substantive outcome is the
exact obstruction to three stronger routes and the identification of the
missing independence/coverage cost, not a new bound on the conjecture.

## Reproduction and verification limits

Run the dependency-free exact verifier:

```sh
python3 research/small-quasi-kernel/exchange_probe.py
```

It checks the empty graph, six sink-family fixtures, the unique-minimum
exchange barrier, directed-comparability Hall failure, and the weighted-cost
example. For these fixtures it compares bitset reachability with an independent
set-based definition and exhaustively enumerates all vertex subsets.
The checks support the displayed finite examples; the all-parameter statements
are proved in the text, not inferred from these computations.

The initial bounded diagnostic search is reproducible with:

```sh
python3 research/small-quasi-kernel/exchange_probe.py --search --max-n 10 --samples 2000 --seed 20261130
```

It exhausted all labeled loopless source-free digraphs on two, three, and four
vertices: respectively 1, 27, and 2401 graphs. It then sampled 2000 presentations
per order from five through ten using integer random choices. The samples may
repeat. It found the six-vertex predecessor/private-witness obstruction but did
not find the adjacency obstruction, which the structured sink-family analysis
then supplied. This illustrates why passing a small random search is not
proof of a strengthened lemma.

No Lean theorem was added or checked here. The verifier does not use Lean,
assert the conjecture, or turn finite evidence into a universal claim.
