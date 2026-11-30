# Incoming-uniform contraction for weighted sharp coverage

30 November 2026. **Support-only conditional reduction; full SQK and weighted
sharp half-coverage remain unproved.** The contraction candidate was supplied
by the coordinating lane. This note checks its lift and exact score identity.
It extends the full-module contraction in
[Weighted decomposition](WEIGHTED-DECOMPOSITION.md) without claiming novelty,
Lean verification, or existence of a reducible set in every strong digraph.

## Definitions and construction

Graphs are finite and loopless, with digons allowed. Vertex weights are
nonnegative real numbers, including zero. A complete outward quasi-kernel is
an independent set reaching every vertex in at most two arcs. Write
$`N_D^+(Q)=N_D^+[Q]\setminus Q`$ and

```math
s_D(Q)=w(N_D^+(Q))+\tfrac12w(Q),\qquad W=w(V(D)).
```

Sharp half-coverage means $`s_D(Q)\ge W/2`$. The empty graph has the empty
quasi-kernel and score zero. Every singleton graph satisfies the target.

A nonempty proper subset M is **incoming-uniform** if every vertex x outside
M points either to every vertex of M or to none. No condition is imposed on
arcs from M to outside. A full module is incoming-uniform, but the converse
is not required. Fix any complete quasi-kernel $`Q_M`$ of $`D[M]`$. It is
nonempty even when all weights in M vanish, since M is nonempty.

Construct H with vertex set $`(V(D)\setminus M)\cup\{c\}`$ as follows:

- Keep every arc between outside vertices.
- Put $`x\to c`$ precisely when x points to all of M.
- Put $`c\to x`$ precisely when some member of $`Q_M`$ points to x.
- Give c weight $`w(M)`$ and leave outside weights unchanged; add no loop.

This contraction depends on the chosen local quasi-kernel. It is not asserted
to be an induced subgraph or a strongly connected graph. It preserves total
weight, retains c when its weight is zero, and permits digons.

## Lift theorem: independence and completeness

For every complete quasi-kernel $`Q_H`$ in H define

```math
L(Q_H)=
\begin{cases}
(Q_H\setminus\{c\})\cup Q_M,&c\in Q_H,
\\ Q_H,&c\notin Q_H.
\end{cases}
```

**Independence.** If c is not selected, all selected vertices are outside and
their arcs are unchanged. If c is selected, the outside selected set is
independent and has no arcs in either direction with c. No selected outside
vertex can point to any member of M: incoming uniformity would give an arc
to c. No member of $`Q_M`$ points to a selected outside vertex, by the definition
of the outgoing arcs of c. Together with independence of $`Q_M`$, this proves
independence of the lift.

**Completeness outside M.** Take a path of length at most two in H from a
selected vertex to an outside target x. A path avoiding c is unchanged.
If it starts at selected c, replace its first arc $`c\to y`$ by
$`q\to y`$ for a witnessing $`q\in Q_M`$; the optional second arc is unchanged.
If c is internal, the path is $`u\to c\to x`$, where u is a selected outside
vertex. Choose a witness $`q\in Q_M`$ for $`c\to x`$. Incoming uniformity
implies $`u\to q`$, yielding $`u\to q\to x`$. These exhaust the cases.

**Completeness inside M.** If c is selected, local completeness of $`Q_M`$
covers all M within two arcs. Otherwise completeness in H supplies a path
of length one or two from a selected outside vertex to c. Replace its last
arc $`y\to c`$ by $`y\to m`$ for any requested $`m\in M`$: y points to all M.
Thus every member of M is reached within the same length bound.

Consequently the lift is a complete quasi-kernel without using any score
inequality or source-free hypothesis.

## Exact sharp-score identity

For every such $`Q_H`$,

```math
s_D(L(Q_H))
=s_H(Q_H)+\mathbf{1}_{c\in Q_H}
\bigl(s_{D[M]}(Q_M)-\tfrac12w(M)\bigr).
```

To check the identity, first consider outside vertices. Their selected status
is unchanged. Their one-step coverage is also unchanged: arcs from selected
outside vertices are preserved, and when c is selected its outgoing arcs
encode exactly the union of outgoing arcs from $`Q_M`$ to outside vertices.
Thus their sharp-score contributions agree exactly.

If c is selected, no selected outside vertex points into M, by independence
and incoming uniformity. Therefore M contributes exactly
$`s_{D[M]}(Q_M)`$ in the lift, replacing the selected contribution
$`w(M)/2`$ of c. If c is not selected, no member of M is selected. Either
some selected outside vertex points to c, in which case every vertex of M
is open-covered and contributes total $`w(M)`$, or none does, in which case
no member of M is open-covered. This is exactly the contribution of unselected
c in H, including when that total weight is zero.

In particular, if both $`Q_M`$ and $`Q_H`$ satisfy their sharp half bounds,
then the correction term is nonnegative, so the lift satisfies
$`s_D(L(Q_H))\ge W/2`$. Ordinary local closed coverage cannot be substituted
for local sharp coverage in this correction term.

## Consequence for a least-order counterexample

Suppose a weighted sharp counterexample exists, and choose one of minimum
vertex order among **all** finite loopless weighted digraphs. By the
source-SCC gluing argument in [Weighted decomposition](WEIGHTED-DECOMPOSITION.md),
it is strongly connected. It has no incoming-uniform M satisfying

```math
2\le |M|\le |V(D)|-1.
```

Indeed $`D[M]`$ has fewer vertices, so minimality provides a sharp complete
$`Q_M`$. Construct H using that choice. H has $`|V(D)|-|M|+1`$ vertices,
also fewer than D, so minimality provides a sharp complete $`Q_H`$, irrespective
of whether H is strongly connected or resembles an induced subgraph. The
lift and score identity contradict failure in D. This induction legitimately
uses aggregated weights and the new outgoing arcs of c.

For a singleton M the lift still holds, but H is not smaller, so it gives
no minimality contradiction. M empty is excluded from the construction;
M equal to the whole graph would require the desired local solution already
and is not a reduction. Digons and zero-weight vertices require no exceptions.
The absence of nontrivial incoming-uniform sets implies full-module primeness
but is a more restrictive condition; it is not asserted to characterize
counterexamples.

## Focused quantitative attempt and remaining gap

The remaining issue is not the lifting budget: the displayed identity pays
that budget exactly. It is finding a proper incoming-uniform set, or obtaining
sharp coverage without one. For a hypothetical least-order counterexample,
choose a complete quasi-kernel Q maximizing its actual sharp score. Its
failure is the strict weighted deficit

```math
w(V(D)\setminus N_D^+[Q])-w(N_D^+(Q))>0.
```

A natural attempt is to turn this deficit into two or more vertices with
identical incoming behavior from their complement. However, the absence of
an incoming-uniform set states only that each candidate set M of size between
two and n minus one has an outside splitter x with arcs to some but not all
of M. For pairs this says their incoming neighborhoods outside the pair
are different. Neither this splitter condition nor the scalar deficit gives
an injection or weighted charging relation between uncovered vertices and
open-covered vertices. A splitter can have zero weight and can split many
candidate sets, so counting splitters supplies no bound on that deficit.
No quantitative inequality linking these facts was established in this pass.

Accordingly, the proved reduction leaves the following precise obligation:
prove sharp weighted half-coverage for strongly connected graphs with no
nontrivial proper incoming-uniform set, for arbitrary nonnegative weights.
There is no claim that every strongly connected graph admits this contraction,
that the restricted obligation has been proved, or that full SQK is resolved.
No computational screen is needed for the lifting identity; its two membership
cases and all two-step path cases are proved explicitly above.
