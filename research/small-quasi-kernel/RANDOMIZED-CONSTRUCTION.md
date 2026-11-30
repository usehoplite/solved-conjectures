# The entire adaptive CL family: acyclic certificates and a sharp limitation

Research checkpoint, 30 November 2026. **SQK and weighted half-coverage remain
unproved.** This note characterizes all outputs of unrestricted single-pivot
Chvátal–Lovász recursion. It then gives an all-parameter strongly connected
family on which even an optimal adaptive pivot policy cannot attain the unique
maximum-coverage quasi-kernel. Its best coverage tends to half of all weight,
although an unrestricted quasi-kernel covers all positive weight. The same
limitation applies with forced source preprocessing. This is not a
counterexample to half-coverage and not another choice of local pivot score.

The [existing notebook](../../docs/small-quasi-kernel-research.md) was read
first. Its failed local sampling rules and independent-set completion claim
are not assumed or repeated. The classical recursion is a prior dependency;
no literature novelty is claimed for the elementary acyclic characterization.
A bounded terminology search consulted the abstracts of
[Clow's algorithm](https://www2.cms.math.ca/Events/summer26/abs/pdf/sag-ac.pdf)
and [Algorithmic aspects of quasi-kernels](https://arxiv.org/html/2107.03793v1).
This is not an exhaustive priority audit or a publication claim.

## 1. Exact output family, before probabilities

All graphs are finite and loopless, digons allowed. Coverage means closed
out-neighborhood and completeness means outward reachability within two arcs.
Unrestricted CL chooses any pivot in the current induced graph, deletes its
closed out-neighborhood, recurses, and adds the pivot on unwinding exactly when
no selected residual vertex points into it. Source preprocessing is a distinct
variant, discussed below.

**Acyclic-certificate theorem.** A set Q is an output of unrestricted CL if and
only if there is a vertex set P such that:

1. the induced graph on P is acyclic;
2. P outward-dominates the entire graph;
3. Q is the outward kernel of the induced graph on P.

Equivalently, for independent Q, there is an acyclic outward-dominating set P
with the following inclusions:

```math
Q\subseteq P\subseteq N_D^+[Q].
```

Thus attainability is a finite structural property, not a condition on a
particular probability distribution or local score.

**Forward proof.** Let P be the sequence of pivots, in recursion order. A pivot
cannot point to any later pivot: that vertex would have been deleted. Hence
all arcs within P point strictly backwards in the sequence, and the induced
graph is acyclic. Every graph vertex is either a pivot or was removed as an
out-neighbor of a pivot, so P outward-dominates the graph. Unwinding retains
an independent set Q, since each pivot has no outgoing arc to later pivots
and is accepted only if no retained later vertex points to it. Every rejected
pivot has an incoming arc from an accepted later vertex. Consequently Q
outward-dominates P and is its outward kernel.

**Reverse proof.** Every finite acyclic digraph has a unique outward kernel:
all its sources must be selected, their out-neighbors cannot be selected,
and the same argument recurses after removing those vertices. Given P as
above, list it in reverse topological order, so all arcs point from later to
earlier positions. Pivot in that order. Earlier pivots delete no later member
of P, and domination ensures that nothing remains after all P pivots. The
unwinding output is an outward kernel of P by the forward proof, hence is Q
by uniqueness. The inclusion formulation is equivalent to independence of Q
and its outward domination of P.

**Completeness is separate from independence.** Each vertex is reached in
at most one arc from P; each member of P is reached in at most one arc from Q.
Concatenating these paths gives two-step coverage of the entire graph.
No weighted coverage estimate has been used in this argument.

An adaptive randomized policy has no larger support: after fixing its random
choices, every run is a pivot sequence with such a certificate. Conversely,
every certified output is obtainable by a deterministic sequence. For any
fixed graph and weights, optimizing expected coverage over all such policies
therefore equals maximizing coverage over certified outputs. This observation
does not produce an efficient optimizing algorithm or a half-coverage bound.

## 2. Source preprocessing is not silently identified with unrestricted CL

Forcing all current sources can be simulated by single pivots: sources are
independent, no arc points into them, and their order does not matter. Hence
the source-aware family is a subset of the characterized family. It can be a
proper subset. On the directed path s to t to l, unrestricted CL can pivot t,
then s, and return just s; source preprocessing returns s and l. Both outputs
are complete, but only the second belongs to the source-aware family.

Accordingly, the acyclic-certificate theorem is not claimed as a sufficient
condition for source-aware attainability. The obstruction and exact optimized
coverage proved next apply to both variants, including all possible adaptive
choices in their source-free residuals.

## 3. A unique optimal quasi-kernel can be inaccessible to every policy

Let T be any regular tournament on 2r+1 vertices, for any integer r at least
one. Add three vertices q, t and z, with exactly these inter-module arcs:

```math
q\to t,\quad t\to q,\quad t\to z,\quad z\to q,
\qquad q\to V(T),\qquad V(T)\to t.
```

Retain the tournament arcs and add no others. Give every vertex of T weight
one and the three added vertices weight zero. All vertices lie on directed
routes through T, t, z and q, so the graph is strongly connected, source-free
and loopless. Its order is 2r+4.

The singleton q is a complete quasi-kernel: it covers T and t directly, and
reaches z through t. It covers the entire positive weight 2r+1.

**It is never a CL output.** The certificate theorem makes the obstruction
particularly direct. If q is the output, a certificate P contains q. To
outward-dominate z, P must contain either z itself or its only predecessor t.
But q and t form a digon. If t is excluded, P contains z, and to dominate z
from q within P as required for q to be its kernel is impossible: q does not
point to z. Equivalently, the containment P within the closed neighborhood
of q excludes z and forces the digon with t. No certificate exists.

The same fact can be seen during recursion, including source preprocessing.
Removing z before pivoting q requires pivoting t or z, each of which also
removes q. If q is pivoted while z is still present, t is deleted and z becomes
a source of the residual. Every residual quasi-kernel must select z; on
unwinding z rejects q. There is no probabilistic assumption here.

**Exact optimized coverage over the entire algorithmic family.** Every CL
output excludes q. The only outside vertex pointing into T is q. Since T is
a tournament, an independent output contains at most one vertex of T. Such
a vertex covers exactly r+1 vertices of T; selecting no vertex of T covers
none. Thus every output, under every policy, covers weight at most r+1.

This upper bound is attained under both variants: first pivot t. This deletes
t, q and z, leaving exactly T. Recursion on T returns a complete quasi-kernel,
necessarily a singleton. That selected tournament vertex points to t, so t
is rejected. Regularity gives final covered weight r+1 regardless of the
residual pivot policy, including forced sources.

It follows that

```math
\max_{\text{adaptive CL policies}}\mathbb E[w(N^+[Q])]
=r+1,
\qquad
\frac{r+1}{2r+1}\longrightarrow\frac12.
```

The maximum is the same with source preprocessing. No universal factor
strictly greater than one half of total weight is possible for either family.
This still leaves the desired factor one half entirely open.

Moreover q is the **unique** maximum-weight quasi-kernel, not merely one missed
optimum. It is adjacent to every other vertex, so a quasi-kernel containing it
is its singleton. Every independent set excluding it covers at most r+1 of T,
by the same argument. Since r+1 is strictly below 2r+1, no alternative optimum
is algorithmically attainable. The singleton q is also coverage-undominated:
a quasi-kernel whose closed coverage contained its coverage would cover all T
and therefore would have to equal it.

## 4. The exact remaining constructive question

The entire unrestricted algorithmic family is now specified without local
scores. The unanswered sufficient statement is that every source-free weighted
digraph has an acyclic outward-dominating certificate P whose outward kernel
Q satisfies

```math
w(N_D^+[Q])\ge\frac12w(V(D)).
```

This would imply weighted half-coverage, but it has not been proved equivalent
to it. In particular, one cannot first choose a globally optimal quasi-kernel
and assert that some pivot sequence realizes it: the family above disproves
that assertion even for a unique optimum and for a coverage-undominated set.
For the source-aware variant one must additionally justify the forced-source
schedule, rather than treating every acyclic certificate as attainable.

Any backward invariant must control which pivots become rejected by the
conditional residual output. An acyclic pivot set by itself gives completeness,
not half of the original one-step covered weight. The example shows a full
factor-two loss relative to the unrestricted optimum in the limit; it does
not show a loss below the half-total target. No rejection-aware lower bound
establishing that target was obtained in this bounded analytic pass.

## 5. Exact checks

Run the standard-library certificate:

```sh
python3 research/small-quasi-kernel/randomized_construction_certificate.py
```

For regular carousel tournaments with r equal to 1, 2 and 3, it enumerates all
adaptive CL outputs by residual dynamic programming, with and without source
preprocessing. Independently it enumerates every acyclic dominating certificate
and computes its unique outward kernel, checking equality with the unrestricted
output family. It checks all complete quasi-kernels for uniqueness of the
weighted optimum, strong connectivity, and exact optimized ratios 2/3, 3/5
and 4/7. The directed-path fixture checks the distinction between the variants.
All checks pass. These fixed instances test the implementations and formulas;
the all-parameter statements are proved above, not inferred from enumeration.
No random screen, new dependency, Lean claim, or solved-conjecture entry is
part of this checkpoint.
