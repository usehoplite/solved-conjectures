# Weighted sharp coverage: SCC and module reduction

30 November 2026. **Research support only; full SQK and weighted sharp
half-coverage remain unproved.** This note proves decomposition implications
and isolates the prime strongly connected obligation. It makes no novelty,
publication, or Lean-verification claim. The ordinary weighted SCC argument
is acknowledged to the parallel `thr_570686e5806f476e8320a27005dd43d6` lane; the sharp extension
and substitution accounting are recorded together here for review.

## 1. Definitions and exact target

A digraph is finite and loopless, with at most one arc in each ordered
direction; digons are permitted. Weights are arbitrary nonnegative real
numbers, including zero. Write $`w(X)=\sum_{x\in X}w(x)`$ and $`W=w(V(D))`$.
For a vertex set Q, its closed outward neighborhood is $`C_D(Q)=N_D^+[Q]`$,
and its open outward neighborhood is $`N_D^+(Q)=C_D(Q)\setminus Q`$.
A complete outward quasi-kernel is an independent set Q from which every
vertex is reached by a directed path of length at most two, including paths
of length zero. Define ordinary and sharp scores by

```math
c_D(Q)=w(C_D(Q)),\qquad
s_D(Q)=w(N_D^+(Q))+\tfrac12w(Q).
```

Ordinary weighted half-coverage asks for a complete Q with $`c_D(Q)\ge W/2`$;
sharp weighted half-coverage asks for $`s_D(Q)\ge W/2`$. The latter is equivalent
to

```math
w(N_D^+(Q))\ge w(V(D)\setminus C_D(Q)).
```

The empty graph has the empty quasi-kernel and both scores zero. A singleton
is strongly connected under length-zero reachability and satisfies the sharp
target with its singleton quasi-kernel. No source-free assumption is imposed
on the general statements. Nontrivial strongly connected graphs are
source-free, whereas induced subgraphs and modules need not be.

## 2. Source-SCC gluing, with the correct induction hypothesis

**Ordinary reduction.** Fix a weighted graph D. Suppose every nonempty
strongly connected induced subgraph of D, with its restricted weights, has
ordinary weighted half-coverage. Then D does too. The same implication holds
with ordinary replaced everywhere by sharp.

Prove this by induction on the number of vertices, using the empty case above.
Choose a source SCC S of a nonempty D: no arc enters S from outside. Apply
the stated hypothesis to $`D[S]`$, obtaining a complete quasi-kernel $`Q_S`$.
Put

```math
A=N_D^+(Q_S)\setminus S,\qquad
R=V(D)\setminus(S\cup A).
```

Induction applies to the **new induced graph** $`D[R]`$: each of its strongly
connected induced subgraphs is also an induced subgraph of D with the same
arcs and weights. Obtain $`Q_R`$ there. The hypothesis is not merely about the
original SCCs, since deleting A can split other original SCCs.

Set $`Q=Q_S\cup Q_R`$. There is no arc from $`Q_R`$ to $`Q_S`$ because S is
a source SCC, and no arc from $`Q_S`$ to R by the definition of A. Thus Q is
independent. It two-reaches S internally, reaches A directly, and two-reaches
R internally. Hence Q is complete, separately from the score calculation.
The regions S, A and R are disjoint, so

```math
c_D(Q)\ge c_{D[S]}(Q_S)+w(A)+c_{D[R]}(Q_R),
\qquad
s_D(Q)\ge s_{D[S]}(Q_S)+w(A)+s_{D[R]}(Q_R).
```

The second inequality uses coefficient one half for selected vertices in S
and R, coefficient one for their respective local open neighborhoods, and
coefficient one for A; A contains no selected vertex. Additional cross-region
coverage can only increase these scores. Applying the corresponding local
half bounds gives at least

```math
\tfrac12w(S)+w(A)+\tfrac12w(R)\ge\tfrac12W.
```

Thus either universal weighted target reduces to strongly connected graphs.
This is a gluing proof, not an assertion that SCCs are modules.

## 3. Sharp substitution equation

Let H be a loopless quotient digraph and replace each vertex i by a
**nonempty** loopless digraph $`D_i`$, on disjoint vertex sets $`V_i`$.
For each quotient arc $`i\to j`$, put every arc from $`V_i`$ to $`V_j`$;
put no other inter-fiber arcs. Internal arcs are those of the $`D_i`$.
This defines the substitution D. Assign quotient weight $`W_i=w(V_i)`$,
retaining nonempty fibers even when $`W_i=0`$.

Suppose the quotient with these weights has a sharp complete quasi-kernel I,
and each selected fiber $`D_i`$, for $`i\in I`$, has a sharp complete
quasi-kernel $`Q_i`$ with its original vertex weights. Then
$`Q=\bigcup_{i\in I}Q_i`$ is independent: each local set is independent and
there are no arcs between selected fibers. Each $`Q_i`$ is nonempty because
its fiber is nonempty and it must be complete.

Q two-reaches every selected fiber internally. A fiber in $`N_H^+(I)`$ is
reached directly. Every remaining fiber is reached through a quotient path
of length two; choose any vertex of its intermediate fiber, which exists by
nonemptiness. Thus Q is complete. For the sharp score there is an exact equation:

```math
s_D(Q)
=\sum_{j\in N_H^+(I)}W_j+\sum_{i\in I}s_{D_i}(Q_i)
\ge\sum_{j\in N_H^+(I)}W_j+\tfrac12\sum_{i\in I}W_i
=s_H(I)\ge\tfrac12W.
```

Indeed selected fibers contribute precisely their local sharp scores;
out-neighbor fibers contribute their entire weight; all other fibers make
no one-step contribution. Local ordinary half-coverage cannot replace local
sharp half-coverage in this equation. In a selected fiber the score is its
open covered weight plus half its selected weight, not its closed covered
weight. Similarly, using merely ordinary quotient half-coverage does not
justify the displayed sharp inequality.

## 4. Reduction to prime strongly connected weighted instances

A module M is a nonempty vertex set such that every vertex outside M has
uniform adjacency to M in each direction separately: it points to all of M
or none, and receives arcs from all of M or none. It is nontrivial and proper
when $`2\le |M|\le |V(D)|-1`$. A graph is prime here if it has no such module;
this convention includes graphs of order one or two.

**Reduction theorem.** If every prime strongly connected finite loopless
digraph, with every nonnegative real weighting, has sharp half-coverage,
then every finite loopless weighted digraph has sharp half-coverage.

Suppose otherwise and choose a counterexample with the least number n of
vertices among all weighted digraphs. Empty and singleton graphs are not
counterexamples. If it is not strongly connected, every strongly connected
induced subgraph is smaller, so minimality and Section 2 contradict failure.
Thus the counterexample D is strongly connected.

If D has a nontrivial proper module M, contract it to one quotient vertex m,
retaining all other vertices and discarding internal loops at m. Uniform
adjacency makes D exactly a substitution into this quotient: the fiber at m
is $`D[M]`$ and all other fibers are singletons. The quotient has
$`n-|M|+1\lt n`$ vertices and the module has fewer than n vertices.

The quotient is strongly connected. For any two quotient vertices, choose
representatives in D and a directed path between them. Project the path to
the quotient, deleting consecutive repetitions of m. Each remaining step is
a quotient arc; removing any further repetitions gives a directed path.
This also covers paths whose start or end lies in M. The proof does not
assert that $`D[M]`$ is strongly connected.

By vertex minimality, the weighted quotient (using weight $`w(M)`$ at m)
and every fiber satisfy the sharp target. This application is to **all smaller
weighted digraphs**, not just induced subgraphs with restricted original
weights. Choosing one representative of M realizes the quotient as an induced
subgraph up to isomorphism, by uniform adjacency, but its representative must
receive the aggregated weight $`w(M)`$ rather than its original weight.
Section 3 gives a sharp quasi-kernel of D,
a contradiction. Therefore a minimal counterexample must be prime and
strongly connected, contrary to the proposed hypothesis.

The converse implication is immediate by restriction. This is a reduction
of the universal sharp target, not a proof of the prime strongly connected
case. That case is the exact unproved obligation.

## 5. Universal weighted Large implies Sharp: source and quantifiers

The primary source is Ai, Liu and Peng, *A Variable Version of the Quasi-Kernel
Conjecture*, Electronic Journal of Combinatorics 32(2), P2.53 (2025),
[Proposition 6(a), proof on pages 7–8](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p53/pdf/),
DOI 10.37236/13653. The statement and proof were checked directly. The paper
uses inward neighborhoods and paths toward the selected set; reverse all
arcs for the present convention. Its proposition is a universal unweighted
Large/Sharp equivalence, including sink-free versions. The weighted extension
below follows its triangle argument and is stated explicitly rather than
attributed verbatim to that proposition.

Let $`P_b`$ mean: for every finite loopless D and every nonnegative real w,
there is a complete Q with

```math
w(N_D^+(Q))+b\,w(Q)\ge\tfrac12W.
```

Assume universal ordinary weighted half-coverage, namely $`P_1`$. If $`P_b`$
holds, replace each vertex v of an arbitrary D by a directed triangle,
assigning each of its three vertices weight $`w(v)/3`$. Inter-fiber arcs
follow D as in Section 3. Total weight remains W, including zero-weight fibers.
Apply $`P_b`$ to this new weighted graph, obtaining $`Q'`$.

A selected triangle contains exactly one selected vertex, since it is a
tournament. Projection gives an independent set Q of quotient vertices.
Every original vertex outside Q is two-reached from Q: project a two-step
witness to any vertex of its fiber and delete repeated fiber labels. Thus Q
is complete in D. Each selected triangle contributes $`w(v)/3`$ selected
weight and $`w(v)/3`$ open-neighborhood weight; every out-neighbor fiber of Q
is fully covered. No other fiber has one-step coverage. Consequently

```math
w'(N^+(Q'))+b\,w'(Q')
=w(N_D^+(Q))+\frac{b+1}{3}w(Q).
```

Hence $`P_b\Rightarrow P_{(b+1)/3}`$. Iterating from one gives
$`b_k=\tfrac12+\tfrac{1}{2\cdot3^k}`$. For a fixed D and w there are finitely
many complete quasi-kernels. One occurs for infinitely many k; passing to
that subsequence in its inequality gives $`P_{1/2}`$ for D and w. D and w
were arbitrary. The reverse implication follows from nonnegative weights,
so the two **universal weighted** statements are equivalent.

The iteration requires the hypothesis for every triangle substitution at
**every iteration**. It works on a class closed under these substitutions,
but does not give an ordinary-to-sharp implication on a fixed graph. In
particular, prime digraphs are not closed under nontrivial triangle
substitution: the fibers are proper modules. Ordinary weighted half-coverage
only on prime strongly connected graphs cannot be substituted for the sharp
hypothesis in Section 4 by invoking this iteration.

For clarity, a separate replication argument transfers a universal unweighted
ordinary or sharp statement to its weighted version. For positive integer
weights replace each vertex by an independent fiber of that size, with
complete inter-fiber arcs. Given a complete quasi-kernel, saturate every fiber
it meets. This preserves independence and completeness and cannot decrease
either score: newly selected twins have no adjacency to any selected vertex,
so were not already open neighbors. Projection is complete, and after
saturation the unweighted score is exactly the corresponding weighted score.
Scaling handles positive rational weights. Approximate arbitrary nonnegative
real weights by positive rational weights on the same finite graph; a
constant quasi-kernel subsequence passes the inequality to the limit. Thus
zero weights do not require empty fibers.

For a class-restricted use, this replication argument requires that class to
contain the relevant independent blowups; this closure is not automatic.
The prime class lacks it. Neither independent-blowup closure nor triangle
closure is assumed for the prime reduction. No equivalence is a proof of
its antecedent, and the sharp prime strongly connected lemma remains unproved.
