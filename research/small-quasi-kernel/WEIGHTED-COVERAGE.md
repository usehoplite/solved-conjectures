# Global weighted coverage: exact obstructions and a remaining mixed-strategy gap

Research checkpoint, 30 November 2026. **The Small Quasi-kernel Conjecture is not solved here.** There is no Lean proof of the full conjecture, or of the new diagnostic statements in this note. The finite certificates use Python integers and exact rational arithmetic. They refute proposed sufficient mechanisms, not either quasi-kernel conjecture.

## 1. Target and transfer theorem: keep the quantifiers

All digraphs are finite and loopless, opposite arcs are allowed, and paths go **from** the quasi-kernel. A complete quasi-kernel means an independent set reaching every vertex in at most two arcs. A kernel is an independent set reaching every vertex in at most one arc. Write a set's closed out-neighborhood as $`C_Q=N_D^+[Q]`$. The empty digraph has the empty quasi-kernel.

The exact target is that every source-free digraph has such a set of size at most half its order. The sources checked in the parent campaign, and re-read for this lane, are:

- [Ai–Gutin–Liu–Meng, arXiv:2610.23487v1](https://arxiv.org/html/2610.23487v1), Theorem 1.3 and Corollary 1.4.
- [Spiro, arXiv:2611.22881v1](https://arxiv.org/html/2611.22881v1), Conjectures 1.1–1.2 and the stated partial bounds.
- The existing [research notebook](../../docs/small-quasi-kernel-research.md), including its refutation of extending arbitrary independent-set coverage to a complete quasi-kernel.

For a **fixed** source-free digraph, the transfer theorem assumes the following property; it does not prove it universally:

```math
W_\theta(D):\quad
\forall f:V(D)\to\mathbb Z_{\ge0}\quad
\exists Q\text{ a quasi-kernel}\quad f(C_Q)\ge\theta f(V(D)).
```

For $`0<\theta\le1/2`$, this hypothesis gives

```math
\gamma_2(D)\le
\left\lfloor(1-\theta)\alpha(D)+\theta\mu\right\rfloor
\le\left\lfloor(1-\theta)|V(D)|\right\rfloor.
```

Here the matching defining $`\mu`$ is in the underlying undirected graph between a maximum independent set and its complement. At one half this supplies the desired bound **if** the weighted hypothesis is established.

The universal small and large assertions are equivalent. Obtaining the weighted hypothesis from the universal large assertion uses independent blowups; this does not license replacing a local hypothesis by an already-proved universal fact. Neither cited paper solves the full target.

## 2. Variant A: distributions over completed quasi-kernels

Let $`\mathcal Q(D)`$ be the finite family of all complete quasi-kernels and let $`A_{vQ}=1`$ when $`v\in C_Q`$, and zero otherwise. For nonempty vertex set, finite minimax gives

```math
\lambda(D)
=\max_{p\in\Delta(\mathcal Q(D))}\min_{v\in V(D)}\sum_Q p_Q A_{vQ}
=\min_{w\in\Delta(V(D))}\max_{Q\in\mathcal Q(D)}w(C_Q).
```

Thus $`W_{1/2}(D)`$ is equivalent to $`\lambda(D)\ge1/2`$. Integer, rational and real nonnegative weights give the same assertion: a strict real counterexample has a rational approximation preserving all the finitely many strict inequalities, and denominators can then be cleared. This is an exact LP characterization, **not** a lower-bound proof.

It is safe to restrict this LP to inclusion-maximal independent sets that are **already** quasi-kernels: adding a nonadjacent vertex to a complete quasi-kernel preserves completeness and only enlarges its closed out-neighborhood. This does not extend an arbitrary independent set to a quasi-kernel while preserving coverage.

### Minimum-size support is invalid

Take vertices 0–3 and precisely the arcs

```text
0 -> 1,  0 -> 2,  1 -> 3,  2 -> 0.
```

This graph is source-free. Its unique one-vertex quasi-kernel is $`\{0\}`$, which does not one-step cover vertex 3. Therefore every distribution supported on minimum-cardinality quasi-kernels covers weight concentrated at 3 with probability zero. In contrast, $`\{1,2\}`$ is a kernel and covers every vertex. Restricting the optimization to small sets discards relevant weighted-coverage strategies.

### Uniform sampling over all completed quasi-kernels has no constant guarantee

Let $`T`$ be the cyclic regular tournament on $`2r+1`$ vertices, with arcs of differences 1 through $`r`$ modulo $`2r+1`$. Add vertices $`a,b`$ with all arcs

```math
a\to T,\qquad T\to b,\qquad b\to a.
```

The result is a source-free tournament. Every vertex is a king: the two new vertices reach the other layers in two steps, while each vertex of $`T`$ reaches $`a`$ through $`b`$ and reaches its own tournament within two steps. Every quasi-kernel is therefore a singleton, and all singleton sets occur. Only the choices $`a`$ and $`b`$ one-step cover $`a`$.

For unit weight at $`a`$, uniform sampling over **all** complete quasi-kernels has expected coverage

```math
\frac{2}{2r+3}\longrightarrow0.
```

This is a global-distribution obstruction, not a pivot-rule calculation. A favorable nonuniform distribution is not ruled out.

### Even two globally chosen support sets are insufficient

In the Paley tournament on seven vertices, the arcs have differences $`\{1,2,4\}`$ modulo seven. Its quasi-kernels are singletons. Any two closed out-neighborhoods cover only six vertices at most, so a distribution on at most two quasi-kernels misses some vertex completely. Uniform sampling on all seven has marginal coverage $`4/7`$. The verifier checks both claims exactly.

## 3. Variant B: exact separation and its finite blowup certificate

The LP has rational data. If its optimum is strictly below one half, its dual yields a nonzero nonnegative integer vector $`f`$ such that

```math
2f(C_Q)\le F-1\quad\text{for every complete quasi-kernel }Q,
\qquad F=f(V(D)).
```

This is an explicit, noncircular obstruction certificate. It can be turned into an unweighted large-quasi-kernel counterexample without taking a limit. Put $`n=|V(D)|`$ and $`M=n+1`$, and replace each vertex $`v`$ by an independent bundle of size $`Mf(v)+1`$. Replace each original arc by all arcs between the corresponding bundles.

For any quasi-kernel of the blowup, its nonempty selected bundles project to an independent set $`K`$ of the original graph. Projecting paths shows that $`K`$ is a complete quasi-kernel. Its covered vertices in the blowup lie among the bundles indexed by $`C_K`$. Consequently

```math
2|C_{Q'}|
\le 2M f(C_K)+2|C_K|
\le M(F-1)+2n
=MF+n-1
=|V(D')|-1.
```

Thus **every** quasi-kernel of the blowup covers less than half its vertices. Source-freeness is preserved when the original graph is source-free. The projection and inequality are all that is needed; selected bundles need not be filled completely.

No such dual certificate for the unrestricted family was found. Producing one would refute the universal weighted/large assertion; proving none exists is exactly the missing general lower bound. Merely writing the primal and dual does not resolve that bound.

## 4. Variant C: reciprocal closed-coverage selectors

A tempting stronger invariant is the following deterministic condition $`R(D)`$:

- For every vertex $`v`$, choose a complete quasi-kernel $`Q_v`$ with $`v\in C_{Q_v}`$.
- For every pair of distinct vertices $`u,v`$, require $`u\in C_{Q_v}`$ or $`v\in C_{Q_u}`$.

If this invariant held, it would suffice. For any nonnegative weight vector of positive total weight $`F`$, double counting gives

```math
\sum_v f(v)f(C_{Q_v})
\ge \sum_v f(v)^2+\sum_{u\lt v}f(u)f(v)
=\frac{F^2+\sum_v f(v)^2}{2}.
```

The ordering in the pair sum is arbitrary. Taking the weighted average yields the stronger inequality

```math
\max_Q f(C_Q)\ge\frac{F^2+\sum_v f(v)^2}{2F}>\frac F2.
```

The implication is proved; the proposed universal invariant is **false**.

### Exact 22-vertex obstruction

Let $`T`$ be the Paley tournament on $`\mathbb Z/19\mathbb Z`$, with arcs of differences

```math
\{1,4,5,6,7,9,11,16,17\}.
```

It is a regular tournament with nine out-neighbors at each vertex, so every vertex is a king. Indeed, a nonking vertex in a tournament has an unreachable vertex that points to it and to every one of its out-neighbors, contradicting equal out-degrees.

The exact finite domination certificate is:

- Among the 969 triples of vertices, 57 cover 16 vertices, 513 cover 17, and 399 cover 18.
- Therefore no three vertices dominate all of $`T`$; neither can fewer vertices.
- The four vertices $`\{0,1,2,8\}`$ do dominate all of $`T`$.

These are exhaustive integer statements checked by [weighted_probe.py](weighted_probe.py), not floating-point optimizer output. In particular, the domination number is exactly four.

Now let $`D`$ be the disjoint union of a directed triangle $`H`$ and $`T`$. Every independent set contains at most one vertex of each tournament. To reach both components it must contain one in each, and every such pair is a quasi-kernel. There are exactly 57 complete quasi-kernels.

Suppose a reciprocal selector existed. For each $`v\in V(T)`$, its selected $`Q_v`$ contains one triangle vertex and therefore fails to one-step cover some $`u\in V(H)`$. Reciprocity then forces $`v\in C_{Q_u}`$. The three quasi-kernels indexed by vertices of $`H`$ each select one vertex of $`T`$. Those at most three selected tournament vertices consequently dominate every $`v\in V(T)`$, contradicting the exact domination certificate. This proves failure of the proposed invariant.

More generally, if a digraph $`H`$ has no kernel and has $`m`$ vertices, its disjoint union with a tournament of domination number greater than $`m`$ cannot satisfy $`R`$. The same argument uses the fact that each restriction to $`H`$ is a quasi-kernel with incomplete one-step coverage.

### The weighted conjecture survives the obstruction

Uniform sampling over the 57 pairs covers each triangle vertex with probability $`2/3`$ and each tournament vertex with probability $`10/19`$. Thus this graph satisfies the weighted half-coverage property for **every** nonnegative weight vector. In fact its LP value is exactly $`10/19`$: these marginals prove the lower bound, and uniform weight on the 19 tournament vertices gives the matching upper bound for every quasi-kernel.

Adding a new universal sink, with an incoming arc from every old vertex, produces a weakly connected 23-vertex obstruction. It creates no path between old components, cannot belong to a quasi-kernel, and is one-step covered by every old quasi-kernel. The complete quasi-kernels are unchanged, and their restrictions still violate reciprocity. The weighted certificate also survives, with sink coverage probability one.

The 22-vertex example is already source-free and oriented; the weakly connected extension is also source-free and oriented. Neither is a counterexample to the Small Quasi-kernel Conjecture: their quasi-kernels have size two.

### Why small successful screens did not establish the invariant

The exact constraint search passed on all 2,430 labeled source-free digraphs of order at most four, including the empty graph. A fixed-seed screen then passed on 10,945 source-free samples of orders four through eleven. The explicit 22-vertex example nevertheless refutes the universal statement. These earlier successes are retained only as a caution and reproducible diagnostic history.

The constraint representation is direct: variable $`v`$ chooses one available coverage mask containing $`v`$; assigning a mask that omits $`u`$ forces the mask chosen at $`u`$ to contain $`v`$. Coverage-dominated masks may safely be discarded. The concrete counterexample is proved by the domination reduction, not by trusting an infeasible CSP return value.

## 5. Exact next lemma: mixed rooted reciprocity

The deterministic selector is too rigid across components. A specific, still-unproved replacement is to choose for each vertex $`v`$ a probability distribution $`\mu_v`$ on complete quasi-kernels, supported on those whose closed out-neighborhood contains $`v`$. Put

```math
a_{uv}=\Pr_{Q\sim\mu_v}[u\in C_Q].
```

Require

```math
a_{vv}=1,\qquad a_{uv}+a_{vu}\ge1\quad(u\ne v).
```

These are explicit linear constraints on nonnegative variables $`x_{vQ}`$:

```math
\sum_Q x_{vQ}=1,\qquad
x_{vQ}=0\text{ if }v\notin C_Q,\qquad
\sum_{Q:u\in C_Q}x_{vQ}+\sum_{Q:v\in C_Q}x_{uQ}\ge1.
```

The same quadratic averaging proves the weighted half-coverage property if these constraints are feasible. The diagonal-one condition is an additional requirement not supplied by the usual half-coverage LP. Dropping it to one half makes the construction circular: a single already-half-covering distribution can then be used for every root.

This mixed condition survives the explicit obstruction. For a root in either tournament component, fix that root as the chosen vertex in its own component and choose a uniform vertex in the other. Same-component reciprocity follows from the tournament arc between each pair. Cross-component probabilities sum to $`2/3+10/19>1`$. The verifier checks the resulting 22-by-22 rational matrix exactly.

It also has a useful proved composition rule. If each disjoint component has mixed rooted reciprocity, the quadratic argument and finite minimax supply a half-covering distribution on each component. For a root in one component, use its rooted distribution there and independently use those half-covering distributions elsewhere. Within-component constraints are inherited; across components both terms are at least one half. Therefore the property is closed under disjoint union, unlike the rejected deterministic condition.

Source preprocessing is compatible as well: include all sources, delete their closed out-neighborhood, and extend every residual quasi-kernel by the sources. All removed vertices are covered with probability one, so all cross constraints are automatic. This is not a reduction to strongly connected graphs; interactions between source-free components with arcs between them still need an argument.

**Missing lemma:** every finite loopless source-free digraph admits mixed rooted reciprocity, or a different noncircular invariant sufficient to prove the unrestricted half-coverage LP bound. This note neither proves that lemma nor asserts that it is true. No inference from arbitrary independent-set coverage is used.

## 6. Reproducible checks and scope

Run:

```sh
python3 research/small-quasi-kernel/weighted_probe.py
python3 research/small-quasi-kernel/weighted_probe.py --search-samples 5000
```

The first command checks the explicit global-distribution obstructions; all 969 Paley-19 triple coverages; a dominating quadruple; all 57 complete quasi-kernels of the disjoint and universal-sink constructions; their exact fractional coverage; and the mixed rooted certificate. It also cross-checks the maximal-independent-set enumerator against brute force on all 4,166 loopless labeled digraphs of order at most four, and checks reciprocal selectors on their 2,430 source-free instances. The second additionally reproduces the historical fixed-seed random screen.

This is a bounded research result: two naive global distribution restrictions and one stronger reciprocal invariant have explicit obstructions; the exact LP and mixed-rooted conditions expose what remains unproved. The named conjecture, and its genuine Lean verification, remain open in this lane. No publication, solved claim, root index change, or assumed weighted premise is justified by these computations.
