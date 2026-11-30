# Witness-coupled recombination can realize arbitrary mixed clauses

Research checkpoint, 30 November 2026. **The Small Quasi-kernel Conjecture
and universal weighted half-coverage remain unproved.** This note gives a
structural obstruction to reducing two-quasi-kernel recombination to
component implications or SCC closure. No Lean verification or literature
novelty claim is made. The outcome is a general realization argument, not a
random screen or an asserted counterexample to either conjecture.

The conventions are finite loopless digraphs, digons allowed, independent
selected sets, and paths **from** the selected set of length at most two.
All constructed digraphs are strongly connected and source-free. The
[global exchange](GLOBAL-EXCHANGE.md) and
[weighted exchange](WEIGHTED-EXCHANGE.md) checkpoints remain dependencies;
their exhausted mechanisms are not reproved. The coordinator's integrated
checkpoint at `e2fe7cfb` and source-component composition were consulted.

## 1. Why ordinary cross-adjacency components are not the whole constraint

Let $`Q,P`$ be complete quasi-kernels. The underlying adjacency graph on
$`Q\mathbin{\triangle}P`$ is bipartite, with parts $`Q\setminus P`$ and
$`P\setminus Q`$. Its connected components give an independence-safe family
of hybrids: retain $`Q\cap P`$ and, for each component, take either its
$`Q`$-side or its $`P`$-side. There are no cross-component adjacency edges,
and common selected vertices have no neighbors in either original set.
Thus every such hybrid is independent.

Set variable $`x_i=0`$ for its $`Q`$-side and $`x_i=1`$ for its $`P`$-side.
For each vertex $`v`$, list every selected start in $`Q\cup P`$ from which
$`v`$ is reachable within two arcs in the **original graph**. A witness in
$`Q\cap P`$ makes the constraint automatic. Otherwise completeness at $`v`$
is the disjunction of $`\neg x_i`$ for its $`Q`$-side witnesses and
$`x_j`$ for its $`P`$-side witnesses. Tautological clauses can be discarded.
Every remaining clause has both signs: the all-zero assignment represents
complete $`Q`$ and the all-one assignment represents complete $`P`$.

This description alone is only a feasibility characterization. The question
is whether the fact that these clauses arise from actual two-step witnesses
forces stronger closure properties. The answer is **no in general**, even
for a minimum-size tie-break among genuine global weighted maximizers.

## 2. Realization theorem

Consider any finite conjunction $`\Phi`$ of clauses on $`n\ge1`$ Boolean
variables, with at least one non-tautological clause. Drop tautological clauses and
write each clause as

```math
\bigvee_{i\in A_j}\neg x_i\;\lor\;
\bigvee_{i\in B_j}x_i,
\qquad A_j\ne\varnothing,\quad B_j\ne\varnothing,\quad A_j\cap B_j=\varnothing.
```

There is a strongly connected loopless digraph with two complete
quasi-kernels $`Q,P`$ whose cross-adjacency components are individual pairs,
and whose complete component hybrids correspond **exactly** to the
satisfying assignments of $`\Phi`$.

### Construction

For each variable use four vertices $`q_i,p_i,a_i,b_i`$. For each clause use
one vertex $`c_j`$, and add a hub $`z`$. Put in exactly the following arcs:

```math
q_i\to p_i,\quad p_i\to q_i,\quad
q_i\to a_i,\quad p_i\to b_i,\quad
a_i\to z,\quad b_i\to z,\quad
z\to q_i,\quad z\to p_i,
```

and, for each clause,

```math
a_i\to c_j\ (i\in A_j),\qquad
b_i\to c_j\ (i\in B_j),\qquad c_j\to z.
```

There are no other arcs. The order is $`4n+m+1`$ for $`m`$ clauses. Define

```math
Q=\{q_1,\ldots,q_n\},\qquad
P=\{p_1,\ldots,p_n\},\qquad
H_x=\{q_i:x_i=0\}\cup\{p_i:x_i=1\}.
```

### Connectivity and independence

Every vertex reaches $`z`$: intermediate and clause vertices do so directly;
endpoints do so via their own intermediate. From $`z`$ one reaches every
endpoint, then every intermediate, then every clause because each clause is
nonempty. Thus the graph is strongly connected and in particular source-free.
There are no loops. The only edges among endpoints are the paired digons.
Consequently $`Q,P`$ are independent and their cross-adjacency components
are exactly $`\{q_i,p_i\}`$. Every $`H_x`$ is independent.

### Exact two-step witnesses

Every hybrid two-reaches both endpoints and both intermediates of each
variable: for example, choosing $`q_i`$ reaches $`a_i`$ directly and
$`b_i`$ by $`q_i\to p_i\to b_i`$. It reaches $`z`$ through its selected
endpoint's intermediate. Thus only clause vertices impose constraints.

The only endpoint starts reaching $`c_j`$ within two arcs are precisely

```math
\{q_i:i\in A_j\}\cup\{p_i:i\in B_j\}.
```

Indeed, the last arc into $`c_j`$ must come from one of its specified
intermediates. Its only incoming endpoint is the corresponding $`q_i`$ or
$`p_i`$. A selected partner would need three steps, not two. The hub adds
no shortcut into a clause vertex. Therefore

```math
H_x\text{ is a complete quasi-kernel}
\quad\Longleftrightarrow\quad x\models\Phi.
```

The all-zero and all-one assignments satisfy every mixed clause, so $`Q,P`$
are complete. This proves the realization theorem with independence and full
two-step reachability checked separately.

## 3. Genuine global weighted maximizers do not remove this expressivity

Give every endpoint $`q_i,p_i`$ weight one and every other vertex weight zero.
Every feasible hybrid one-step covers all $`2n`$ endpoints and thus attains
**the global maximum possible covered weight**. This is not stationarity
under a restricted exchange family.

Moreover, among all complete quasi-kernels attaining this global maximum,
the minimum-cardinality ones are exactly the feasible hybrids.

To prove this, observe that $`z`$ is adjacent to every other vertex. An
independent set containing it can only be $`\{z\}`$, which does not
reach any clause vertex in two arcs. There is at least one clause, so no
complete quasi-kernel contains $`z`$. For a complete quasi-kernel without
$`z`$ to one-step cover both $`q_i,p_i`$, it must select one of them:
the only incoming neighbors of an endpoint are its partner and $`z`$.
Independence permits at most one. Hence any global weighted maximizer has
at least $`n`$ selected vertices. The size-$`n`$ ones are precisely hybrids,
and completeness is precisely $`\Phi`$.

This does **not** exhibit a below-half global maximizer. These maxima cover
all positive weight. It establishes that global maximality, even with this
natural lexicographic size tie-break, does not by itself turn the witness
system into implications, Horn clauses, or an SCC-closed set family. A
successful argument could still exploit the additional hypothetical
below-half deficit; the realization theorem makes no claim against that.

## 4. Concrete failure of implication and SCC closure

Use three variables and two clauses

```math
(\neg x_1\lor x_2\lor x_3)
\;\land\;
(x_1\lor\neg x_2\lor\neg x_3). \tag{1}
```

All eight assignments are feasible except `100` and `011`. In particular:

- `110` and `101` are feasible, but their coordinatewise intersection `100`
  is not.
- `010` and `001` are feasible, but their coordinatewise union `011` is not.
- `110`, `101`, and `000` are feasible, but their coordinatewise majority
  `100` is not.

Sets closed under directed implications, equivalently unions of SCCs
satisfying the appropriate successor-closure constraints, are closed under
both intersection and union. Thus no exact component implication graph can
represent these feasible exchanges. The majority failure also rules out
an exact 2-CNF description, even with existential auxiliary variables:
satisfying assignments of a two-literal clause are majority-closed, since
if the majority falsified both literals, two subsets of at least two among
three assignments would intersect in an assignment falsifying both.
Conjunction preserves this property, and projection preserves it by choosing
three auxiliary witnesses and taking their majority as well.

A conservative implication graph can force more simultaneous swaps, but it
then discards valid recombinations. For example, interpreting a constraint
$`x_1\Rightarrow(x_2\lor x_3)`$ as separate implications to both variables
loses assignments `110` and `101`. The disjunctive choice cannot be replaced
by mandatory pairwise dependencies without losing information.

At the opposite extreme, the mixed clauses

```math
\neg x_i\lor x_{i+1}\quad(1\le i\le n),\qquad x_{n+1}=x_1,
```

force only the all-zero and all-one assignments. The realization theorem
produces arbitrarily many independent adjacency components whose only
complete component exchanges switch **all** components simultaneously.
Here SCC closure is exact, but reduces the proposed recombination to its
two original endpoints and supplies no new candidate. The issue is not a
failure to account for the directed six-cycle; arbitrary higher-order
mixed constraints really occur in digraphs of the target class.

## 5. Quantitative limitation of fixed-pair recombination

For every hybrid, its one-step coverage is exactly

```math
C(H_x)=\{q_i,p_i:1\le i\le n\}
\cup\{a_i:x_i=0\}\cup\{b_i:x_i=1\}.
```

No clause vertex and no hub belongs to this set. Thus its scalar weighted
coverage objective is an affine Boolean objective

```math
w(C(H_x))=
\sum_i\bigl(w(q_i)+w(p_i)+w(a_i)\bigr)
+\sum_i x_i\bigl(w(b_i)-w(a_i)\bigr), \tag{2}
```

subject to the arbitrary mixed clauses $`\Phi`$. Nonnegative vertex weights
allow arbitrary signed coefficients in (2). Feasibility always includes both
constant assignments, but no generic implication/SCC exchange rule optimizes
this full constrained objective just from component dependencies.

There is also no positive universal coverage guarantee for hybrids of an
**arbitrary fixed pair**, even if every feasible hybrid is considered.
Put positive weight only on clause vertices. All hybrids cover weight zero.
Yet the independent set

```math
U=\{a_i,b_i:1\le i\le n\}
```

is a complete quasi-kernel covering all that positive weight. It reaches
all endpoints through $`z`$ in two arcs, covers $`z`$ and all clauses
directly, and includes every intermediate. This verifies independence and
completeness of the useful replacement; it lies outside the endpoints of
the chosen pair.

The two weight choices serve different purposes. Endpoint weights show
arbitrary witness constraints at genuine global optima. Clause weights
show the lack of a universal quantitative guarantee for arbitrary fixed-pair
recombination. **They cannot be combined to claim a global optimum below
half.** No such claim or counterexample has been obtained.

## 6. Exact remaining gap

A general SCC-switching theorem cannot follow from the proposed witness
encoding: the encoded systems include all mixed Boolean clause systems,
not just binary implications, and even true SCC locks may allow only a
whole-set swap. To obtain a weighted contradiction from a hypothetical
below-half global maximizer $`Q`$, a successful argument must use more than
independence components and feasibility of their witness clauses. It must
choose another complete quasi-kernel $`P`$ with a quantitatively favorable
relationship to the uncovered weight, or construct a replacement outside
$`Q\cup P`$, and prove the claimed coverage gain while preserving the full
witness constraints.

No noncircular choice theorem of this strength was proved in this bounded
pass. The realization and closure obstructions are substantive restrictions
on that mechanism, not a solution of the weighted conjecture or SQK.
They do not rule out a carefully chosen pair, higher-order hypergraph
methods, or an argument exploiting a hypothetical global coverage deficit.

## Exact certificates

Run:

```sh
python3 research/small-quasi-kernel/witness_recombination_probe.py
```

The standard-library verifier reuses [exchange_probe.py](exchange_probe.py).
It checks the construction, exact endpoint witness sets, independence,
strong connectivity, all hybrid assignments, and actual two-step
completeness against a second set-based implementation. Its fixed
certificates are the 15-vertex two-clause obstruction, cyclic implication
locks on 2, 3 and 5 variables, and one specified higher-arity conjunction.
It verifies intersection/union/majority failure, exact one-step coverage,
and the independent complete replacement $`U`$. For the 15-vertex fixture
it additionally enumerates all selected sets of size at most three and
confirms exactly six minimum-size global endpoint-weight maximizers.

These are exact finite certificates supporting the construction; the
universal realization theorem is proved above, not inferred from a screen.
No random graph search, new dependency, Lean file, or publication index
change is included.
