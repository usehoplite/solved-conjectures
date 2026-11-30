# Independent mathematical review: Small Quasi-kernel checkpoints

## Verdict and exact scope

Reviewed 30 November 2026. **Accepted as supporting arguments only. The full
Small Quasi-kernel conjecture remains unproved.** No mathematical defect was
found in the specified reductions, obstruction arguments, or focused exact
certificates. Acceptance is not a novelty claim, external refereeing, a Lean
verification, or approval to publish a solved conjecture.

The target concerns finite loopless source-free digraphs, allowing digons,
with reachability **from** an independent selected set in at most two arcs.
The empty graph is included. Minimum means cardinality-minimum. One-step
closed coverage must not be confused with two-step completeness.

Only this review file is changed. The earlier [Lean review](LEAN-REVIEW.md)
remains separate: its endpoint is a definition, not a theorem proving SQK.
No proof, verifier, Lean source, index, or PR is changed by this review.

## Source identities and procedure

Fetched the named branches and read the following exact objects, not their
possibly newer tips. Paths below are relative to `research/small-quasi-kernel/`.
All five revisions have the same root instructions as the review checkout;
no nested instructions apply to these files.

- Exchange, branch `hoplite/hyele-elea-e8a86aeb`, commit
  `8ac551ca0906fe660031c94eef895b7f9124ac0b`:
  `GLOBAL-EXCHANGE.md` and `exchange_probe.py`.
- Structural, branch `hoplite/delphoi-f17c066a`, commits
  `578ba3f991b7c63d419b0771b6d1446f7601c4b9` and
  `c413ac0fbce00e7cf82a25f76cd09e7754675d81`:
  `STRUCTURAL-INDUCTION.md` and `induction_probe.py`.
  The latter adds the tight-frontier discussion and explicit checker mode;
  the earlier default diagnostics are unchanged.
- Weighted, branch `hoplite/syrakousai-570686e5`, commit
  `0d1756e6cb8d4d427f7b08a1d106b4e2b6b904e9`:
  `WEIGHTED-COVERAGE.md` and `weighted_probe.py`.
- Reciprocal, branch `hoplite/laos-611037cb`, commit
  `fe64e7d323e2bf475f287f6c1e3e724886c6547b`:
  `RECIPROCAL-COVER.md` and `reciprocal_obstruction.py`.

The review independently traced the universal arguments and the enumerators'
independence, reachability, and completeness tests. Exact scripts were extracted
with `git show` into temporary storage and run without edits. No random screens
were run, and no finite pass was used to infer a universal positive assertion.

The scope of [Ai–Gutin–Liu–Meng, arXiv:2610.23487v1](https://arxiv.org/html/2610.23487v1),
Theorem 1.3 and Corollary 1.4, was also checked against the primary text:
Theorem 1.3 assumes weighted coverage; the corollary equates universal small
and large assertions. Neither establishes universal weighted half-coverage.
This is a targeted theorem-scope check, not a new literature/novelty audit.

## Argument-level findings

### Exchange and sink costs

In the triangle with private sink bundles, every complete quasi-kernel has
exactly one core vertex. Choosing a core vertex forces all sinks at its
predecessor, and no others are needed. This proves the minimum classification,
including unequal multiplicities and the coverage tie-break. The selected
sinks' sole adjacent parent gives the claimed Hall obstructions. Arbitrary
directed comparability adds only the other core vertices, not other sinks.

For bundle sizes $`(M,M,2)`$ and slack $`b\ge0`$, choosing $`M>b+2`$ makes the
size-three optimum unique. Omitting either of its two selected sinks forces a
new core choice and at least $`M+1>3+b`$ selected vertices. Thus even arbitrary
simultaneous exchanges below that cap do not repair Hall. These examples have
small quasi-kernels; they do not refute a lemma restricted to hypothetical
counterexamples exceeding half order.

The replacement criterion checks both independence and coverage of exactly
the vertices lost from the retained set. The sink-extension identity is valid:
restriction to the core is complete, every uncovered parent's sink is forced,
and selecting exactly those sinks preserves independence. Its minimization
must range over **all** core quasi-kernels. The four-vertex cost example
correctly shows why restricting to minimum core sets would be invalid.

### Structural induction and tight frontier

The corrected lift removes seed vertices hit by the residual quasi-kernel.
The deficit identities retain both cancellation and residual parity. Source
cleanup is sound: a subsequently discarded isolate has an earlier predecessor
that was deleted as an out-neighbor of a selected source, giving a two-arc
path. It cannot have lost that predecessor through an earlier isolate or a
selected source directly. The bookkeeping does not assume the initial
residual is source-free.

The Paley7 seed classification is exhaustive: a seed consists of leaves only,
or one core vertex with leaves outside its own bundle. In the second case
the surviving core is an in-neighbor triangle. The initial deficit is
$`2k-2+\ell_-`$ and no later cleanup saving is available. The nonpositive
budget fails for all nonempty seeds when $`k\ge2`$; the parity-aware claim is
correctly restricted to even $`k\ge2`$.

For a seed containing a core vertex, choosing residual root $`u`$ forces the
boundary leaves and the leaves at its predecessor. Cancellation removes the
original core vertex and selected leaves at $`u`$, leaving exact minimal
root-conditioned cost $`4k+1+\ell_s`$. Thus every such lift costs at least
$`4k+1`$, exceeding half order for $`k\ge6`$, whereas the actual optimum is
$`3k+1`$. This stronger assertion deliberately excludes leaf-only seeds.

For one new sink with parent $`p`$, restriction to the core gives

```math
\gamma(H_p)=\min\{\rho_p(H),\gamma(H)+1\}.
```

Omitting the sink requires covering its parent in one step; including it
costs at least one beyond the core minimum. Conversely, a minimum core set
that does not cover the parent can safely add the sink. Prescribed-parent
coverage exists by ordinary quasi-kernel existence and the corrected lift,
without a half-size guarantee.

Consequently, for an even tight core of order $`2m`$, tight frontier at $`p`$
is equivalent to the half-size bound on this specific one-sink extension.
A failure would give a genuine SQK counterexample, not just an auxiliary
obstruction. A sink-containing vertex-minimal counterexample must have odd
order and a tight even core, with every sink predecessor violating tight
frontier. Proving tight frontier alone would still leave sinkless minimal
counterexamples. No circular use of SQK is accepted here.

### Weighted coverage and reciprocal selectors

Finite minimax applies to the finite family of complete quasi-kernels.
Integer and real nonnegative weights are equivalent by rational approximation
of a strict separator and clearing denominators. Extending an **already
complete** set to a maximal independent set is safe; extending arbitrary
independent sets is not being assumed. Minimum-cardinality support, uniform
support, and two-set support fail exactly as described.

The blowup certificate preserves zero-weight vertices by using bundle sizes
$`(n+1)f(v)+1`$. Selected bundles project to an independent complete core set;
covered blowup vertices lie in its closed-coverage bundles. The integer gap
therefore survives the additive bundles, yielding strictly less than half
coverage. This proves the asserted obstruction implication, not the absence
of separators. Universal weighted coverage remains the missing assertion.

For the triangle plus Paley19, completeness requires one vertex from each
component, and regularity makes all 57 pairs complete. Reciprocity would
force three tournament choices to dominate Paley19, contradicting its exact
triple certificate. The universal-sink extension changes neither these pairs
nor that contradiction. Uniform coverage still gives marginals $`2/3`$ and
$`10/19`$. The mixed rooted certificate and its disjoint-union composition
are valid; neither proves the universal mixed rooted assertion.

### Strongly connected bridge and ordinary W composition

In the bridge construction, every complete quasi-kernel must be a cross-part
pair. Only $`\{b,t\}`$ can cover the whole triangle. For tournament labels
outside the closed coverage of $`t`$, reciprocity forces coverage by one of
the three triangle-labelled choices. Together with $`t`$ their tournament
coordinates would be a dominating set of at most four. The extra covered
vertex $`s`$ is already covered by $`t`$, so it creates no loophole.

The affine normalization of Paley67 quadruples is legitimate: translate an
arc tail to zero and divide by its square difference. The 2,080 normalized
cases exclude every dominating four-set. The displayed five-set dominates.
For this regular tournament all allowable cross-part pairs are complete,
giving 199 sets on 70 vertices and minimum marginal $`100/199`$. Necessity
of the pair form in the general proposition does not require every vertex
of an arbitrary strongly connected tournament to be a king; sufficiency for
all allowed pairs is used only for the regular explicit family. The regular
odd-bundle blowups preserve the domination obstruction by projection.

The source-component composition proves **ordinary W**, not rooted mixed
reciprocity. Remove the entire source SCC and the chosen set's external
out-neighbors. The union with a residual quasi-kernel is independent and
complete. Each external vertex is covered certainly if removed, or with
conditional probability at least one half if retained. Induction is valid
because every strongly connected induced subgraph of each residual is also
one of the original graph. Singleton SCCs and the empty residual cause no
exception. The missing strongly connected W or mixed-rooted construction
is not supplied by this composition lemma.

## Executed exact evidence

All commands below exited zero under Python 3.12.3, using the script at the
specified source revision:

- Exchange default: empty graph, six sink-family fixtures, and the weighted
  penalty fixture; finite classifications cross-checked by a set-based
  reachability definition independent of the bitset implementation.
- Structural default at `c413ac0f`: 4,166 loopless digraphs through order four,
  2,430 source-free instances, 40,053 valid lifts, and 15,289 cleanup lifts;
  all 45,055 nonempty independent seeds at Paley7 bundle size two and 86,016
  root-conditioned lifts. The 49-vertex checks are specified witnesses only,
  not exhaustive enumeration of all seeds or subsets.
- Structural `--tight-frontier`: 4,165 nonempty digraphs, 16,585 prescribed
  vertices, and 1,356 obstructed minimum-set exchanges. It validates the
  identity and exchange obstruction, **not** the unproved tight-frontier claim.
- Weighted default: enumerator cross-check on 4,166 digraphs; all 969 Paley19
  triples, with coverage histogram 57/513/399 at sizes 16/17/18; dominating
  quadruple; all 57 complete pairs; universal-sink and exact rational mixed
  rooted certificates. The small reciprocal-selector successes are not
  positive universal evidence.
- Reciprocal default: normalized Paley67 histogram
  60/300/596/726/306/86/6 for one through seven common predecessors;
  strong connectivity, orientation, all possible independent-set forms,
  199 complete pairs, exceptional triangle coverage, and marginal 100/199.

Reproduce by extracting each named script from its exact commit with
`git show <commit>:research/small-quasi-kernel/<script>`, then invoking
`python3 <extracted-script>`; add `--tight-frontier` for the second structural
mode. Assertions must remain enabled. No sampled-search flags are needed.

## Acceptance boundary

The reductions and counterexamples to proposed stronger mechanisms pass this
bounded independent review. Tight frontier, unrestricted weighted
half-coverage, universal mixed rooted reciprocity, and the full SQK conclusion
are **not proved**. There is no resulting full Lean theorem. Further work must
discharge a genuine missing universal obligation rather than reuse finite
screens, an LP formulation, or the cited conditional transfer as its proof.

## Bounded follow-up: equality padding and sparse spanning witnesses

Reviewed 30 November 2026. **Support-only acceptance; SQK remains unproved.**
The structural source is commit `40a57db7e17f0235abf75cd80479c7086e572538`
on `hoplite/delphoi-f17c066a`, specifically `TIGHT-EQUALITY.md` and
`tight_equality_probe.py`, with its imported `induction_probe.py` at that
same revision. Root instructions are unchanged and no nested instructions
apply. This follow-up does not reopen the Lean audit.

### Equality padding and unequal tournament bundles

The padding lemma is exact provided the attachment vertex belongs to a
minimum quasi-kernel. That selected set still covers all new sinks, while
restriction of any extended quasi-kernel to the old graph is complete.
Removing the attachment vertex from the selected set and adding the sinks
produces the stated independent-set witness, not necessarily a quasi-kernel.

For a hypothetical counterexample with order $`n`$ and minimum $`g>n/2`$,
minimum sizes add over the two anticomplete copies. Attaching
$`t=4g-2n\ge2`$ sinks at a selected vertex yields order $`4g`$, minimum
$`2g`$, and independence number at least $`2g-1+t>2g`$. Thus the universal
tight-equality implication would imply full SQK, by contraposition.
Doubling ensures strictness even for an original deficit of one. The argument
allows disconnected graphs and does not establish a strongly connected
version. Neither a converse nor an actual counterexample is supplied.

For a regular tournament of order $`2r+1`$ with $`r\ge1`$, every vertex is
a king. Every extended quasi-kernel selects exactly one core vertex and must
select all leaves at its core in-neighbors; selecting exactly these suffices.
Each leaf weight contributes to precisely $`r`$ of the $`2r+1`$ root costs.
The resulting average gives the exact stated lower bound on slack,
$`2r-1+W/(2r+1)>0`$, also when all weights vanish. Unequal multiplicities
cannot give equality in this family. This is not an argument for arbitrary
cores or a proof of the universal equality implication.

The exact certificate was extracted from the named revision, together with
its import, and run with assertions enabled under Python 3.12.3. It exited
zero: **57 padding graph certificates, 240 hypothetical integer cases, and
96 regular-tournament bundle certificates**. The arithmetic cases assert no
realizing graphs. Historical searches mentioned in the note were not rerun
or used to justify either universal deduction.

### Parent-supplied spanning-repair argument

This portion reviews the explicit construction and sparse-witness lemma
supplied in the coordinator's follow-up brief, not an unavailable committed
version of `SPANNING-REPAIR.md` or its script. Its acceptance requires the
parameter range **integer $`m\ge1`$**. This condition was sent to the parent:
at $`m=0`$, the claim that the original minimum is two would be false.

The vertices are $`a,b,c,x_i,y_i`$ with arcs $`b\to c,c\to b,b\to a`$,
$`a\to x_i,x_i\to y_i`$ for $`1\le i\le m`$. Each vertex has indegree
one. The independent set $`\{a,c\}`$ reaches all vertices within two arcs.
A quasi-kernel must select $`b`$ or $`c`$, since no outside vertex can reach
that digon. Neither singleton reaches any $`y_i`$ within two arcs, proving
minimum two when $`m\ge1`$.

After adding $`c\to a`$, selecting either digon vertex excludes $`a`$ by
independence. Reaching each $`y_i`$ then requires selecting $`x_i`$ or
$`y_i`$: neither selected digon vertex can reach it within two steps, and
there are no other incoming routes. These disjoint requirements force at
least $`m+1`$ vertices. The independent set consisting of $`b`$ and every
$`x_i`$ attains that bound. The order is $`2m+3`$, so this is not an SQK
counterexample; it refutes size-preserving repair after adding an arc.

The sparse-witness lemma is valid for a source-free digraph and an already
complete quasi-kernel $`Q`$. Independence makes $`Q`$ disjoint from its open
out-neighborhood. For each vertex there, retain one incoming arc from $`Q`$;
for each vertex outside the closed neighborhood, retain the final arc of a
two-step witness from $`Q`$. Its intermediate vertex is in the open
out-neighborhood and already has its retained first arc. For each member of
$`Q`$, retain any incoming arc, available by source-freeness. These disjoint
classes prescribe exactly one incoming arc per vertex. Deleting all other
arcs preserves independence and the chosen two-step witnesses. The empty
graph satisfies the statement vacuously. This constructs a sparse subgraph
from a **known** quasi-kernel; it does not preserve a quasi-kernel in the
reverse direction when omitted arcs are restored.

## Mixed-rooted follow-up: exact dual and bridge certificates

Reviewed 30 November 2026 at weighted commit
`5cedc6d1afa956fe7e98380ffb1438e745b5f7a6` on
`hoplite/syrakousai-570686e5`: `MIXED-ROOTED.md`,
`mixed_rooted_probe.py`, and the imported `weighted_probe.py` at that revision.
**Accepted as support only; no universal mixed-rooted theorem or SQK proof.**
The root instructions are unchanged. No mathematical defect was found.

The separation sign is correct. Separate the compact convex achievable
pair-sum image from the closed orthant above the all-one vector. A finite
lower support value on that orthant requires nonnegative coefficients, and
strict separation gives maximum achievable weighted sum less than the sum
of pair weights. Maximization separates by root into the stated root maxima.
Conversely, feasible root measures satisfy every nonnegative weighted sum.
Finite rational data and the strict gap permit a rational witness and then
integer scaling; the normalized gap LP has the stated signs.

The exact simplex checker starts from feasible nonnegative slack variables,
uses rational pivots and Bland's rule, and verifies matching primal/dual
objectives and inequalities. The normalization-row dual multiplier equals
the objective, so is zero at a zero optimum. The negative root-variable
columns then bound each root's constraint-multiplier mass by one; the pair
columns give pair coverage at least one. Adding missing mass to any available
rooted coverage mask preserves these inequalities. The implementation checks
nonnegativity, normalization, root support and every pair directly. Discarding
coverage-dominated masks is safe because replacement enlarges coverage and
preserves root membership. The masks come from complete quasi-kernels, not
arbitrary independent sets. Thus these rational certificates are not merely
floating-point feasibility reports.

The primary PDF of [Ai–Liu–Peng, EJC 32(2), P2.53](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p53/pdf/)
was downloaded and text-extracted for the source check. Its Lemma 14 states
that a designated kernel-perfect set is contained in the closed incoming
neighborhood of a global inward quasi-kernel. Apply it to the arc-reversed
graph to obtain the outward statement used here. Every loopless graph on at
most two vertices, including a digon, is kernel-perfect in either convention.
Hence pair co-coverage is available without assuming weighted coverage.
Proposition 6(a) equates the universal large and sharp-large assertions;
Conjecture 3IV has the asserted half coefficient on the selected set. This
is a conditional universal equivalence, not a proof of either conjecture or
of a weighted quadratic bonus.

For pseudoforest pair support, assigning edges injectively to incident
vertices is valid componentwise by the tree/unicyclic constructions. Pair
co-coverage supplies each assigned root's edge contribution, proving the dual
inequality on that support. For a pendant edge of weight $`w`$, the leaf
root maximum equals $`w`$; deleting the edge reduces total edge weight and
that maximum equally, while the other endpoint maximum cannot increase.
The gap therefore cannot decrease. Isolated vertices contribute zero, and
componentwise additivity implies a positive obstruction needs a component
with more than one cycle. This is about the auxiliary pair graph only.

For the abstract four-point family of all two-subsets, each rooted set covers
only one other point. Equal pair weights give root-maxima sum four versus
edge-weight sum six; normalizing the six weights gives gap $`1/3`$.
The note explicitly does **not** realize this family as a digraph. No SQK
counterexample or actual digraph obstruction follows.

For every regular tournament of odd order $`m\ge5`$, the bridge measures
have nonempty supports of independent complete pairs containing their roots.
The king argument is valid for arbitrary regular tournaments, not just Paley
examples. Same-part constraints follow from arcs. At an ordinary tournament
root each triangle vertex is covered with probability at least $`2/3`$;
at root $`a`$, excluding two choices leaves probability at least
$`(m-3)/(2(m-2))\ge1/3`$, including the boundary $`m=5`$.
The other triangle roots give tournament coverage $`(m+1)/(2m)`$.
The two bridge arcs handle the special pairs involving $`a,t,s`$; the
remaining special cross pairs have the stated probabilities one half or one.
This exhausts all pairs. The proof does not require domination number greater
than four; that extra condition belongs only to the deterministic obstruction.

The extracted exact checker exited zero under Python 3.12.3. All **nine**
finite graph LPs returned zero gap and directly checked rational rooted
certificates. The abstract system returned gap **1/3**. The three explicit
Paley bridge checks returned minimum cross sums **16/15, 39/38, 135/134**
for orders 7, 19, 67, respectively, after checking completeness, independence,
strong connectivity and all reciprocal pairs. No random screen or Lean audit
was run. These finite certificates support, but do not substitute for, the
all-parameter proof and leave the general dual inequality unproved.

## Source-matched spanning and two mechanism obstructions

Reviewed 30 November 2026. **All three checkpoints are accepted as support
only; no mathematical defect was found. Full SQK remains unproved.** Exact
source identities, fetched without changing the review branch, are:

- `d2adc46725a3acdf4446e37f94d036ab703d425e`, reachable through
  `hoplite/lamia-s1b4ccca`: `SPANNING-REPAIR.md` and
  `functional_arc_obstruction.py`.
- `7b5d581631699deb63cf52e3ccccc03d9106e86a` on
  `hoplite/laos-611037cb`: `KERNEL-PERFECT-DUAL.md` and
  `dual_support_barrier.py`.
- `7ca4d54ec81b7c5ad99f9391e0a158b415d01852` on
  `hoplite/hyele-elea-e8a86aeb`: `WEIGHTED-EXCHANGE.md`,
  `weighted_exchange_probe.py`, and its imported `exchange_probe.py`.

Paths are relative to the research directory of this review. All three root
instruction files match the earlier reviewed policy, with no nested applicable
instruction files. Only this review is changed; no Lean audit is rerun.

### Spanning source match completed

The committed spanning note matches the previously accepted construction and
sparse-witness proof, and explicitly requires integer $`m\ge1`$. Thus the
earlier source-availability limitation is now discharged. The converse
correctly retains independence in the full graph, rather than inferring it
from the sparse subgraph. The subset enumerator rejects either direction of
an internal arc, includes zero-length reachability, and minimizes over all
subsets; pruning sets at least as large as the best known candidate is safe.
The exact script exited zero for $`m=1,2,3,4,5`$, returning original minima
two and extended minima two, three, four, five, six. The first instance has
no strict increase; the unbounded-increase assertion concerns the family as
$`m`$ grows. These graphs satisfy SQK, and the sparse witness does not produce
a small quasi-kernel of the original graph without an independent global
choice. This receipt source-matches the proof, not a new literature audit of
the note's historical remark about two disjoint quasi-kernels.

### Designated kernel-perfect credits are not the actual dual

The Lemma 14 direction conversion matches the primary source checked in the
mixed-rooted review. Here KP explicitly means outward kernel-perfect; no
reversal invariance of kernel-perfectness in general is assumed. The
avoidance clause uses the paper's distance-one open neighborhood, excluding
the designated set itself. The implication from designated coverage to
actual rooted coverage proves only $`K_v\le M_v`$.

A tournament is outward KP exactly when it is transitive: a directed triangle
has no outward kernel, nontransitive tournaments contain such a triangle,
and each nonempty transitive induced tournament has a dominating source.
Every Paley7 out-neighborhood is a triangle, precluding a transitive four-set;
the displayed transitive triple and translations establish the rooted maximum
three. In the lexicographic power, representatives of occupied first-coordinate
classes induce the projected tournament, so a transitive set occupies at most
three classes; induction bounds each fiber. The product of the base triple
attains $`3^k`$, and coordinate translations place it through every root.
Regularity supplies kings and closed coverage $`(7^k+1)/2`$.

Consequently unit pair weights give exactly $`K_v=3^k-1`$ but
$`M_v=(7^k-1)/2`$. The designated-to-required ratio tends to zero while the
actual dual is tight. Summing expected credits gives the same capacity bound
for arbitrary root-dependent distributions on designated sets. This refutes
only certificates that count those designated vertices, not use of extra
output coverage, the avoidance property, deterministic reciprocity, or mixed
reciprocity. These actual digraphs even have singleton quasi-kernels.

The extracted checker exited zero: all 128 base subsets were tested by
outward-kernel perfection and independently by acyclicity; every rooted
maximum was two for designated credit and three for actual credit. Higher
power ratios two-thirds, one-third, and 26/171 are explicitly formula
calculations, not enumerations or evidence replacing the inductive proof.

### Residual stationarity is weaker than global maximization

The residual replacement is independent because no selected vertex points
into the residual, and all reverse conflicts are deleted. Every old selected
vertex stays one-step covered; its old out-neighbors remain two-step covered.
The residual is covered internally. This proves completeness without a
source-free assumption, including the empty case. The exact neighborhood
set differences therefore give the stated weighted gain minus loss, with
loss confined to the old covered-but-unselected boundary.

In the cyclic-tournament attachment, all complete quasi-kernels are
singletons and all residual quasi-kernels at the trap are tournament
singletons. The initial closed coverage has weight $`2r+3`$ of total
$`6r+5`$; each residual replacement gains $`2r+2`$ and loses $`2r+3`$.
All such moves strictly decrease coverage by one, while the boundary choice
$`\{b\}`$ covers all positive weight. Thus the trap is not a global
maximizer, nor a weighted-coverage or SQK counterexample. No sequence of
nondecreasing moves in the stated restricted family can leave it.

Combining residual stationarity with a residual coverage fraction
$`\theta`$ gives exactly
$`c\ge(\theta W+w(Q))/(1+\theta)`$. In particular the conditional half
premise yields a one-third bound, not one half. The residual tournaments have
an unconditional half-covering distribution, and the trapped fractions
approach one third, so this is a genuine obstruction to any larger universal
constant from those assumptions alone. It leaves boundary-crossing or other
global exchanges open; it says nothing against the desired bound for true
global maximizers.

The extracted exact checker exited zero for $`r=1,2,3,4`$, with trapped
fractions 5/11, 7/17, 9/23, 11/29 and respectively 7, 11, 15, 19 checked
lift identities. It enumerates every original and residual complete set in
these fixtures, cross-checks set-based reachability, verifies rational residual
marginals and the empty residual case. These finite checks supplement the
all-parameter argument; they neither assume nor establish universal W.
