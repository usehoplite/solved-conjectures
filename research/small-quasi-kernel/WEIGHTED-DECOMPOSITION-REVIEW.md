# Independent review: weighted sharp decomposition

Reviewed 30 November 2026. **Accepted as support only after the correction
recorded below. The prime strongly connected sharp lemma and full SQK remain
unproved.**

## Exact source and correction

The accepted source is `WEIGHTED-DECOMPOSITION.md` at commit
`dc7a00975c828dbbbcfb566241457d91fd1b6c0a`, on
`hoplite/delphoi-f17c066a`. Its SHA-256 is
`2f7732658c7035bd739618618cd737b6eb8d53aae4470fd25e2891889342b767`.
The entire initial note at `40b7cf8ec7db4619e929094e65e7971d95f0e4a9`
was independently read, and the exact corrective diff was checked after
fetching the final ref. Root instructions match the review branch; there
are no applicable nested instructions.

The initial note incorrectly said that the module-contraction quotient need
not be an induced subgraph. Choosing one representative of the module realizes
that quotient as an induced subgraph up to isomorphism. The actual issue is
its weight: the representative receives the total module weight, not generally
its original weight. This was reported to the author and coordinator, and
the accepted revision explicitly makes this distinction. It is a corrected
expository error, not a failure of the minimal-counterexample argument.

## Definitions, source-SCC induction, and score accounting

The note explicitly treats finite loopless digraphs with digons, arbitrary
nonnegative real weights, zero-weight vertices, and the empty graph. Its open
neighborhood excludes the selected set. For an independent set this agrees
with the arc-endpoint neighborhood, since there are no internal arcs. The
sharp score is open covered weight plus half selected weight. Partitioning
vertices into selected, open-covered, and uncovered proves the stated
sharp-score equivalence with open weight at least uncovered weight.

For a source SCC S and a local complete quasi-kernel, remove S and the outside
vertices A reached directly from that quasi-kernel. No arc from outside enters
S, and no arc from the selected part of S enters the remaining region R.
The local selections in S and R therefore unite independently. They reach S
and R internally within two steps and A directly, establishing completeness
separately from the inequalities. A contains no selected vertex, so its full
weight contributes to either score; disjoint local regions preserve their
ordinary or sharp contributions. Extra coverage is nonnegative. The bound
one half of the weight of S, plus all the weight of A, plus one half of the
weight of R is at least half the total.

The induction hypothesis correctly covers every strongly connected induced
subgraph with restricted weights. The residual induced graph may split an
original SCC; assumptions about only the original SCCs would not suffice.
The empty residual and singleton source component cause no exception. The
ordinary SCC argument is acknowledged to the parallel lane, not presented as
a newly discovered standalone theorem.

## Substitution and prime strongly connected reduction

Fibers are explicitly nonempty, even at weight zero. Independence of the
quotient selection excludes inter-fiber arcs between selected fibers, and
local independence excludes their internal arcs. Every selected local
quasi-kernel is nonempty because it must reach its nonempty fiber. A quotient
path of length one lifts directly; one of length two lifts through any vertex
of the nonempty intermediate fiber. Selected fibers are reached internally.
This proves completeness of the union, including digon cases allowed by the
quotient's independent selection.

Selected fibers receive exactly their local sharp contributions, adjacent
out-neighbor fibers receive full weight, and other fibers receive no one-step
coverage. This proves the displayed equality, not merely a lower bound.
Local sharp bounds replace each selected fiber's contribution by at least
half its weight; the sharp quotient bound finishes the argument. An ordinary
local or quotient bound does not justify this sharp calculation.

A smallest-order sharp counterexample exists if any finite weighted
counterexample exists; zero and one vertices satisfy the target. Source-SCC
induction forces it to be strongly connected. For a nontrivial proper module,
both its fiber and the quotient are smaller. The module need not be strongly
connected, but minimality is over all smaller weighted digraphs. Projecting
original directed paths, deleting consecutive contracted labels and then
cycles, proves quotient strong connectivity. Uniform adjacency realizes the
original graph as the substitution. Minimality applies with aggregated
quotient weight and original local weights, so substitution rules out the
module. Thus the universal sharp target reduces to prime strongly connected
instances, not to an already established theorem on that class.

## Triangle iteration, replication, and source attribution

The primary Ai–Liu–Peng 2025 EJC P2.53 PDF, DOI 10.37236/13653, was independently
consulted for Proposition 6(a), its definitions, and proof on pages 7–8.
The source proves the universal unweighted Large-to-Sharp direction via
triangle substitution; reversing arcs converts its inward convention to the
outward one. The note correctly distinguishes its explicit weighted extension
from a verbatim statement of the source proposition.

For the weighted extension each triangle vertex has one third of its original
vertex's weight. A complete independent selection chooses at most one vertex
per triangle. Its projection is independent and complete, by projecting
paths and removing repeated fiber labels; selected original vertices already
have length-zero coverage. A selected triangle contributes exactly one third
of its weight to the selected part and one third to the open part. No other
selected fiber points into it. Out-neighbor fibers contribute all their weight.
Thus a universal coefficient b gives coefficient (b+1)/3, with the total
weight unchanged. Iterating from b=1 converges downward to one half. On each
fixed finite weighted graph, a complete quasi-kernel recurring infinitely
often supplies the limiting sharp inequality. Zero weights, including zero
total weight, introduce no division or empty-fiber problem.

For independent replication, saturating a selected fiber preserves independence
and completeness. An added twin cannot already be an open neighbor of the
selected set: its adjacency to other fibers equals that of a selected twin,
and its own fiber is independent. Hence saturation cannot reduce either score.
After saturation, projection has exactly the weighted score for positive
integer multiplicities. Scaling and positive-rational approximation, followed
by finite-family subsequence extraction, cover nonnegative real weights
without ever deleting zero-weight vertices as empty fibers.

These arguments require their hypotheses on the substituted graphs. The
triangle step must remain available at every iteration, and replication
requires independent-blowup closure for a class-restricted application. Prime
graphs do not have these closures in general. Consequently ordinary or
unweighted hypotheses only on prime strongly connected graphs cannot be
silently substituted for the sharp weighted hypothesis of the reduction.

## Verification and verdict

This is an independent written mathematical audit of the exact final source,
not a computational proof or a novelty audit. The source-matched corrective
diff resolves the sole identified factual wording defect. No other defect was
found in the definitions, completeness arguments, score coefficients, limits,
or quantified implications. Only this review file is added; no Lean gates,
generic screens, proof edits, indexes, dependencies, or PRs are involved.

**Accepted: decomposition and universal-equivalence support only.** The
unproved prime strongly connected sharp case remains an essential hypothesis;
none of these reductions establishes weighted half-coverage or full SQK.
