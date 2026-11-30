# Independent review: incoming-uniform contraction

Reviewed 30 November 2026. **Accepted as source-matched support only; no
mathematical defect found. Full SQK and weighted sharp half-coverage remain
unproved.**

## Exact source and scope

The reviewed note is `IN-UNIFORM-CONTRACTION.md` at
`c75344cd85dc57f34fe34f65f88747d3399cd207`, fetched from
`hoplite/delphoi-f17c066a`. Its SHA-256 is
`c41d0045c0023df29924f903bbace551f98d484a4bade46474615af218135eac`.
The full committed note was independently read after auditing the proposed
mathematics. Root instructions match the review branch, with no nested
instruction files. This review adds only this file; no proof, dependency,
index, Lean, or PR changes are made.

The accepted statement is for finite loopless digraphs with digons and
nonnegative real vertex weights. The set M is nonempty and proper. Every
outside vertex points to all of M or none; outgoing adjacency from M need
not be uniform. The chosen local quasi-kernel is complete and independent
in the induced graph on M. The lift theorem and exact score identity do not
require it to meet a sharp bound; that bound is needed only for the subsequent
half-coverage consequence.

## Lift and exact score: independent case check

If the contracted vertex c is not selected, the selected vertices remain
outside M, with unchanged arcs, so independence is immediate. If c is
selected, quotient independence prohibits selected outside vertices from
pointing into M: any such arc would, by incoming uniformity, produce an arc
to c. It also prohibits arcs from the local selection to selected outside
vertices, by the definition of outgoing arcs of c. Local independence
therefore completes the proof.

For an outside target, a quotient path avoiding c lifts unchanged. A path
starting at selected c lifts by choosing a local selected vertex witnessing
the first outgoing arc of c; the optional second arc is unchanged. If c is
internal to a two-step path, choose the local selected vertex witnessing its
outgoing arc to the target. The preceding outside vertex reaches that witness
because its incoming arc to c means it reaches every member of M. For a target
inside M, selected c permits the local two-step completeness argument.
Unselected c is reached in one or two steps from an outside selected vertex;
its final incoming arc lifts to every desired member of M. These cases exhaust
the paths of length at most two, including zero-length paths at selected
outside targets. Completeness is proved separately from independence.

Outside selected status and outside one-step coverage are identical before
and after lifting, hence so are all outside sharp-score contributions. With
selected c, no selected outside vertex reaches into M. M contributes exactly
the local sharp score in place of c's half-weight contribution. With unselected
c, M has no selected vertices; either every member is reached directly from
the outside selection or none is, exactly matching c's open-covered status.
Thus the note's displayed identity is exact, not just an inequality. Local
sharp half-coverage makes its correction term nonnegative; ordinary closed
half-coverage alone would not do so.

The local selection is nonempty because M is nonempty and the selection must
be complete, regardless of zero weights. No normalization or division by total
weight occurs, so zero-weight M and even zero total weight cause no exception.
The argument permits digons throughout. For singleton M the lift remains
valid but the quotient has the original order. Empty M is excluded, while
M equal to the whole graph would already require the desired local solution.
The stated strict size range is therefore necessary for the order reduction.

## Minimality and comparison with full-module decomposition

The earlier source-matched decomposition at
`dc7a00975c828dbbbcfb566241457d91fd1b6c0a` contracts full modules using uniform
adjacency in both directions. Here outgoing quotient arcs depend on the chosen
local quasi-kernel and can omit arcs leaving other members of M. Neither strong
connectivity nor realization as an induced subgraph is required or asserted.

The minimum-order counterexample argument correctly ranges over all weighted
digraphs. Source-SCC gluing first makes such a counterexample strongly
connected. A nontrivial proper incoming-uniform set then gives a smaller local
graph with a sharp solution; after that choice, its smaller weighted quotient
also has a sharp solution by the same minimality assumption. The exact lift
contradicts failure. This does not assume a theorem only about smaller strong
graphs or induced subgraphs with restricted original weights.

The extension beyond modules and the loss of quotient connectivity can be
seen without a screen. Take vertices a, b, x with precisely the arcs b to a,
a to x, x to a, and x to b. M consisting of a and b is incoming-uniform but
not a full module. The graph is strongly connected. Its local singleton b is
a kernel; with weight one at a and zero elsewhere it is sharp. Its contraction
has only the arc x to c and is not strongly connected. This example confirms
why an assumed strongly connected quotient would be an invalid shortcut.

Consequently a least-order sharp counterexample has no nontrivial proper
incoming-uniform set, a stronger restriction than full-module primeness.
The note does not assert that every strong digraph has such a set. Empty and
singleton graphs satisfy the sharp target, and small orders are not silently
excluded from the residual universal obligation.

## Remaining gap and verdict

The final section's deficit formula follows directly by partitioning vertices
into selected, open-covered, and uncovered sets. The splitter condition is the
logical negation of incoming uniformity for each candidate set in the stated
size range. Neither observation supplies a weight-charging inequality. The
note appropriately records that the attempted link was not established;
this is not a proved impossibility result for every possible splitter-based
argument.

**Accepted: the lift, exact score identity, and conditional order reduction.**
The unresolved obligation is sharp weighted half-coverage on strongly connected
graphs without a nontrivial proper incoming-uniform set. No generic screen,
new Lean verification, novelty claim, or full-conjecture proof is supplied by
this review. The contraction and its limitation are justified by the explicit
case arguments, not finite enumeration.
