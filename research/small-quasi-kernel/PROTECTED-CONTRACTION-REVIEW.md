# Independent review: protected contraction

Reviewed 30 November 2026. **Accepted as support only; no defect found in the
final source. Full SQK and weighted sharp half-coverage remain unproved.**

## Exact source

The final note `PROTECTED-CONTRACTION.md` was fetched and read at
`a533b5cfcc48c950a7a6e97535308cf2250699d5` on
`hoplite/delphoi-f17c066a`. Its SHA-256 is
`b29dcd81c2729b76c95dc3046f837b83f98653d35e1b822e89dc2417c0250dd7`.
The root instructions match this review branch. This review changes only this
file; it is a written mathematical audit, not a Lean verification or screen.

## Protection, lifting, and the surplus

The protection hypothesis concerns outside arcs into the chosen local
quasi-kernel, not all arcs into the contracted set. With the contracted vertex
selected, a selected outside vertex hitting the local selection would either
point to the contracted vertex or be pointed to by it, contradicting quotient
independence. Arcs in the other direction are excluded directly by the outgoing
quotient definition. Local independence then proves independence of the lift.
When the contracted vertex is unselected, outside arcs are unchanged and
independence needs no additional hypothesis.

All paths of length at most two were checked. Paths avoiding the contracted
vertex lift unchanged. Paths starting there use a local selected witness for
the first outgoing arc. A path through it internally uses such an outgoing
witness and the predecessor's adjacency to every member of the contracted
set. If it is unselected and is the endpoint, the final incoming edge similarly
reaches every original member. If it is selected, local completeness covers
the inside targets. Thus only incoming edges actually retained in the quotient
need uniformity. Independence and completeness do not use score bounds.

Outside selected membership and one-step coverage agree exactly in both graphs.
When the contracted vertex is selected, protection excludes outside selected
arcs into the local selection, but does not exclude partial coverage of other
inside vertices. Its extra contribution is precisely the weight of the outside
selection's inside out-neighbors not already locally closed-covered. When the
contracted vertex is unselected, an outside selected predecessor covers the
entire contracted set; if there is no such predecessor, any partial original
inside coverage is additional weight. These are exactly the three surplus
cases displayed in the note. Nonnegative weights make their contributions
nonnegative. The older incoming-uniform identity without surplus must not be
asserted here.

The resulting inequality requires local sharp coverage for its half-total
consequence; ordinary closed coverage does not suffice. A nonempty contracted
set forces a nonempty complete local selection even at zero weight. No division
by weight occurs. Digons, zero weights, and singleton sets obey the same cases;
a singleton contraction does not decrease order. Empty and whole-graph choices
are correctly excluded from a useful reduction.

## Examples and quantitative application

The final four-vertex fixture was checked directly against every listed arc.
Its quotient is exactly the directed triangle c to x to y to c, not a digon:
x's partial incoming adjacency does not create an arc to c. Singleton x is
complete in that quotient and after lifting. With weight one at a only, the
local sharp score is one half, quotient score zero, and lifted score one.
This genuinely demonstrates nonuniform incoming adjacency and positive surplus;
the quotient choice is explicitly not claimed to satisfy its sharp bound.

During precommit discussion this reviewer proposed an incorrect three-vertex
version: it mistakenly retained a partial incoming edge at c and consequently
claimed completeness of a quotient singleton that was not complete. The author
caught the error; the reviewer retracted it. The accepted final four-vertex
fixture fixes that issue and was independently rechecked. The lifting proof
and surplus calculation did not depend on the rejected fixture.

For a reciprocal cut, any outside vertex hitting a local kernel is hit back
by the same kernel vertex, so protection follows without incoming uniformity.
An outward kernel covers its entire induced set. Its local sharp score is
therefore total local weight minus half its selected weight, giving exactly
half the omitted local weight as nonnegative correction. This validates the
quantitative inequality for every complete quotient selection. In a symmetric
induced graph, maximal independence supplies such an outward kernel: every
omitted vertex has a neighbor in the independent set, and reciprocity gives
the required outgoing direction. The separate digon example indeed has a
reciprocal cut with nonuniform adjacency. Arbitrary outside arcs do not affect
this argument.

The application does not assume the local sharp conjecture, but still requires
a sharp quotient for its global sharp conclusion. Minimum-order counterexample
exclusion legitimately obtains that quotient from minimality over all smaller
weighted digraphs, not only strongly connected ones. The note does not assert
universal availability of a protected sharp pair or of a reciprocal kernel
block. It does not assert that the quotient stays strongly connected.

## Verdict

The exact final source proves a conditional lift with correct nonnegative
surplus and a valid reciprocal-boundary kernel-block application. It extends
the accepted incoming-uniform reduction without proving its remaining
availability or global sharp-coverage obligation. No novelty, full-conjecture,
or formal-verification conclusion is warranted by this checkpoint.
