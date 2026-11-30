# Independent review: incoming-uniform contraction Lean support

Reviewed 30 November 2026. This is a bounded support audit, not a proof of
full SQK or universal weighted sharp half-coverage.

## Exact sources and scope

The implementation is commit `fd48a7509b09e2f4a47cac1cabed30b7117b1f36`,
which adds only `Contraction.lean` and `CONTRACTION-LEAN.md`. The mathematical
source independently reread for this audit is `IN-UNIFORM-CONTRACTION.md`
at `c75344cd85dc57f34fe34f65f88747d3399cd207`, previously reviewed at
`45b3f615d93f81a2ee31e2337d65813e3fd25f62`. This is the incoming-uniform
construction, not the later protected-local construction with surplus.

The exact implementation was read and verified in a detached checkout.
Root instructions agree with this review branch; no nested instructions were
found. The review branch and all proof sources, dependencies, root imports,
and indexes are preserved. Only this review note is changed.

## Statement fidelity and proof audit

The quotient type is an option of the outside subtype. The absent option is
the contracted vertex; present options retain all outside vertices and arcs.
Incoming contracted adjacency means adjacency to every local vertex. Outgoing
contracted adjacency means adjacency from some chosen local vertex. The
contracted vertex has no loop. Its weight is the weight of the entire local
set, not just the local selection. The looplessness theorem correctly obtains
quotient looplessness from ambient looplessness.

Incoming uniformity says an outside arc to any local vertex forces arcs to
every local vertex. For a nonempty local set this is exactly all-or-none
incoming adjacency. No outgoing uniformity, source-freeness, strong
connectivity, or induced-quotient condition is imposed.

Independence is checked separately for the four combinations of inside and
outside selected vertices. The outside-to-inside case uses incoming
uniformity to contradict quotient independence. The reverse case uses the
chosen local vertex itself as the outgoing quotient witness. Internal pairs
use local independence, and external pairs use unchanged arcs.

Both explicit reachability endpoints retain the zero/one/two outward-arc
meaning from the unchanged base module. For outside targets, a path starting
at the contracted vertex takes a selected local witness for its first arc.
A path through that vertex internally uses its outgoing witness and the
preceding universal incoming arc. All other paths retain their vertices.
For inside targets, selected contraction invokes local completeness; otherwise
the last incoming quotient arc reaches the requested local vertex. These
reachability arguments need no incoming-uniformity hypothesis beyond the
universal incoming arcs already present in the quotient. Combining them with
independence proves complete quasi-kernel lifting.

The pointwise score counts half of a selected vertex's weight, otherwise its
full weight if reached in one step, and zero otherwise. `score_eq_external`
proves this is precisely external out-neighbor weight plus half selected
weight, even for selections that are not independent. Thus the score is not
ordinary closed coverage and does not double-count selected vertices.

Outside membership and one-step coverage agree exactly with the quotient.
With the contracted vertex selected, quotient independence and incoming
uniformity exclude every outside selected arc into the local set, leaving
exactly the local score there. With it unselected, incoming uniformity makes
inside coverage all or none. Partitioning the finite sum gives the stated
identity: quotient score plus local score minus half local total weight when
the contracted vertex is selected, and no correction otherwise. There is no
protected-case surplus hidden or discarded in this theorem.

Total weight preservation and nonnegativity of aggregated weights are proved
separately. `sharp_lift` assumes both complete selections and both sharp half
bounds, then uses the identity and total-weight equality. It does not assume
the desired ambient conclusion or supply either sharp selection universally.

## Quantifiers and boundary cases

The combinatorial statements are universe-polymorphic and do not need finite
vertex types. Weighted statements use arbitrary finite vertex types and real
weights. The identity and conditional sharp implication do not need weight
nonnegativity, a valid strengthening explicitly identified in the receipt.
Nonnegative weights, including zero weights and zero total weight, are included;
there is no normalization or division by total weight. Digons are permitted.

The source's nonempty proper condition is not required by these lifting and
accounting statements. Empty local sets have vacuous universal incoming arcs
and no outgoing contracted arcs; the proofs still apply. Whole local sets,
empty outside types, and singleton local sets are likewise allowed. None of
these extensions claims strict order decrease. The minimum-counterexample
reduction and universal existence of a useful local set are not formalized.
The full conjecture remains an unchanged proposition definition in `Basic`.

## Independent executable verification

The independent gate passed at `2026-11-30T04:36:45.516417+00:00`.
The exact local closure is `Basic` and `Contraction`. Both were rebuilt with
warnings as errors. The all-owned audit checked 61 declarations, including
37 theorems and three private declarations. All ten required endpoints were
additionally checked in the audit records to be actual theorems, not merely
existing definitions. Only `propext`, `Classical.choice`, and `Quot.sound`
occur as transitive axioms. Stock `leanchecker -v Conjectures` replay passed
with unrelated project objects excluded. All four gate commands exited zero.

The first attempt stopped because a pinned Mathlib object was absent from the
local cache. Fetching the imported modules with `lake exe cache get` repaired
that cache without changing dependency pins or sources. The complete gate was
then rerun successfully; the failed partial attempt is not counted as proof.

Reproduce from the exact source checkout:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.Contraction \
  --require SmallQuasiKernel.Contraction.graph_loopless \
  --require SmallQuasiKernel.Contraction.lift_independent \
  --require SmallQuasiKernel.Contraction.lift_reaches_outside \
  --require SmallQuasiKernel.Contraction.lift_reaches_inside \
  --require SmallQuasiKernel.Contraction.lift_isQuasiKernel \
  --require SmallQuasiKernel.Contraction.score_eq_external \
  --require SmallQuasiKernel.Contraction.quotientWeight_total \
  --require SmallQuasiKernel.Contraction.quotientWeight_nonnegative \
  --require SmallQuasiKernel.Contraction.score_identity \
  --require SmallQuasiKernel.Contraction.sharp_lift \
  --out /tmp/sqk-contraction-independent
```

The independent `receipt.json` records unchanged verification inputs and the
following source hashes, matching the author's exact committed receipt:

- `Contraction.lean`:
  `123c0f1908daa9824836cd8c37005ad7ea99cdb65524e7afb3a18cacf0128f19`.
- `Basic.lean`:
  `4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2`.

The base module is unchanged from the implementation's parent. The pinned
Lean toolchain is `leanprover/lean4:v4.35.0`; the manifest hash is
`02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.
This is an exact two-module closure verification, not a full-repository build
or a hosted CI result.

## Verdict

**Accepted as source-matched, independently kernel-replayed support only.**
No mathematical or formal statement defect was found. The stronger boundary
cases and arbitrary-real-weight conditional identity are correctly qualified.
The protected-local generalization is not asserted by this Lean milestone.
Universal availability of a reducible set and universal sharp weighted
half-coverage remain missing. **Full SQK remains unproved.**
