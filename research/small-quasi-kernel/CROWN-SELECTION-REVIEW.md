# Independent review: crown selection Lean support

Reviewed 30 November 2026. This is an independent source and bounded Lean
review of supporting Lemma 2.1, not a new discovery or a proof of full SQK.

## Exact source and statement

The implementation is `afc48ea0bddd9b3aa1c48fb9f7c616489a8fe81f`, adding only
`CrownSelection.lean` and `CROWN-SELECTION-LEAN.md`. The primary source is
Jiangdong Ai, Gregory Gutin, Xiangzhou Liu, and Xianhao Meng,
*Small and large quasi-kernels: a weighted transfer theorem*,
[arXiv:2610.23487v1, Lemma 2.1](https://arxiv.org/html/2610.23487v1).
The exact primary statement and proof were read, together with Lemma 3.1
for the surrounding application. The implementation and receipt were read
at the exact commit in a detached checkout. Root instructions agree with the
review branch; no nested instructions were found. This review changes only
this note, not proofs, dependencies, root imports, or indexes.

`Partition` encodes covering and pairwise disjointness of the three parts,
independence of the last part, and anticompleteness to the first part in both
directions. The main theorem assumes a complete outward quasi-kernel and a
subset of its last-part intersection with an injective outgoing matching
into the middle part. It does not assume private witnesses or any weighted
coverage assertion. The final output retains the required vertices, preserves
the exact open neighborhood and the middle-part closed neighborhood, bounds
the retained set, and completes it by adding exactly the missed vertices.
The cardinal bound is on the retained set, not the completed quasi-kernel.

The base module's raw arc-endpoint neighborhood agrees with the source's
external neighborhood here: independence of the old selection excludes arcs
from any of its vertices to any other, and the retained set is a subset of
that selection. Closed coverage still includes selected vertices at distance
zero. No open/closed substitution is made.

## Proof audit

The finite minimal-element argument searches among all subsets between the
forced set and the old selection preserving the open neighborhood. The family
is nonempty because it contains the old selection. Removing a retained vertex
outside the forced set would remain admissible if it had no private outgoing
witness. Minimality excludes this, deriving precisely the witness needed by
the subsequent matching construction.

Every outgoing neighbor of a vertex in the last part lies in the middle part:
independence excludes its own part and anticompleteness excludes the first.
Retained last-part vertices in the prescribed matching domain use the given
matching. The others use their private witnesses. Two prescribed images cannot
collide by injectivity. Whenever either vertex uses a private witness, a
collision would make that witness reachable from another retained vertex,
contradicting its privacy. This proves a genuine injection, not merely a
choice of possibly repeated witnesses.

For the cardinal bound, last-part retained vertices are charged to these
middle-part outgoing neighbors; other retained vertices are charged to
themselves. Their images belong to the union of the old first-part selection
and the middle-part closed neighborhood. Mixed collisions would give an arc
between old selected vertices, contradicting independence. The resulting
injection and the union cardinal inequality give the source's bound.

Equal open neighborhoods preserve every old path of length one or two to a
vertex outside the old selection. In a two-step path, its intermediate vertex
is still an out-neighbor of a retained vertex. Thus any missed vertex belongs
to the old selection; retention of all vertices outside the last part confines
it further to that part. Adding the missed set maintains independence as a
subset of the old selection. Every previously reached vertex remains reached,
and each added vertex reaches itself at distance zero. The final theorem also
proves exact middle-part closed-neighborhood equality using retention of the
old middle-part selection and equality of open neighborhoods.

## Quantifiers and limits

The finite vertex type is arbitrary and universe-polymorphic. Empty vertex
types, empty partition parts, an empty matching domain, and digons are all
allowed. There is no source-free or nonempty-type assumption. Although the
primary source assumes looplessness, the formal argument does not need it
outside the already independent sets. This is a valid explicitly documented
extension, not a missing hypothesis affecting the source specialization.

The separate crown compression calculation and private-sink calibration are
not proved by this module. In particular, neither adaptive-parent coverage,
weighted closed half-coverage, weighted sharp half-coverage, nor a half-size
bound for the completed selection follows from this endpoint alone. The full
SQK proposition in the unchanged base module remains unproved.

## Independent executable verification

The independent gate passed at `2026-11-30T05:48:05.449011+00:00`.
Both project modules, `Basic` and `CrownSelection`, were rebuilt with warnings
as errors. The all-owned audit checked 43 declarations, including 24 theorems,
and all eight required endpoints. Each required endpoint was independently
confirmed to have theorem kind in the audit records. Only `propext`,
`Classical.choice`, and `Quot.sound` occur as transitive axioms. The stock
kernel replay passed for both modules with unrelated project objects excluded.
All compile, audit, and replay commands exited zero.

Reproduction from the exact implementation checkout:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.CrownSelection \
  --require SmallQuasiKernel.CrownSelection.exists_thinning \
  --require SmallQuasiKernel.CrownSelection.neighbor_in_C \
  --require SmallQuasiKernel.CrownSelection.exists_retained_matching \
  --require SmallQuasiKernel.CrownSelection.matching_card_bound \
  --require SmallQuasiKernel.CrownSelection.reaches_outside \
  --require SmallQuasiKernel.CrownSelection.missed_subset \
  --require SmallQuasiKernel.CrownSelection.completion \
  --require SmallQuasiKernel.CrownSelection.exists_selection \
  --out /tmp/sqk-crown-independent
```

The independently generated `receipt.json` confirms unchanged inputs during
verification and the following source hashes, matching the author's receipt:

- `CrownSelection.lean`:
  `86a5a17b861346451332d4ca60f2d1bcfb81e03a5ad8518cab914b3b9e3e1b8e`.
- `Basic.lean`:
  `4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2`.

The base module and dependency pins are unchanged from the implementation's
parent. The toolchain is `leanprover/lean4:v4.35.0`; the Mathlib manifest hash
is `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.
This was an exact two-module closure verification, not a full-repository build
or hosted CI result.

## Verdict

**Accepted as faithful, independently kernel-replayed support only.** No
mathematical or formal statement defect was found. The private-witness premise
is discharged internally; the open-neighborhood convention and the distinction
between the retained-set bound and the completed selection are correct.
The remaining global coverage and half-size obligations are not discharged.
**Full SQK remains unproved.**
