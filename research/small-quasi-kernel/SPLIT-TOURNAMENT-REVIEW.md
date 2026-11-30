# Independent review: split-core canonical half budget

Reviewed 30 November 2026. **Accepted as a necessary supporting theorem for
the terminal-P construction, not as full SQK or a standalone novelty claim.**

## Exact candidate and interface

Candidate commit: `f11a48145a02357a0bd11420ab84e4098661475d`.
The exact source and accompanying receipt were read in a clean detached
checkout. The candidate adds only `SplitTournament.lean` and
`SPLIT-TOURNAMENT-LEAN.md`. Root instructions agree with the review branch;
no nested instructions were found. This review changes only this receipt.

The main canonical endpoint assumes a finite nonempty vertex type, a loopless
sourcefree digraph G, a core set M containing the tail of every arc, and
semicompleteness on M. It returns a root r in M which reaches every core
vertex within two steps, with the intermediate vertex explicitly in M.
It also bounds twice one plus the number of unreached satellites by the full
vertex cardinality. The counted subtype is exactly the vertices outside M
not reached by the singleton root under Basic's outward zero/one/two-step
reachability predicate. It is not all satellites and not an open-neighborhood
surrogate.

The separate `hasSmallQuasiKernel` endpoint constructs the root plus exactly
those missed satellites and proves Basic's unchanged half-size predicate.
It includes the empty vertex type. No comparable-rows hypothesis, no-digon
hypothesis, chosen king, budget assumption or external mathematical axiom
appears on either endpoint. The canonical endpoint's nonempty assumption is
necessary for its exposed root; the final existence theorem removes it by
handling the empty case separately.

## Mathematical and statement audit

The earlier accepted analytic dependency used the elementary adaptation of
the reversed Theorem 12 proof in
[arXiv:2207.12157v1](https://arxiv.org/html/2207.12157v1).
This implementation was read independently, including its slight extension
from a tournament core to a semicomplete core. That extension is valid:
none of the averaging, promotion or final independence steps requires
antisymmetry. Digons are allowed, not silently excluded. The source's stronger
numerical estimate is neither claimed nor formalized here.

`semicomplete_average` bounds each vertex count by its outgoing degree plus
incoming degree plus one. Summing and exchanging the two finite sums proves
that some vertex has outgoing degree d with the vertex count at most twice d
plus one. Overlap from digons does not invalidate the local upper bound.
The helper itself even permits loops; the final graph explicitly does not.

`promote` maximizes the cardinality of a closed outgoing neighborhood among
those containing a prescribed closed outgoing neighborhood. The family
contains the prescribed vertex. A target not reached from the maximizer
within two steps must point to every vertex in its closed neighborhood by
semicompleteness. Adding that target strictly enlarges the neighborhood,
contradicting maximality. The argument preserves a closed neighborhood, not
an open row, and proves the required core king property.

For nonempty satellites, sourcefreeness and the tail condition give a core
parent for each satellite. The auxiliary relation joins distinct satellites
when their parents agree or the first parent points to the second. It is
semicomplete, including equal-parent pairs. Promotion of the parent of an
averaging witness reaches that satellite and all its auxiliary outneighbors.
These are d plus one distinct satellites, disjoint from the missed set.
The two integer inequalities bound twice one plus the missed count by the
satellite count plus one. Nonemptiness of the core then yields the full
vertex budget. The explicit subtype equivalence and core/complement
partition justify the cardinal translations without an enumeration premise.

With no satellites, promotion supplies a king and sourcefreeness together
with looplessness supplies two distinct vertices, enough for the singleton
bound. In the final construction, satellites have no outgoing arcs. The root
has no arc to a missed satellite, and looplessness excludes its self-loop.
Thus the selection is independent. Kinghood covers all core vertices; every
satellite is either already reached or selected itself. The root is outside
the missed set, so the selection has exactly one plus its cardinality.

Empty cores on nonempty sourcefree graphs are excluded internally by the
tail condition; empty total graphs are handled explicitly. Empty satellite
sets, equal parents and core digons are all covered. No statement defect or
missing hypothesis was found.

## Independent executable verification

The fresh exact-closure gate passed at `2026-11-30T18:40:14.427124+00:00`.
Basic and SplitTournament were both rebuilt with warnings as errors. The
all-owned audit checked 33 declarations, including 21 theorems, with only
`propext`, `Classical.choice` and `Quot.sound` allowed transitively. All four
required endpoints were separately confirmed to have theorem kind in the
emitted audit records. Stock-kernel replay passed in separate processes for
both project modules, with unrelated project objects excluded. Every command
exited zero and all recorded proof and verifier inputs remained unchanged.

Reproduce from the exact candidate checkout:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.SplitTournament \
  --require SmallQuasiKernel.SplitTournament.semicomplete_average \
  --require SmallQuasiKernel.SplitTournament.promote \
  --require SmallQuasiKernel.SplitTournament.canonical \
  --require SmallQuasiKernel.SplitTournament.hasSmallQuasiKernel \
  --out /tmp/sqk-split-independent --per-module-replay
```

Independent receipt: `/tmp/sqk-split-independent/receipt.json`.
Source SHA-256 values match the submitted candidate:

- SplitTournament:
  `c90df53840a3b77e5c08d60ddd6f099390f22f247ae3173b7d16caa15df2f429`.
- Basic:
  `4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2`.
- Mathlib manifest:
  `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.

The toolchain is `leanprover/lean4:v4.35.0`. All nine dependency repositories
matched the manifest pins and had no tracked changes. Candidate documentation,
GitHub-math and diff-whitespace checks passed with Python 3.12.3 and
`markdown-it-py==4.2.0`. This is an exact two-module verification, not a
full-repository build, hosted CI result, root registration or status promotion.

## Verdict and remaining scope

**Accepted as faithful, independently compiled, axiom-audited and
kernel-replayed split-core support.** The exposed canonical witness and exact
missed-satellite budget are suitable for the later guard composition.
Restoration of satellite arcs still needs that separate guard proof and the
terminal-P assembly. Neither this module nor this review supplies a reduction
from arbitrary sourcefree digraphs. **Full SQK remains unproved.**
