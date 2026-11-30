# One-way split core: canonical half-budget dependency

30 November 2026. This is a necessary dependency of the terminal
row-comparability theorem, not a proof of general Small Quasi-kernel or a
standalone novelty claim. It does not formalize the universal uncrossing transfer.

## Exact interface

The implementation is
[SplitTournament.lean](../../lean/Conjectures/SmallQuasiKernel/SplitTournament.lean).
It imports only the accepted Basic module and Mathlib. It changes no existing
module, definition, root import, index, package pin, or verification script.

For a finite vertex type V, a digraph G, and a core set M, the hypotheses are:

- G is loopless and sourcefree.
- Every arc has its tail in M, so vertices outside M are sinks.
- Any two distinct core vertices have an arc in at least one direction.

Thus the proved interface permits a semicomplete core, including digons; it
applies in particular to the tournament core needed by the terminal theorem.
Neither comparable outgoing rows nor a no-digon hypothesis is required here.

`SmallQuasiKernel.SplitTournament.canonical` additionally assumes V nonempty
and returns a vertex r in M with both of the following properties:

- For every m in M, either r equals m, r points to m, or r points to a core
  vertex x which points to m. The intermediate vertex is explicitly in M.
- Twice one plus the number of vertices outside M not reached from r in at
  most two steps is at most the cardinality of V.

The cardinality in the second clause is `Nat.card` of the exact subtype
whose predicate is `v ∉ M ∧ ¬ Reaches₂ G {r} v`. The witness is exposed, rather
than hidden inside a quasi-kernel existence statement, for the later guard
assembly that restores satellite arcs.

`SmallQuasiKernel.SplitTournament.hasSmallQuasiKernel` proves the unchanged
Basic predicate `HasSmallQuasiKernel G`, also when V is empty. On nonempty V
its quasi-kernel is r together with precisely those unreached satellites.

## Proof and attribution

The auxiliary satellite graph comes from the reversed proof of Theorem 12 of
[Results on the Small Quasi-Kernel Conjecture, arXiv:2207.12157v1](https://arxiv.org/html/2207.12157v1).
The published stronger estimate is not claimed as a new result and is not
formalized here. This dependency retains only the elementary counting needed
for the half bound; it uses no Jensen inequality, square roots, minimax,
weighted equilibrium, or unproved mathematical hypothesis.

Choose one core predecessor p(x) for each satellite x. Distinct satellites
x and y are adjacent in the auxiliary relation from x to y when their chosen
parents agree or p(x) points to p(y). This relation is semicomplete. Counting
incoming and outgoing arcs gives a satellite x of outdegree d such that the
satellite count i is at most twice d plus one. The helper
`semicomplete_average` establishes this by finite sums, with no division or
subtraction in its output inequality.

For a core vertex p, maximize the cardinality of the closed core outgoing
neighborhood among those containing p's closed core outgoing neighborhood.
The resulting r is a core king: a target not reached within two steps would
point to every vertex in r's closed neighborhood, strictly enlarging it.
The helper `promote` proves both the closed-neighborhood containment and king
property.

Apply promotion to p(x). The king reaches x and all d auxiliary outneighbors,
so if u satellites remain unreached, then u plus d plus one is at most i.
The two integer inequalities give twice one plus u at most i plus one,
which is at most the full vertex count because the core is nonempty.
The unreached satellites together with r are independent and complete.

If there are no satellites, promotion alone supplies a core king.
Sourcefreeness and looplessness give two distinct vertices, enough for the
singleton half bound. The empty total vertex type is handled separately by
Basic's empty quasi-kernel theorem.

The written argument was independently accepted before this implementation.
That mathematical review is distinct from independent review of this Lean
checkpoint; the latter is requested after the immutable checkpoint is pushed.

## Verification scope

The exact target closure consists of Basic and SplitTournament. The target
verification command is:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.SplitTournament \
  --require SmallQuasiKernel.SplitTournament.semicomplete_average \
  --require SmallQuasiKernel.SplitTournament.promote \
  --require SmallQuasiKernel.SplitTournament.canonical \
  --require SmallQuasiKernel.SplitTournament.hasSmallQuasiKernel \
  --out /tmp/split-tournament-verification --per-module-replay
```

The complete repository gate, root registration, public status promotion,
and general Small Quasi-kernel proof are outside this checkpoint's scope.

### Local target receipt

The command above passed on 30 November 2026, from 18:35:28 to 18:35:58 UTC.
Both exact-closure modules compiled with warnings treated as errors.
The all-owned audit checked all 33 declarations (21 theorems) in the two
modules, including all four required endpoints, and allowed only
`propext`, `Classical.choice`, and `Quot.sound`. Stock-kernel replay passed
separately for each module. No sorry, custom axiom, native-computation axiom,
or additional unproved mathematical premise is used.

Source SHA-256 values:

```text
Basic.lean
4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2
SplitTournament.lean
c90df53840a3b77e5c08d60ddd6f099390f22f247ae3173b7d16caa15df2f429
```

The pinned toolchain is `leanprover/lean4:v4.35.0`; the unchanged manifest
SHA-256 is:

```text
02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953
```

These are local target-scoped results, not hosted CI, independent Lean review,
or the complete repository gate. The reproducible target helper also writes
a machine-readable receipt and individual compile, audit, and replay logs
under its specified output directory.
