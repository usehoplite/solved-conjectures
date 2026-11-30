# Terminal comparable rows: half-size quasi-kernel theorem

30 November 2026. This checkpoint proves the half-size theorem for the terminal
row-comparability class, including empty finite graphs. It is not a proof of
general Small Quasi-kernel and makes no novelty claim.

Implementation:
[TerminalComparable.lean](../../lean/Conjectures/SmallQuasiKernel/TerminalComparable.lean).

## Final theorem

The endpoint `SmallQuasiKernel.TerminalComparable.hasSmallQuasiKernel`
assumes only a finite vertex type, a loopless sourcefree digraph D, and P.
It proves the unchanged Basic predicate `HasSmallQuasiKernel D`: an
independent set reaching every vertex in at most two outward arcs, with
twice its cardinality at most the total vertex cardinality.

There are no representative-core, arc-minimality, orientation, king, budget,
split-theorem, or universal-transfer hypotheses in this endpoint. The empty
vertex type is handled using Basic's empty quasi-kernel theorem.

## Exact guard scope

The graph is loopless and satisfies P: distinct nonadjacent vertices have
inclusion-comparable outgoing rows. M is a maximal-row representative core
in the precise sense of the checked
[TerminalSafeBatch module](../../lean/Conjectures/SmallQuasiKernel/TerminalSafeBatch.lean).
The induced core has no digons. For a vertex r in M which reaches each core
vertex by a path of length at most two inside the core, form the split graph
by retaining exactly arcs with tails in M. Let U consist of noncore vertices
not reached from r within two split-graph steps.

The guard proves that every vertex of U is nonadjacent to r in the original
graph, not just the split graph. It then proves each such vertex's outgoing
row is contained in r's row. Thus the canonical set consisting of r together
with U is independent in the original graph and reaches every vertex in at
most two outward steps.

The theorem `canonical_small_of_budget` connects this canonical set to
the precise split-tournament budget interface. The core king and budget remain explicit hypotheses of that intermediate
theorem only. The final endpoint discharges both using the checked split
dependency and safe-batch reduction.

## Argument

If a missed vertex u points to r, choose a maximal-row representative m whose
row contains u's row. Then m points to r, and core orientation prevents r
from pointing to m. The king property supplies a core path r to x to m.
Being missed prevents x from pointing to u. Row containment and orientation
prevent u from pointing to x; looplessness of m also prevents u from pointing
to m. Therefore P compares the rows of u and x. Containment of x's row in
u's row contradicts x pointing to m. The other containment gives x pointing
to r, contradicting the core arc from r to x. This proves the incoming guard.

The outgoing guard follows directly from being missed. P compares each
missed vertex's row with r's row; maximality of r gives containment in r's
row in either case. An arc between two missed vertices would therefore make
the target reachable directly from r. These facts prove canonical
independence. Coverage follows by retaining the split paths and adding each
missed vertex to the canonical set.

The argument is the oriented-core restoration step in shared
`SQK-SAFE-BATCH.md`, revision 42. The written argument had independent
analytic review; this Lean checkpoint requires its own independent review.
The split-budget proof was developed separately by the assigned
SplitTournament author. No unpublished mathematical fact is imported as an
axiom.

## Scope discipline

Only the new module and this receipt are owned by this workstream. Existing
Basic, TerminalSafeBatch, other modules, dependency pins, root imports,
indexes, and status pages remain unchanged. Exact adjacency is necessary
when lifting independence from a sparsified graph; subgraph inclusion alone
only lifts paths. The module includes `quasiKernel_lift` proving both
parts under the correct hypotheses.

## Checked dependency composition

The safe-batch reduction constructs an admissible spanning graph H and its
maximal-row core. Its singleton branch already proves the half-size result
in D. In its oriented-core branch, remove arcs whose tails are outside the
core. The resulting split graph stays loopless and sourcefree and has a
semicomplete core. SplitTournament supplies a core king and the exact
missed-satellite budget. The guard proves independence after restoring all
arcs of H; the same split paths still prove coverage. Finally H and D have
identical undirected adjacency, so independence lifts, while subgraph
inclusion lifts every path. Cardinality is unchanged.

The exact dependencies were inspected before composition:

- TerminalSafeBatch source at `a1fc1a25`, independently accepted in review
  commit `22c71d72`.
- SplitTournament source at `f11a4814`, independently accepted in review
  commit `5b5a6acd`. Its unchanged source hash is
  `c90df53840a3b77e5c08d60ddd6f099390f22f247ae3173b7d16caa15df2f429`.
  The dependency was cherry-picked unchanged; no earlier module was edited.

The assembled theorem remains restricted to P. Transfer from arbitrary
graphs to P is not proved or assumed, so full SQK remains open. Independent
review of the final composition is separate from the accepted dependency
reviews and is requested on its immutable checkpoint.

## Guard-stage reproduction

Run from the repository root:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.TerminalComparable \
  --require SmallQuasiKernel.TerminalComparable.missed_not_reverse \
  --require SmallQuasiKernel.TerminalComparable.missed_row_subset \
  --require SmallQuasiKernel.TerminalComparable.canonical_independent \
  --require SmallQuasiKernel.TerminalComparable.canonical_complete \
  --require SmallQuasiKernel.TerminalComparable.canonical_isQuasiKernel \
  --require SmallQuasiKernel.TerminalComparable.coreSplit_sourceFree \
  --require SmallQuasiKernel.TerminalComparable.canonical_card_le \
  --require SmallQuasiKernel.TerminalComparable.canonical_small_of_budget \
  --require SmallQuasiKernel.TerminalComparable.quasiKernel_lift \
  --out /tmp/sqk-terminal-guard-verification
python3 scripts/check_lean_docs.py
python3 scripts/check_github_math.py --changed-since origin/main
git diff --check
```

This is a target-closure check, not a full-repository build or hosted CI.
The closure at this stage contains Basic, TerminalSafeBatch, and
TerminalComparable. TerminalSafeBatch is used unchanged from commit
`a1fc1a25`; its source SHA-256 is
`1bf3dbfe4b8945d84a346bcbeae22ac4abf8f29afc5b119feb7e8fcb92ce99c9`.

## Guard-stage verification receipt

The exact-closure gate passed at `2026-11-30T18:33:12.145454+00:00`.
Receipt: `/tmp/sqk-terminal-guard-verification/receipt.json`.
Strict compilation, all-owned transitive axiom audit, and stock-kernel replay
passed across all three modules. The audit covers 73 owned declarations,
including 41 theorems; all nine required endpoints were separately confirmed
to have theorem kind. Only `propext`, `Classical.choice`, and
`Quot.sound` occur as transitive axioms. All recorded input hashes matched
the guard-stage files; no admitted proofs or native-computation axioms occur.

TerminalComparable source SHA-256:
`22aa1c7bffb1378451814502a3b2e1a275c5fd324e311fabe008dbf677a345de`.

Toolchain: `leanprover/lean4:v4.35.0`. The unchanged Mathlib manifest hash is
`02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.
Documentation and GitHub-math checks pass with Python 3.12.3,
`markdown-it-py==4.2.0`, and Pandoc 3.9. The scoped diff check passes.

The guard-stage receipt above is historical evidence for commit `6172d33c`,
not a substitute for verification of the final four-module closure below.

## Final reproduction

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.TerminalComparable \
  --require SmallQuasiKernel.TerminalComparable.missed_not_reverse \
  --require SmallQuasiKernel.TerminalComparable.missed_row_subset \
  --require SmallQuasiKernel.TerminalComparable.canonical_independent \
  --require SmallQuasiKernel.TerminalComparable.canonical_complete \
  --require SmallQuasiKernel.TerminalComparable.canonical_isQuasiKernel \
  --require SmallQuasiKernel.TerminalComparable.coreSplit_sourceFree \
  --require SmallQuasiKernel.TerminalComparable.canonical_card_le \
  --require SmallQuasiKernel.TerminalComparable.quasiKernel_lift \
  --require SmallQuasiKernel.TerminalComparable.orientedCore_hasSmallQuasiKernel \
  --require SmallQuasiKernel.TerminalComparable.hasSmallQuasiKernel \
  --out /tmp/sqk-terminal-comparable-verification --per-module-replay
```

The exact closure consists of Basic, TerminalSafeBatch, SplitTournament,
and TerminalComparable. This is not a full-repository build, hosted CI,
root registration, catalogue promotion, or proof of the general conjecture.

## Final verification receipt

The final four-module gate passed at `2026-11-30T18:43:11.099632+00:00`.
Machine receipt: `/tmp/sqk-terminal-comparable-verification/receipt.json`.
Every compile command used warnings as errors. The all-owned audit covered
89 declarations, including 57 theorems, and all ten required endpoints were
separately checked to have theorem kind. The only transitive axioms are
`propext`, `Classical.choice`, and `Quot.sound`. Stock-kernel replay
passed separately for every module. All commands exited zero; every
recorded input hash was rechecked against the final files.

Final TerminalComparable SHA-256:
`d07ea0711e4fa3fa39e35bc8d8a30be6ecd68abbe358995d40ade772b75ca042`.

Basic, TerminalSafeBatch, and SplitTournament retain their exact checked
source hashes. Toolchain, Mathlib manifest, root imports, verification
scripts, indexes, and status pages are unchanged. The documentation and
GitHub-math checks and the final scoped diff check pass.
