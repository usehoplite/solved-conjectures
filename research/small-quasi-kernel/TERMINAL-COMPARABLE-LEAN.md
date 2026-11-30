# Terminal comparable rows: oriented-core restoration

30 November 2026. This checkpoint formalizes the oriented-core guard and
canonical independence argument toward the terminal-P half theorem. It is
not a proof of general Small Quasi-kernel and makes no novelty claim.

Implementation:
[TerminalComparable.lean](../../lean/Conjectures/SmallQuasiKernel/TerminalComparable.lean).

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
the precise split-tournament budget interface. At this stage the core king
and budget remain explicit hypotheses of that intermediate theorem; it must
not be described as the unconditional terminal-P half theorem.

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
The split-budget proof is being developed separately by the assigned
SplitTournament author; no unpublished mathematical fact is imported as an
axiom here.

## Scope discipline

Only the new module and this receipt are owned by this workstream. Existing
Basic, TerminalSafeBatch, other modules, dependency pins, root imports,
indexes, and status pages remain unchanged. Exact adjacency is necessary
when lifting independence from a sparsified graph; subgraph inclusion alone
only lifts paths. The module includes `quasiKernel_lift` proving both
parts under the correct hypotheses.

The final assembly must discharge core, orientation, king, and budget
hypotheses through safe-batch and the independently accepted split theorem,
and handle the empty vertex type separately. Until that assembly is checked,
the general terminal-P result remains unclaimed here. Even the assembled
terminal-P result would leave the transfer from arbitrary graphs to P open,
so it would not prove full SQK.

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
`Quot.sound` occur as transitive axioms. All recorded input hashes match
the current files; no admitted proofs or native-computation axioms occur.

TerminalComparable source SHA-256:
`22aa1c7bffb1378451814502a3b2e1a275c5fd324e311fabe008dbf677a345de`.

Toolchain: `leanprover/lean4:v4.35.0`. The unchanged Mathlib manifest hash is
`02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.
Documentation and GitHub-math checks pass with Python 3.12.3,
`markdown-it-py==4.2.0`, and Pandoc 3.9. The scoped diff check passes.

Final composition is pending the active SplitTournament workstream's
immutable checked and independently accepted candidate. Its intended public
endpoint is `SmallQuasiKernel.SplitTournament.canonical`; no provisional
version of that declaration is imported or assumed in this checkpoint.
