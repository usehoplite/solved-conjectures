# Independent review: terminal row-comparability half theorem

Reviewed 30 November 2026. **Accepted as a complete Lean proof of the
terminal-P half-size theorem, not of the unrestricted Small Quasi-kernel
conjecture.** This receipt makes no literature-novelty or publication claim.

## Exact candidate and statement

Candidate commit: `b5d4af54696836b773f561a95f8182cb83b643b0`.
The complete final `TerminalComparable.lean`, its receipt and the dependency
interfaces were read in a clean detached checkout. This review includes the
guard proof, not merely the final assembly. The earlier guard-stage source
is not substituted for this final candidate. Root instructions match the
review branch; no nested instructions were found. Only this new review file
is changed by the reviewer.

The final endpoint `SmallQuasiKernel.TerminalComparable.hasSmallQuasiKernel`
quantifies over arbitrary finite vertex types and assumes precisely a
loopless sourcefree digraph D with comparable outgoing rows for every pair
of distinct nonadjacent vertices. It proves Basic's unchanged
`HasSmallQuasiKernel D`: an independent set reaching every vertex by zero,
one or two outward arcs, whose cardinality doubled is at most the vertex
cardinality. Sourcefreeness means an incoming predecessor for each vertex.

There is no nonempty-type, chosen-core, minimality, orientation, king,
cardinal-budget, split-theorem or transfer premise on this final theorem.
Those used at intermediate stages are discharged by the composition.
The comparable-rows assumption P remains essential to the stated scope;
it is not the unrestricted conjecture.

## Guard proof audit

The split graph retains exactly arcs with tails in the maximal-row core M.
A missed vertex is outside M and not reached from the root r within two
steps in this split graph. Core kinghood requires its intermediate vertices
to lie in M, so it really does give split-graph reachability of core vertices.

Suppose a missed vertex u points to r. A represented maximal row containing
u's row belongs to a core vertex m, hence m points to r. Looplessness excludes
m equal to r, and the no-digon hypothesis on the core excludes r pointing
to m. The core king property therefore supplies a path r to x to m inside M.
Being missed excludes x pointing to u. If u pointed to x, row containment
would give m pointing to x, contradicting the core arc x to m. Likewise u
cannot point to m, because containment would give a loop at m. The proof
also establishes u and x are distinct before invoking P.

Thus P compares u's and x's rows. If u's row is contained in x's, the arc
u to r gives x to r, contradicting r to x in the oriented core. In the
opposite containment, x to m gives u to m, already excluded. This proves
the incoming guard in the original graph, not merely in the split graph.
The outgoing guard follows immediately from being missed.

P now compares u's row with r's. Either it is contained in r's row directly,
or maximality of r supplies the reverse containment needed. Consequently
an arc between two missed vertices would make its target an outneighbor of
r, contradicting missedness. Together with both guards and looplessness,
this proves independence of the root plus all missed vertices after all
original arcs are restored. Split paths lift to original paths; every
remaining missed vertex is selected and reaches itself. Coverage is therefore
complete, not merely core coverage.

## Composition audit

The accepted safe-batch theorem constructs an adjacency-preserving,
sourcefree, P-preserving spanning subgraph H and maximal-row representative
core. Its singleton branch already gives the required result in D.
In the no-core-digon branch, looplessness of H follows from its inclusion
in D. Every vertex has a core predecessor, so the split graph of H remains
sourcefree. Its arc tails lie in M and its core is semicomplete, exactly
matching the accepted SplitTournament interface.

The split theorem supplies a root, core kinghood with core intermediate,
and the budget for precisely the noncore vertices missed in that split
graph. `coreKing_lift` forgets only the extra tail-membership conjuncts.
The budget is passed unchanged to `canonical_small_of_budget`; no mismatch
between original and split reachability, or between all satellites and
missed satellites, is introduced. The union-cardinality bound gives the
half-size inequality for the guarded canonical selection in H.

Finally `quasiKernel_lift` uses both required facts: subgraph inclusion
lifts outward paths, while equality of undirected adjacency preserves
independence even when an arc in D corresponds only to its reverse in H.
It correctly checks both directions of independence. The vertex type and
selected set remain unchanged, so the cardinal budget transfers verbatim.
Subgraph inclusion alone is not incorrectly used to lift independence.

The arbitrary finite empty type is handled before root selection by Basic's
empty quasi-kernel theorem. Nonempty sourcefree loopless graphs supply the
remaining existence requirements internally. Digons in D or H are allowed;
only the selected oriented-core branch assumes none inside its core, and
the safe-batch alternative discharges that branch distinction. No hidden
hypothesis or mathematical gap was found.

## Independent executable verification

The fresh four-module gate passed at `2026-11-30T18:46:46.044680+00:00`.
Basic, TerminalSafeBatch, SplitTournament and TerminalComparable were all
rebuilt with warnings as errors. The all-owned audit covered 89 declarations,
including 57 theorems, with only `propext`, `Classical.choice` and `Quot.sound`
allowed transitively. All ten required endpoints were separately confirmed
to have theorem kind from the emitted declaration records. Every module
passed stock-kernel replay in a separate process, with unrelated project
objects excluded. All six commands exited zero and all recorded input
hashes remained unchanged. No admitted proofs, custom axioms or
native-computation axioms were accepted.

Reproduction from the exact candidate checkout:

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
  --out /tmp/sqk-terminal-comparable-independent --per-module-replay
```

Independent receipt:
`/tmp/sqk-terminal-comparable-independent/receipt.json`.
Source SHA-256 values:

- TerminalComparable:
  `d07ea0711e4fa3fa39e35bc8d8a30be6ecd68abbe358995d40ade772b75ca042`.
- TerminalSafeBatch:
  `1bf3dbfe4b8945d84a346bcbeae22ac4abf8f29afc5b119feb7e8fcb92ce99c9`.
- SplitTournament:
  `c90df53840a3b77e5c08d60ddd6f099390f22f247ae3173b7d16caa15df2f429`.
- Basic:
  `4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2`.

All three dependency hashes match the previously accepted sources.
Toolchain: `leanprover/lean4:v4.35.0`. Mathlib manifest SHA-256:
`02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.
All nine installed dependency repositories matched their pinned commits and
had no tracked changes. Candidate documentation, GitHub-math and whitespace
checks passed with Python 3.12.3 and `markdown-it-py==4.2.0`.
This is an exact four-module check, not a full-repository build or hosted CI.

## Verdict and limits

**Accepted: the terminal-P half theorem is faithfully stated and independently
compiled, axiom-audited and kernel-replayed, including the guard and full
composition.** The earlier conditional king/budget and oriented-core stages
are now discharged for this class. No proof, dependency, registration, index
or status file was changed by this review.

The endpoint still assumes P. Neither a universal reduction to P nor a
replacement covering arbitrary sourcefree digraphs is proved here.
**Full SQK remains unproved and is not Lean-verified.**
