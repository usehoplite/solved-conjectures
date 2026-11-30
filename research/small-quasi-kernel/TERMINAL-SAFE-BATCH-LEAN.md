# Terminal row-comparability: safe-batch structural theorem

30 November 2026. This is a structural partial theorem toward Small
Quasi-kernel, not a proof of the general conjecture or even the entire
terminal-class half theorem.

## Exact statement

The implementation is
[TerminalSafeBatch.lean](../../lean/Conjectures/SmallQuasiKernel/TerminalSafeBatch.lean).
Its final endpoint is
`SmallQuasiKernel.TerminalSafeBatch.exists_terminal_core`.

For every finite loopless sourcefree digraph D satisfying P, where P says that
distinct nonadjacent vertices have inclusion-comparable outgoing rows, there
exist a spanning subgraph H and a set M such that:

- H is a subgraph of D with exactly the same undirected adjacency, remains
  sourcefree, and satisfies P.
- M contains exactly one representative of each distinct inclusion-maximal
  outgoing row of H; every outgoing row is contained in one represented by M.
- Either the induced core H[M] has no digons, or a singleton is an independent
  complete outward quasi-kernel of D satisfying the half-size bound.

The quantification uses arbitrary finite vertex types, including the empty
type. No nonempty hypothesis, chosen core, minimality assumption, safe-batch
assumption, or unpublished mathematical theorem is required by the endpoint.
The original Basic definitions of independence, sourcefreeness, outward
two-step reachability, and half-size cardinality are unchanged.

The separate endpoints `core_semicomplete`, `core_predecessor`, and
`core_sourceFree` prove that M is semicomplete, every vertex of H has a
predecessor in M, and H[M] is sourcefree. `core_represents` proves uniqueness
and existence of a representative for every maximal row, including equal-row
fibers. On an empty vertex type the representative set is necessarily empty
and the no-digon branch holds. The singleton argument obtains two distinct
vertices from a core digon, establishing the budget without a nonempty
cardinality assumption.

## Argument and provenance

This formalizes the repository campaign's safe-batch argument recorded in
shared note `SQK-SAFE-BATCH.md`, revision 42, independently accepted
analytically by `thr_d0b8d22525984fc4a9208fe9c9acab35` (evidence `sc_f5863b6a2d2dd8ab437f52111d208892458e2b634ad460dacc06c96792364a5d`) and
`thr_f264099d7324493bb782241b22ea6cf1` (evidence `sc_a3812d7e87a9e80d08a1f2043b2f471bcdb2040959ecede2608531b0f634d73b`). Those are reviews of
the written argument, not independent reviews of this Lean candidate.
No literature-novelty or publication-readiness claim is made.

Finite maximal-element choice supplies a maximal row above each vertex row.
Choosing representatives of distinct maximal rows yields the core. P and
representative uniqueness force semicompleteness, while sourcefreeness and
row containment give a core predecessor for every target.

The proof minimizes the number of arcs among all admissible spanning
subgraphs, using finite minimization on sets of ordered pairs. The admissible
family contains D. This is cardinality minimization, not an assumed
termination process.

For a core digon a to b and b to a, let A contain all z whose row is contained
in a's row and which point to b; define B symmetrically. If neither b points
to all of A nor a points to all of B, witnesses have incomparable rows. P
forces adjacency, but either direction contradicts the witness conditions
and row containment.

In the first case erase every arc from A to b. Reverse arcs preserve exact
undirected adjacency. All old row containments survive: if an upper row
loses b and a lower row contains b, the lower row also belongs to A and loses
b. Therefore P survives. At least one arc is erased. Only b can lose its last
predecessor, so arc minimality implies that every predecessor of b lies in A.
A core predecessor's row is then contained in a's maximal row; maximality
and unique representation identify that predecessor with a. Semicompleteness
now makes b point to every other core vertex. Every target has a core
predecessor, so b reaches it within two steps. Subgraph inclusion lifts these
paths to D, whose looplessness gives singleton independence. The other case
is symmetric.

The no-digon alternative is deliberately left as an alternative. This module
does not import or formalize the one-way split theorem or the oriented-core
guard and budget argument. It does not prove transfer from arbitrary digraphs
to the P class. Full SQK remains unproved.

## Reproduction

Run from the repository root:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.TerminalSafeBatch \
  --require SmallQuasiKernel.TerminalSafeBatch.exists_maximal_row \
  --require SmallQuasiKernel.TerminalSafeBatch.exists_core \
  --require SmallQuasiKernel.TerminalSafeBatch.core_represents \
  --require SmallQuasiKernel.TerminalSafeBatch.core_semicomplete \
  --require SmallQuasiKernel.TerminalSafeBatch.core_predecessor \
  --require SmallQuasiKernel.TerminalSafeBatch.core_sourceFree \
  --require SmallQuasiKernel.TerminalSafeBatch.batch_dichotomy \
  --require SmallQuasiKernel.TerminalSafeBatch.erase_containment \
  --require SmallQuasiKernel.TerminalSafeBatch.erase_adjacency \
  --require SmallQuasiKernel.TerminalSafeBatch.erase_comparable \
  --require SmallQuasiKernel.TerminalSafeBatch.exists_arc_minimum \
  --require SmallQuasiKernel.TerminalSafeBatch.batch_forces_source \
  --require SmallQuasiKernel.TerminalSafeBatch.safe_digon_singleton \
  --require SmallQuasiKernel.TerminalSafeBatch.exists_terminal_core \
  --out /tmp/sqk-terminal-safe-batch-verification
python3 scripts/check_lean_docs.py
python3 scripts/check_github_math.py --changed-since origin/main
git diff --check
```

The exact closure contains only Basic and TerminalSafeBatch. The verifier
rebuilds both with warnings as errors, audits all owned declarations and
required endpoints, and replays the stock kernel with unrelated project
objects excluded. Allowed transitive axioms are only `propext`,
`Classical.choice`, and `Quot.sound`. No custom axioms, admitted proofs,
or native-computation axioms are used.

This scoped checkpoint preserves all existing modules, toolchain and Mathlib
pins, root imports, indexes, and status pages. It is not a full-repository
build, hosted CI result, or catalogue promotion.

## Checked receipt

The exact-closure gate passed at `2026-11-30T18:24:47.260098+00:00`.
Receipt: `/tmp/sqk-terminal-safe-batch-verification/receipt.json`.
Both modules compiled strictly; all 56 owned declarations, including 28
theorems, passed the transitive axiom audit. All 14 required endpoints were
also checked to have theorem kind in the audit records. Stock-kernel replay
passed for both modules. Every verifier command exited zero, and all recorded
source and verifier-input hashes remained unchanged.

SHA-256:

- TerminalSafeBatch:
  `1bf3dbfe4b8945d84a346bcbeae22ac4abf8f29afc5b119feb7e8fcb92ce99c9`.
- Basic:
  `4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2`.
- Mathlib manifest:
  `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.

Pinned toolchain: `leanprover/lean4:v4.35.0`.
Documentation and GitHub-math checks passed with Python 3.12.3,
`markdown-it-py==4.2.0`, and Pandoc 3.9; the scoped diff check passed.
The documentation tools were installed in a temporary environment without
changing repository dependencies or setup configuration.
