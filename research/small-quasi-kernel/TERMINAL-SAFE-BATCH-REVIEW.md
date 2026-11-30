# Independent review: terminal safe-batch Lean reduction

Reviewed 30 November 2026. **Accepted as a structural partial theorem only.**
This independently checks the repository's original safe-batch argument,
not a proof of the full terminal-P half theorem or of full SQK.

## Exact candidate and scope

Candidate commit: `a1fc1a25c8d0cb8154b8306129183fb1cb846cde`.
The candidate adds only `TerminalSafeBatch.lean` and
`TERMINAL-SAFE-BATCH-LEAN.md`. The exact committed source and its note were
read in a clean detached checkout. Root instructions match the review branch
and both permanent branches; no nested instructions were found. This review
changes only this receipt, not proof files, registrations, or status pages.

The endpoint `SmallQuasiKernel.TerminalSafeBatch.exists_terminal_core`
quantifies over any finite vertex type and any loopless sourcefree digraph D
satisfying P: distinct nonadjacent vertices have comparable outgoing rows.
It constructs a spanning subgraph H preserving undirected adjacency,
sourcefreeness and P, together with a maximal-row representative core M.
Either H has no digon within M, or D has an independent complete singleton
satisfying the half-size bound. Minimum arc count, core existence and safe
batch choice are proved internally, not assumed at the endpoint.

The unchanged Basic definitions use incoming sourcefreeness and outward paths
of length zero, one or two. Independence excludes every arc between selected
vertices, including loops. The cardinal inequality is twice the selection's
cardinality at most the vertex cardinality. These are the intended conventions.
The final singleton is complete in D itself, not just in H or its core.

## Independent proof review

Finite maximal-element choice yields a maximal row above every row. Choosing
one vertex per distinct maximal row gives the core; equal rows are identified
only inside the chosen representatives. The separate `core_represents` theorem
establishes exactly one representative for every maximal row. Comparability
and maximality force adjacency between distinct representatives. Every vertex
has a core predecessor by lifting an incoming arc through row containment,
which also proves sourcefreeness of the induced core.

Arc minimization is over all admissible spanning subgraphs and is nonvacuous:
D itself is admissible. The safe-batch dichotomy is proved from P and
looplessness. If both directions were unsafe, the two witness rows would be
incomparable while neither arc between their vertices could exist, contradicting
P. No core orientation or single-edge sparsification assumption is used.

Deleting a safe batch preserves adjacency using reverse arcs. Every old row
containment survives: if an upper row loses the batch target and the lower row
contains that target, the lower row belongs to the same batch and loses it too.
Thus P survives. The digon arc ensures strict arc-count reduction. Minimality
then forces loss of sourcefreeness; only the batch target can lose its last
predecessor. Consequently every old predecessor of that target lies in the
batch. Core maximality and representative uniqueness identify its sole core
predecessor. Semicompleteness makes the target point to every other core
vertex, yielding a path of length at most two to every vertex. Subgraph
inclusion transfers these paths to D, and D's looplessness ensures singleton
independence. The digon's distinct endpoints establish the cardinal budget.
The opposite safe direction is handled by the same theorem with roles swapped.

## Quantifiers and remaining obligations

The theorem is universe-polymorphic and assumes only `Finite`, not a chosen
enumeration or nonempty instance. Empty vertex types are included: the core
is empty and its no-digon branch holds. Loops are explicitly excluded, whereas
digons in D and H are allowed and are the key second-branch case. A loopless
sourcefree singleton type cannot satisfy the hypotheses. No hidden positivity,
chosen-core, maximality, minimality or safe-batch premise remains on the endpoint.

The no-digon branch is a structural alternative, not a half-size quasi-kernel
construction. The oriented-core guard, split-graph bound and their assembly
are not formalized here. Nor is there a reduction from arbitrary sourcefree
digraphs to P. Thus this endpoint alone proves neither the entire terminal-P
half theorem nor full SQK. No novelty or publication-status promotion follows
from this receipt.

## Independent executable receipt

Fresh verification passed at `2026-11-30T18:30:04.047591+00:00`.
Both Basic and TerminalSafeBatch were rebuilt with warnings as errors.
The all-owned audit checked all 56 declarations, including 28 theorems;
all 14 required endpoints were separately confirmed to have theorem kind
from the emitted declaration records. Only `propext`, `Classical.choice`
and `Quot.sound` occur as transitive axioms. Stock-kernel replay passed for
both modules with unrelated project objects excluded. All four compile,
audit and replay commands exited zero. The input hashes were unchanged
throughout verification. No admitted proofs, custom axioms or native-computation
axioms were accepted.

Reproduce from the exact candidate checkout:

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
  --out /tmp/sqk-terminal-safe-batch-independent
```

Independent local receipt: `/tmp/sqk-terminal-safe-batch-independent/receipt.json`.
Its source SHA-256 values match the submitted candidate:

- TerminalSafeBatch:
  `1bf3dbfe4b8945d84a346bcbeae22ac4abf8f29afc5b119feb7e8fcb92ce99c9`.
- Basic:
  `4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2`.
- Mathlib manifest:
  `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.

The toolchain is `leanprover/lean4:v4.35.0`. All nine installed dependency
repositories matched their pinned manifest commits and had no tracked edits.
Basic, dependency pins and verifier scripts were not changed by the candidate.
Candidate documentation, GitHub-math and diff-whitespace checks passed;
documentation used Python 3.12.3 and `markdown-it-py==4.2.0`.
This is an exact two-module closure check, not a full-repository build or
hosted CI result.

## Verdict

**Accepted: faithful, independently compiled, axiom-audited and kernel-replayed
structural support.** No mathematical or formal statement defect was found.
The claimed structural reduction is established with the stated hypotheses;
the terminal half-bound assembly and the unrestricted conjecture remain
separate obligations. **Full SQK remains unproved.**
