# Independent review: kernel-perfect designated-set Lean support

Reviewed 30 November 2026 as a bounded supporting-theorem audit.

## Exact scope and source

The reviewed commit is `2df838ad891fd2eb7598c716a9612ec5d58cb03c`, on
`hoplite/rhegion-af5e9bfb`, with parent `766e4bbd`. It adds only
`lean/Conjectures/SmallQuasiKernel/KernelPerfect.lean` and
`research/small-quasi-kernel/KERNEL-PERFECT-LEAN.md`. The root instructions
match the review checkout; there are no nested instruction files. This review
changes neither proof sources nor dependencies, root imports, or indexes.

The primary source is Jiangdong Ai, Xiangzhou Liu and Fei Peng,
*A Variable Version of the Quasi-Kernel Conjecture*, Electronic Journal of
Combinatorics 32(2), P2.53 (20 June 2025),
[DOI 10.37236/13653](https://doi.org/10.37236/13653).
The [primary PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p53/pdf/)
was fetched independently for this review. Its SHA-256 is
`883d988a15a4c457537e91a9d0e504432cd0a2a806cd6c1b6d199e92bcdca760`.
Definitions on pages 1–2, Definition 7, and Lemmas 13–14 on pages 8–9 were
read, rather than relying only on the implementation's receipt.

The paper uses inward kernels. Reversing every arc gives the outward
statement proved here; the argument does not assume that kernel-perfectness
of a fixed directed graph is invariant under reversal. The paper's set open
neighborhood consists of vertices at distance exactly one from the set, so
it excludes the set. The explicit definition `externalOutNeighbors G P =
outNeighbors G P \ P` is therefore necessary: raw `outNeighbors` can contain
vertices of `P` reached by its internal arcs.

## Mathematical and quantifier audit

`IsOutwardKernelOn` requires the kernel to lie in the designated set, be
independent in the ambient graph, and cover the designated set in zero or
one outward arc. `OutwardKernelPerfect` quantifies over every subset of that
set. This is exactly the induced-subgraph property, not merely the existence
of one kernel of the designated set. Both directions of an internal arc are
excluded by `Independent`, since it quantifies over ordered vertex pairs.

All declarations are universe-polymorphic. The main theorem assumes an
arbitrary finite vertex type, explicit looplessness, and precisely the
kernel-perfect hypothesis on `P`. It assumes neither source-freeness nor
nonemptiness of the vertex type or `P`. Digons are allowed. No decidable
adjacency, fixed finite order, or inhabited-type restriction narrows the
statement; classical choice supplies the choices inside the proof.

The insertion proof explicitly removes both the new vertex and its
out-neighbors from each induced subset before taking a kernel. The remainder
lies in the old kernel-perfect set. Adding the new vertex to that kernel
introduces no arc in either direction: one direction is excluded by the
remainder's definition and the other by the closed-neighborhood hypothesis.
Looplessness handles its self-pair. Every removed vertex is covered by the
new vertex and every remaining vertex by the old kernel.

The finite maximal-extension theorem works in any allowed region containing
`P`. If an allowed vertex were not covered in one step, insertion would
produce a strictly larger allowed kernel-perfect set, contradicting
maximality. In Lemma 14's application the allowed region is the complement
of `externalOutNeighbors G P`, so it contains all of `P`. Vertices outside
this region are reached directly from `P`, hence from its extension. A kernel
of that extension reaches every vertex in at most two steps, covers `P` in
one step, and lies in the allowed region. This proves external avoidance
without incorrectly excluding internal endpoints in `P`.

The pair proof handles an arc in either direction by choosing its tail when
that tail is in the induced subset. If neither applicable arc exists, the
whole subset is independent. The same case analysis covers digons and
repeated vertices. The rooted conclusion specializes the pair to a repeated
vertex. Empty designated sets are permitted throughout; for an empty vertex
type the global coverage quantifier is vacuous and the empty kernel works.

The full `SmallQuasiKernelConjecture` in the unchanged `Basic.lean` remains a
proposition definition, not an axiom or a proved theorem. None of the six
reviewed endpoints has a half-size, weighted-coverage, or distribution
conclusion. This is established supporting mathematics attributed to the
primary source, not a newly resolved conjecture.

## Independent executable verification

The exact commit was checked in a detached audit checkout, preserving the
review branch. Run from that source tree:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.KernelPerfect \
  --require SmallQuasiKernel.outwardKernelPerfect_insert \
  --require SmallQuasiKernel.exists_dominating_outwardKernelPerfect \
  --require SmallQuasiKernel.exists_quasiKernel_covering_kernelPerfect \
  --require SmallQuasiKernel.outwardKernelPerfect_pair \
  --require SmallQuasiKernel.exists_quasiKernel_covering_pair \
  --require SmallQuasiKernel.exists_quasiKernel_covering_vertex \
  --out /tmp/sqk-kp-independent
```

The independent run finished at `2026-11-30T02:23:08.635611+00:00` with
status **PASS**. Both project sources were rebuilt with warnings as errors;
the complete local project closure is exactly `Basic` and `KernelPerfect`.
The all-owned audit checked 36 declarations, including 21 theorems, and all
six required endpoints. Their audit entries were additionally checked to be
actual theorems, not merely existing definitions. Only `propext`,
`Classical.choice`, and `Quot.sound` occur as transitive axioms. No custom,
native-computation, or sorry axiom was accepted.

The unchanged pinned stock `leanchecker -v Conjectures` replayed both local
modules, with unrelated project objects excluded from the staged search path.
Every compile, audit, and replay command exited zero. This is a focused
closure verification, not a full-repository Lean build.

The independently reproduced source hashes are:

- `KernelPerfect.lean`:
  `5c8fe8cb3f38d2f58c21d891958dfe60d0b4d516c0b55dfb1c46cc1362779e57`.
- `Basic.lean`:
  `4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2`.

The new-source hash and all declaration/theorem/endpoint counts match the
committed support receipt. The base source matches the parent revision.
The run used `leanprover/lean4:v4.35.0`; the unchanged Mathlib manifest hash
is `02e7d705d4ea86c9cfdc22f5eceb2b5bbe5a2c14806c1f3b0f6f1c251c6f2953`.
The generated `receipt.json` records these inputs and confirms they did not
change during verification. This review reproduces the committed receipt's
claims; it does not rely on possession of the author's temporary log files.

## Verdict

**Accepted as source-matched, kernel-replayed support only. No mathematical
or formal statement defect was found.** The outward Lemma 14 statement and
its pair/root consequences are faithful at the stated quantifiers, including
external avoidance, finite empty types, empty designated sets, and digons.
This does not prove a half-size or weighted bound. **Full SQK remains unproved.**
