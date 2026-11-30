# Kernel-perfect designated sets: Lean support receipt

This is a formalization of an established supporting theorem, **not a new
discovery or a solution of the Small Quasi-kernel conjecture**. There is no
half-size conclusion. The full conjecture remains a proposition definition.

## Primary source and convention

Jiangdong Ai, Xiangzhou Liu and Fei Peng, *A Variable Version of the
Quasi-Kernel Conjecture*, Electronic Journal of Combinatorics 32(2), P2.53,
20 June 2025, DOI [10.37236/13653](https://doi.org/10.37236/13653).
The [primary PDF](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i2p53/pdf/)
was read directly: definitions on pages 1–2, Lemma 13 on pages 8–9, and
Lemma 14 on page 9. The paper uses inward kernels; every arc is reversed
for the outward convention here. No reversal-invariance of kernel-perfectness
is assumed.

The paper defines a set's open neighborhood by distance exactly one, thus
excluding the set itself. The existing Lean `outNeighbors` includes internal
arc endpoints. Consequently the new `externalOutNeighbors G P` is explicitly
`outNeighbors G P \ P`; substituting raw `outNeighbors` in the avoidance
conclusion would be incorrect.

## Checked statements and proof

[KernelPerfect.lean](../../lean/Conjectures/SmallQuasiKernel/KernelPerfect.lean)
imports the unchanged
[Basic.lean](../../lean/Conjectures/SmallQuasiKernel/Basic.lean) and Mathlib's
finite maximal-element theorem.

- `IsOutwardKernelOn G S K`: the kernel lies in the designated set, is
  independent, and reaches every designated vertex in zero or one outward arc.
- `OutwardKernelPerfect G P`: every subset of the designated set has such
  a kernel. This is the induced-subgraph property, expressed using ambient sets.
- `outwardKernelPerfect_insert`: a vertex outside a kernel-perfect set's
  closed out-neighborhood can be added while preserving kernel-perfectness.
- `exists_dominating_outwardKernelPerfect`: inside any allowed region
  containing the designated kernel-perfect set, a finite maximal extension
  dominates that region in one outward step.
- `exists_quasiKernel_covering_kernelPerfect`: for every finite loopless
  digraph and designated outward-kernel-perfect set, a complete global
  quasi-kernel covers that set in one outward step and is disjoint from its
  external out-neighborhood. This is the outward version of Lemma 14.
- `outwardKernelPerfect_pair`, `exists_quasiKernel_covering_pair`, and
  `exists_quasiKernel_covering_vertex`: any pair can be covered together;
  in particular every designated vertex can be covered. Digons and repeated
  vertices are allowed.

For the insertion step, an induced subset containing the new vertex is split
by deleting that vertex and its out-neighbors. A kernel of the remainder,
united with the new vertex, is a kernel of the subset. The maximal extension
is chosen inside the complement of the designated set's external neighborhood.
It dominates the allowed region by maximality and the forbidden region through
the original designated set. A kernel of this extension therefore reaches the
whole graph in at most two outward arcs.

All declarations are universe-polymorphic. The main result requires only
finiteness, looplessness, and the explicit kernel-perfect hypothesis; no
source-free hypothesis is needed. Empty designated sets and empty vertex types
are included. No cardinal estimate, weighted coverage bound, or distribution
claim is made.

## Reproduction

Run from the repository root with its pinned Lean v4.35.0 and unchanged
Mathlib manifest:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.KernelPerfect \
  --require SmallQuasiKernel.outwardKernelPerfect_insert \
  --require SmallQuasiKernel.exists_dominating_outwardKernelPerfect \
  --require SmallQuasiKernel.exists_quasiKernel_covering_kernelPerfect \
  --require SmallQuasiKernel.outwardKernelPerfect_pair \
  --require SmallQuasiKernel.exists_quasiKernel_covering_pair \
  --require SmallQuasiKernel.exists_quasiKernel_covering_vertex \
  --out /tmp/sqk-kernel-perfect-verification
```

The scoped gate rebuilds both project modules with warnings treated as errors,
audits every owned declaration, and replays their complete local import closure
with the stock pinned kernel checker. It does not run or assert a full-repository
build. Only the standard transitive axioms `propext`, `Classical.choice`, and
`Quot.sound` are permitted. No root imports, indexes, dependencies, or prior
proof modules are changed.

## Recorded result

The targeted gate passed on 2026-11-30T02:08:54.005853+00:00. All compile, audit,
and stock replay commands exited zero. The audited closure contains **36 owned
declarations, including 21 theorems**, across two project modules, with six
required theorem endpoints and only the three standard axioms listed above.
The new source SHA-256 is
`5c8fe8cb3f38d2f58c21d891958dfe60d0b4d516c0b55dfb1c46cc1362779e57`.
The complete local receipt is produced at the output directory above; no
unverified theorem is substituted for the source-matched supporting statement.
