# Crown selection: Lean support receipt

**Support only, not a solution of the Small Quasi-kernel conjecture.**
This is a source-matched formalization of an existing selection lemma needed
by the ongoing crown argument. It is not a new mathematical discovery,
a weighted coverage theorem, or an assumption of weighted coverage.

## Primary source and exact scope

Jiangdong Ai, Gregory Gutin, Xiangzhou Liu, and Xianhao Meng,
*Small and large quasi-kernels: a weighted transfer theorem*,
[arXiv:2610.23487v1, Lemma 2.1](https://arxiv.org/html/2610.23487v1).
The exact lemma and complete proof were read from the primary version.
The source uses outward reachability and an external open neighborhood.

[CrownSelection.lean](../../lean/Conjectures/SmallQuasiKernel/CrownSelection.lean)
imports only the unchanged
[Basic.lean](../../lean/Conjectures/SmallQuasiKernel/Basic.lean) and Mathlib's
finite-order minimum theorem. It introduces the namespace
`SmallQuasiKernel.CrownSelection` and the following hypotheses:

- `Partition G H C I`: the three sets cover all vertices and are pairwise
  disjoint; `I` is independent and anticomplete to `H` in both directions.
- `K` is a complete outward quasi-kernel, with zero/one/two-step reachability.
- `X` lies in `K ∩ I`, and `phi : X → C` is injective, with an arc from
  each vertex to its image.
- The vertex type is finite. No nonemptiness or source-free condition is used.

The main endpoint `exists_selection` produces a subset `R` of `K` retaining
`(K \ I) ∪ X`, preserving its open neighborhood and the intersection of its
closed neighborhood with `C`, and satisfying

```math
|R|\le |K\cap H|+|C\cap N_D^+[K]|.
```

With `missed G R` defined as exactly those vertices not reached from `R` in
at most two outward arcs, the same endpoint proves that this missed set lies
in `K ∩ I`, and its union with `R` is a subset of `K` and a complete
independent quasi-kernel. The size bound is on `R`, not on this completed union.
No half-size bound for the completed union is asserted.

The inherited `outNeighbors` records all arc endpoints rather than explicitly
subtracting the selection. Because `K` is independent and `R` is a subset of
`K`, neither neighborhood contains a selected vertex. Thus these neighborhoods
are exactly the source's external open neighborhoods; no change of convention
or replacement of open by closed coverage occurs.

## Proof implementation

`exists_thinning` chooses an inclusion-minimal `R` between the forced set and
`K`, subject to exact equality of open neighborhoods. This is equivalent to
choosing the source's minimal additional set `J`. Removing any retained vertex
outside the forced set must lose an out-neighbor; otherwise minimality would
force that removed vertex to remain. This proves a private-neighbor witness,
not an extra premise added to the final theorem.

`neighbor_in_C` places these witnesses in `C` using independence of `I` and
anticompleteness with `H`. `exists_retained_matching` combines the given
matching on `X` with private witnesses for all remaining retained vertices of
`I`. Injectivity follows from the original injection in the first case and
private-neighbor exclusion whenever either vertex is not in `X`.

`matching_card_bound` injects `R` into the union of `K ∩ H` and the `C` part of
the closed neighborhood of `K`: retained `I` vertices map to their matching
neighbors, while the others map to themselves. The mixed collision cases are
excluded by independence of `K`. The cardinality of this union is at most the
sum displayed above. This packages the source's three disjoint contributions
without relying on an informal cardinal accounting step.

`reaches_outside` proves that equal first-step neighborhoods preserve all
old two-step paths to targets outside `K`. `missed_subset` then uses retention
of `K \ I` to confine failures to `K ∩ I`. `completion` adds exactly those
failures, preserves independence as a subset of `K`, and restores completeness.
The final endpoint combines all these conclusions, including exact equality of
the `C`-restricted closed neighborhoods.

## Boundary cases and limits

All declarations are universe-polymorphic. Empty vertex types, empty parts,
empty matching domains, and digons are permitted. No division or positive
cardinality assumption occurs. Although the source assumes looplessness, the
formal proof does not need it separately: the given independent sets already
exclude loops on selected vertices, and all remaining arguments use only the
stated arcs and finite sets. The result therefore includes the exact finite
loopless statement as a special case.

The original full conjecture remains the unchanged proposition in `Basic`.
Neither the weighted transfer theorem nor any universal weighted closed or
sharp coverage assertion is imported, assumed, or proved. No root imports,
indexes, existing proof modules, dependency pins, or status labels are changed.

## Reproduction

From the repository root, with the unchanged pinned Lean and Mathlib versions:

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
  --out /tmp/sqk-crown-selection-verification
```

The exact-closure gate rebuilds with warnings as errors, audits every owned
declaration and each actual required theorem endpoint, and replays the local
import closure with the pinned stock kernel. Only `propext`, `Classical.choice`,
and `Quot.sound` are permitted transitive axioms. This is not a full-repository
build or a hosted CI claim. Independent source and Lean review is a separate
handoff, not implied by the author's executable checks.

## Recorded result

The exact-closure gate passed at `2026-11-30T05:44:39.765905+00:00`.
All compile, audit, and stock-kernel replay commands exited zero. The closure
contains **43 owned declarations, including 24 theorems**, across
two project modules, with eight required theorem endpoints. The audit permits
only the three standard axioms listed above. The source SHA-256 is
`86a5a17b861346451332d4ca60f2d1bcfb81e03a5ad8518cab914b3b9e3e1b8e`.
The complete machine-readable receipt is generated as `receipt.json` in the
reproduction command's output directory. No full-repository verification or
publication is claimed.
