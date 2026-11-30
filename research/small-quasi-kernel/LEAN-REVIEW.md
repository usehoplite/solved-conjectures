# Independent Lean support audit

## Verdict and target

**Accepted as support only; the full conjecture is not proved.** Independent
review on 30 November 2026 found no semantic mismatch or proof defect in
[candidate 766e4bbd](https://github.com/usehoplite/solved-conjectures/commit/766e4bbdcb9ff85c70ba7c84d3d64cf5cc6c6cd2).
Only the four files under `lean/Conjectures/SmallQuasiKernel/` are covered.
Verification used a clean detached worktree at that exact revision; the
reviewer's original branch was preserved. This note is the reviewer's only
repository addition. No proof, dependency, verifier, index, root registration,
PR, or solved label was changed.

The exact target is every finite loopless digraph with positive indegree at
every vertex, including digons and the empty graph: an independent set must
reach every vertex **from that set** in at most two arcs and have twice its
cardinality at most the vertex count.

## Semantic findings

- **Basic:** Mathlib's digraph is an arbitrary directed relation. Explicit
  looplessness excludes loops; no antisymmetry assumption excludes digons.
  Source-freeness means incoming, not outgoing, arcs. Independence quantifies
  over all ordered pairs of members and excludes both directions. Reachability
  permits zero, one, or two outward arcs, with an ambient intermediate vertex.
  The conjecture quantifies over all finite types in an arbitrary universe,
  without a nonempty or decidability premise. Its bound is exactly
  `2 * Q.ncard ≤ Nat.card V`. The empty-type case is separately proved.
  `HasSmallQuasiKernel` does not itself require finiteness, but the conjecture
  and every cardinal budget theorem explicitly do; the empty-type theorem
  handles its necessarily finite case directly.
- **Lifting:** the residual is the complement of the closed out-neighborhood
  of an independent set I. The induced graph has exactly the ambient arcs
  between residual vertices. Induced two-step coverage transports to ambient
  coverage, not conversely. The general lifting theorem explicitly assumes
  ambient residual coverage; the induced version explicitly assumes a
  quasi-kernel of the actual induced residual. The lift retains residual Q
  and adds exactly the members of I not reached from Q in one arc. Both cross
  independence directions and all coverage cases check out.
- **Sources and existence:** sources must belong to every quasi-kernel.
  Source preprocessing proves a valid extension, not a smallness estimate.
  Every predecessor of a new residual source lies in the deleted open
  out-neighborhood; ambient source-freeness gives existence of a predecessor,
  not residual source-freeness. Classical finite existence descends strictly
  in cardinality, handles the empty case, and preserves looplessness. It
  proves no size bound. Chvátal–Lovász existence is supporting infrastructure,
  not a new resolution or a standalone formalization target.
- **Budget:** finite cardinal partitions and disjointness premises are correct.
  The signed deficit coerces all cardinalities to integers before subtraction,
  avoiding natural-number truncation. The natural inequality version is
  equivalent. The parity theorem correctly uses the floor of half the residual
  order and its remainder modulo two. It **assumes** residual Q satisfies that
  half-size bound and that I's size is at most its open out-neighborhood size,
  plus twice the number of cancelled pivots, plus the parity remainder. It
  also requires both independences, residual containment, and ambient
  two-step residual coverage. No source-free residual, suitable choice of I,
  or budget-satisfying Q is asserted to exist automatically.

## Reproducible verification

From the candidate repository root, with the committed dependencies installed:

```sh
python3 scripts/verify_lean_target.py --root Conjectures.SmallQuasiKernel.Budget --require SmallQuasiKernel.SmallQuasiKernelConjecture --require SmallQuasiKernel.lift_induced_isQuasiKernel --require SmallQuasiKernel.exists_quasiKernel --require SmallQuasiKernel.lift_deficit_identity --require SmallQuasiKernel.hasSmallQuasiKernel_of_parity_budget --out /tmp/sqk-review
```

The command exited **0** on 30 November 2026, from
`01:02:21.035026+00:00` to `01:03:21.984397+00:00`. Official Lean 4.35.0 was
installed through elan. All nine actual dependency checkouts matched the
manifest and had clean tracked files; Mathlib was at
`56a005855ea17e0b0958f73ec801ae140b0a1679`. No pin was changed.

All four project sources were freshly rebuilt with
`-j1 -DwarningAsError=true`. The all-owned audit covered **48 owned/raw
declarations, including 35 theorems**, exactly four modules, zero private
declarations, and all five required endpoints. The actual union of transitive
axioms was exactly `propext`, `Classical.choice`, and `Quot.sound`. No support
source contains `sorry`, `admit`, custom axioms, `native_decide`, `unsafe`, or
`implemented_by`. The stock replay log individually names Basic, Lifting,
Existence, and Budget, then reports:

```text
PASS: the entire local import closure of Conjectures.SmallQuasiKernel.Budget completed the pinned kernel replay
```

All ten receipt input hashes were independently compared with the candidate's
Git blobs and current bytes after the run; all matched. Source SHA-256 values:

```text
Basic.lean     4d4987ca82d97d9a637987cfd3cb77d27775a4b31a83d7206bba913905180aa2
Lifting.lean   b94ea78ec7f5a1926c328cfa4f0d471bc34b604a52819f8a8b1275fff6f66245
Existence.lean 1bf2301846d3543bf51782c827212e41c650423b8b0be1d3be825ea168528633
Budget.lean    04d8711a277d2ba169596966726f07940a40aab90a5f2d678884d50ab2ab923b
```

Local receipt and log SHA-256 values, without workspace-specific paths:

```text
receipt.json 5353a3f5f8d6dbe8d6a245a572c3d3f80951f1fe5393b2a170a79becccf4d6cd
audit.log    eaf462fc7a5079b663528c753ce31dec333435e6043f665f43056d842a117151
replay.log   9c689e3123788301bd965d67bdc41ccd4c7803be780d7f56055541cbe47607ea
```

## Receipt limitations and remaining obligation

The audit classifies `SmallQuasiKernel.SmallQuasiKernelConjecture` as a
**definition**, not a theorem; the other four required endpoints are theorems.
The helper's `--require` checks declaration existence and audited ownership,
not whether a proposition has been proved. Passing it cannot establish the
full conjecture.

The all-owned audit checks complete serialized module inventories and every
owned declaration's transitive axioms. The unchanged replay helper stages
exactly the rebuilt project closure. Inspection of the installed stock checker
confirms it replays each module's declarations against its imported
environment: this is not an independent external kernel or a fresh replay of
all Mathlib. The full repository gate and hosted CI were not run or claimed.

A general argument supplying small quasi-kernels, or choices meeting sufficient
lifting budgets, remains missing. Classical existence does not discharge it.
This receipt accepts the supporting package only and leaves the full
conjecture open.
