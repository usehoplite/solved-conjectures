# Incoming-uniform contraction: Lean support receipt

**Support only. The full Small Quasi-kernel conjecture and universal weighted
sharp half-coverage remain open in this development.** This formalizes the
reviewed conditional contraction, not existence of a reducible set or a new
standalone resolution.

## Source match

The mathematical source is `IN-UNIFORM-CONTRACTION.md` at commit
`c75344cd85dc57f34fe34f65f88747d3399cd207` on `hoplite/delphoi-f17c066a`,
reviewed in `IN-UNIFORM-CONTRACTION-REVIEW.md` at
`45b3f615d93f81a2ee31e2337d65813e3fd25f62` on `hoplite/parion-d0b8d225`.
Both exact committed texts were read. This checkpoint changes only this receipt
and [Contraction.lean](../../lean/Conjectures/SmallQuasiKernel/Contraction.lean).
The unchanged [Basic.lean](../../lean/Conjectures/SmallQuasiKernel/Basic.lean)
supplies the outward graph, independence, induced graph, and complete
zero/one/two-step quasi-kernel definitions.

The namespace is `SmallQuasiKernel.Contraction`. A quotient vertex is an
`Option` of an outside subtype: `none` is the contracted vertex and `some x`
is an outside vertex. `IncomingUniform` says an outside arc to one member of
the designated set implies arcs to every member. For a nonempty designated
set this is precisely the source's all-or-none condition. Outgoing adjacency
from the designated set is unrestricted.

The quotient `graph` retains outside arcs; its incoming contracted arcs mean
adjacency to every local vertex; its outgoing contracted arcs mean adjacency
from some member of the chosen local selection. It has no contracted loop.
`quotientWeight` assigns the sum of all local weights to the contracted vertex,
not merely the selected weight. Zero-weight vertices are retained.

## Actual theorem endpoints

- `graph_loopless`: an ambient loopless graph gives a loopless quotient.
- `lift_independent`: local and quotient independence give lift independence.
- `lift_reaches_outside` and `lift_reaches_inside`: explicit path lifting,
  separately from independence. The former replaces a contracted internal
  vertex by a witnessing local selected vertex; the latter uses local
  completeness when the contracted vertex is selected, and otherwise replaces
  the final incoming quotient arc by an arc to the requested local vertex.
- `lift_isQuasiKernel`: a complete local and complete quotient quasi-kernel
  lift to a complete ambient quasi-kernel.
- `score_eq_external`: the pointwise score is external out-neighbor weight
  plus half selected weight, even without independence.
- `quotientWeight_total` and `quotientWeight_nonnegative`: total weight is
  preserved and nonnegative weights remain nonnegative.
- `score_identity`: under incoming uniformity and quotient independence,
  the exact correction is the local sharp score minus half local total weight
  when the contracted vertex is selected, and zero otherwise.
- `sharp_lift`: if the local and quotient selections are complete quasi-kernels
  and both meet their sharp half bounds, the lift is complete and meets the
  ambient sharp half bound.

Writing the selections as $`Q_M`$ and $`Q_H`$, the checked identity is

```math
s_D(L(Q_H))=s_H(Q_H)+\mathbf{1}_{c\in Q_H}
\bigl(s_{D[M]}(Q_M)-w(M)/2\bigr).
```

The Lean indicator is expressed as an `if`: the correction above if the
contracted vertex is selected, and zero otherwise. Outside selection and
one-step coverage are unchanged. Inside, selected contraction contributes
exactly the local score; unselected contraction has either all local vertices
open-covered or none. The proof partitions the finite sum by the designated
set and its complement, rather than assuming the identity as a hypothesis.

## Scope and boundary cases

The combinatorial lift does not require finiteness. Weighted statements use
`Fintype` and arbitrary real weights: the identity and conditional inequality
actually do not require weight nonnegativity. They therefore apply in particular
to every finite graph with arbitrary nonnegative real weights, including zero
total weight. No normalization or division by total weight is used.

The proofs permit digons, singleton designated sets, and empty outside types.
The source assumes a nonempty proper designated set; the lift and accounting
lemmas hold without either restriction. For an empty designated set the defined
quotient has vacuous incoming contracted arcs and no outgoing contracted arcs;
this harmless extension is not asserted to be an order reduction. For the whole
vertex set the local solution is already the ambient solution. No universal
existence of a nontrivial designated set, strict order decrease, minimal
counterexample theorem, quotient strong connectivity, or induced-subgraph
realization is claimed by this module. Local and quotient sharp solutions remain
explicit hypotheses. The original full-conjecture proposition is unchanged.

## Reproduction

Use the unchanged pinned Lean toolchain and Mathlib manifest from the repository:

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SmallQuasiKernel.Contraction \
  --require SmallQuasiKernel.Contraction.graph_loopless \
  --require SmallQuasiKernel.Contraction.lift_independent \
  --require SmallQuasiKernel.Contraction.lift_reaches_outside \
  --require SmallQuasiKernel.Contraction.lift_reaches_inside \
  --require SmallQuasiKernel.Contraction.lift_isQuasiKernel \
  --require SmallQuasiKernel.Contraction.score_eq_external \
  --require SmallQuasiKernel.Contraction.quotientWeight_total \
  --require SmallQuasiKernel.Contraction.quotientWeight_nonnegative \
  --require SmallQuasiKernel.Contraction.score_identity \
  --require SmallQuasiKernel.Contraction.sharp_lift \
  --out /tmp/sqk-contraction-verification
```

This gate rebuilds the exact project closure with warnings as errors, audits
all owned declarations transitively, checks the actual named theorem endpoints,
and replays the closure using the stock kernel. The only permitted transitive
axioms are `propext`, `Classical.choice`, and `Quot.sound`. It is not a
full-repository verification. Root imports, indexes, pins, dependencies, and
previous proof modules are unchanged.

## Recorded result

The exact-closure gate passed at `2026-11-30T04:29:11.911587+00:00`.
All compile, audit, and stock-kernel replay commands exited zero. The closure
contains **61 owned declarations, including 37 theorems**, across two project
modules, with ten required theorem endpoints and only the three permitted
standard axioms. The source SHA-256 is
`123c0f1908daa9824836cd8c37005ad7ea99cdb65524e7afb3a18cacf0128f19`.
The full machine-readable receipt is generated as `receipt.json` in the
reproduction command's output directory. Markdown checks also pass; no
full-repository build or hosted CI result is claimed. Separate independent
Lean review remains a handoff, not a result asserted by this receipt.
