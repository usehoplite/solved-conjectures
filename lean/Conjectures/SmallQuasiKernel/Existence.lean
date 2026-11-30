import Conjectures.SmallQuasiKernel.Lifting

/-!
# Finite quasi-kernel existence

The classical Chvátal–Lovász existence theorem is used here only as supporting
infrastructure. It gives no half-size estimate and is not a new resolution.
-/

namespace SmallQuasiKernel

universe u

variable {V : Type u}

theorem residual_ncard_lt [Finite V] (G : Digraph V) {I : Set V} (hI : I.Nonempty) :
    (residual G I).ncard < Nat.card V := by
  apply Set.ncard_lt_card
  intro h
  obtain ⟨v, hv⟩ := hI
  have hvr : v ∈ residual G I := h.symm ▸ Set.mem_univ v
  exact hvr (Or.inl hv)

/-- Every finite loopless digraph has an outward quasi-kernel; no size bound is claimed. -/
theorem exists_quasiKernel {V : Type u} [Finite V] (G : Digraph V) (hG : Loopless G) :
    ∃ Q : Set V, IsQuasiKernel G Q := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h =>
    let _ := h
    exact ⟨∅, isQuasiKernel_empty G⟩
  | inr h =>
    let _ := h
    let v : V := Classical.arbitrary V
    obtain ⟨Q, hQ⟩ := exists_quasiKernel (induce G (residual G {v}))
      (loopless_induce hG (residual G {v}))
    exact ⟨lift G {v} (Subtype.val '' Q),
      lift_induced_isQuasiKernel (independent_singleton hG v) hQ⟩
termination_by Nat.card V
decreasing_by
  exact residual_ncard_lt G (Set.singleton_nonempty v)

end SmallQuasiKernel
