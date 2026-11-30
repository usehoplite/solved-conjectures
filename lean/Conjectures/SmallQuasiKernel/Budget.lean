import Conjectures.SmallQuasiKernel.Existence

/-!
# Exact lifting budget

The deficit identity and its parity-aware consequence identify the missing
quantitative obligation. They do not assert that an appropriate residual
quasi-kernel or initial independent set always exists.
-/

namespace SmallQuasiKernel

universe u

variable {V : Type u} {G : Digraph V} {I Q : Set V}

theorem independent_disjoint_outNeighbors (hI : Independent G I) :
    Disjoint I (outNeighbors G I) := by
  apply Set.disjoint_left.mpr
  rintro v hv ⟨i, hi, hiv⟩
  exact hI i hi v hv hiv

theorem residual_ncard_partition [Finite V] (hI : Independent G I) :
    (residual G I).ncard + I.ncard + (outNeighbors G I).ncard = Nat.card V := by
  have hclosed : (closedOutNeighbors G I).ncard =
      I.ncard + (outNeighbors G I).ncard :=
    Set.ncard_union_eq (independent_disjoint_outNeighbors hI)
  have hpartition := Set.ncard_compl_add_ncard (closedOutNeighbors G I)
  change (residual G I).ncard + (closedOutNeighbors G I).ncard = Nat.card V
    at hpartition
  omega

theorem lift_ncard_add_cancelled [Finite V] (hQR : Q ⊆ residual G I) :
    (lift G I Q).ncard + (I ∩ outNeighbors G Q).ncard = Q.ncard + I.ncard := by
  have hsplit := Set.ncard_inter_add_ncard_sdiff_eq_ncard I (outNeighbors G Q)
  rw [lift_ncard hQR]
  omega

/-- Signed deficit: residual deficit plus initial cost, minus twice the cancelled pivots. -/
theorem lift_deficit_identity [Finite V] (hI : Independent G I)
    (hQR : Q ⊆ residual G I) :
    (2 : ℤ) * (lift G I Q).ncard - Nat.card V =
      (2 : ℤ) * Q.ncard - (residual G I).ncard + I.ncard -
        (outNeighbors G I).ncard - 2 * (I ∩ outNeighbors G Q).ncard := by
  have hpartition := residual_ncard_partition hI
  have hlift := lift_ncard_add_cancelled hQR
  omega

/-- An exact natural-number version of the signed deficit test. -/
theorem lift_small_iff [Finite V] (hI : Independent G I)
    (hQR : Q ⊆ residual G I) :
    2 * (lift G I Q).ncard ≤ Nat.card V ↔
      2 * Q.ncard + I.ncard ≤ (residual G I).ncard +
        (outNeighbors G I).ncard + 2 * (I ∩ outNeighbors G Q).ncard := by
  have hpartition := residual_ncard_partition hI
  have hlift := lift_ncard_add_cancelled hQR
  omega

/-- Odd residual order contributes one unit of slack to the lifting budget. -/
theorem hasSmallQuasiKernel_of_parity_budget [Finite V]
    (hI : Independent G I) (hQ : Independent G Q) (hQR : Q ⊆ residual G I)
    (hreach : ∀ v ∈ residual G I, Reaches₂ G Q v)
    (hresidual : Q.ncard ≤ (residual G I).ncard / 2)
    (hbudget : I.ncard ≤ (outNeighbors G I).ncard +
      2 * (I ∩ outNeighbors G Q).ncard + (residual G I).ncard % 2) :
    HasSmallQuasiKernel G := by
  refine ⟨lift G I Q, lift_isQuasiKernel hI hQ hQR hreach, ?_⟩
  apply (lift_small_iff hI hQR).mpr
  omega

end SmallQuasiKernel
