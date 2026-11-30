import Conjectures.SmallQuasiKernel.Basic

/-!
# Independent-set lifting and the source boundary

These are supporting reductions for the open target, not a proof of the
half-size bound. In particular, a source-free graph can have residual sources.
-/

namespace SmallQuasiKernel

universe u

variable {V : Type u} {G : Digraph V} {I Q : Set V}

/-- Keep residual vertices and those vertices of `I` not reached from `Q` in one arc. -/
def lift (G : Digraph V) (I Q : Set V) : Set V :=
  Q ∪ (I \ outNeighbors G Q)

theorem lift_independent (hI : Independent G I) (hQ : Independent G Q)
    (hQR : Q ⊆ residual G I) : Independent G (lift G I Q) := by
  intro x hx y hy hxy
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact hQ x hx y hy hxy
  · exact hy.2 ⟨x, hx, hxy⟩
  · exact hQR hy (Or.inr ⟨x, hx.1, hxy⟩)
  · exact hI x hx.1 y hy.1 hxy

theorem lift_reaches_closedOutNeighbors {v : V} (hv : v ∈ closedOutNeighbors G I) :
    Reaches₂ G (lift G I Q) v := by
  classical
  rcases hv with hv | ⟨i, hi, hiv⟩
  · by_cases hvQ : v ∈ outNeighbors G Q
    · obtain ⟨q, hq, hqv⟩ := hvQ
      exact ⟨q, Or.inl hq, Or.inr (Or.inl hqv)⟩
    · exact ⟨v, Or.inr ⟨hv, hvQ⟩, Or.inl rfl⟩
  · by_cases hiQ : i ∈ outNeighbors G Q
    · obtain ⟨q, hq, hqi⟩ := hiQ
      exact ⟨q, Or.inl hq, Or.inr (Or.inr ⟨i, hqi, hiv⟩)⟩
    · exact ⟨i, Or.inr ⟨hi, hiQ⟩, Or.inr (Or.inl hiv)⟩

/-- This version only requires ambient two-step coverage of the residual. -/
theorem lift_isQuasiKernel (hI : Independent G I) (hQ : Independent G Q)
    (hQR : Q ⊆ residual G I)
    (hreach : ∀ v ∈ residual G I, Reaches₂ G Q v) :
    IsQuasiKernel G (lift G I Q) := by
  classical
  refine ⟨lift_independent hI hQ hQR, ?_⟩
  intro v
  by_cases hv : v ∈ closedOutNeighbors G I
  · exact lift_reaches_closedOutNeighbors hv
  · exact reaches₂_mono Set.subset_union_left (hreach v hv)

/-- A quasi-kernel of the actual induced residual lifts in the ambient graph. -/
theorem lift_induced_isQuasiKernel (hI : Independent G I)
    {Q' : Set (residual G I)} (hQ' : IsQuasiKernel (induce G (residual G I)) Q') :
    IsQuasiKernel G (lift G I (Subtype.val '' Q')) := by
  apply lift_isQuasiKernel hI (independent_image_induce hQ'.1)
  · rintro v ⟨q, _, rfl⟩
    exact q.2
  · intro v hv
    exact reaches₂_image_induce (hQ'.2 ⟨v, hv⟩)

theorem lift_ncard [Finite V] (hQR : Q ⊆ residual G I) :
    (lift G I Q).ncard = Q.ncard + (I \ outNeighbors G Q).ncard := by
  refine Set.ncard_union_eq ?_ (Set.toFinite _) (Set.toFinite _)
  apply Set.disjoint_left.mpr
  intro v hvQ hvI
  exact hQR hvQ (Or.inl hvI.1)

/-- The exact cardinal budget needed by this lifting rule. -/
theorem hasSmallQuasiKernel_of_lift_budget [Finite V]
    (hI : Independent G I) (hQ : Independent G Q) (hQR : Q ⊆ residual G I)
    (hreach : ∀ v ∈ residual G I, Reaches₂ G Q v)
    (hbudget : 2 * (Q.ncard + (I \ outNeighbors G Q).ncard) ≤ Nat.card V) :
    HasSmallQuasiKernel G := by
  refine ⟨lift G I Q, lift_isQuasiKernel hI hQ hQR hreach, ?_⟩
  rwa [lift_ncard hQR]

/-- Neither of these two half-budget hypotheses is asserted to hold in general. -/
theorem hasSmallQuasiKernel_of_balanced_lift [Finite V]
    (hI : Independent G I) (hQ : Independent G Q) (hQR : Q ⊆ residual G I)
    (hreach : ∀ v ∈ residual G I, Reaches₂ G Q v)
    (hresidual : 2 * Q.ncard ≤ (residual G I).ncard)
    (hdeleted : 2 * (I \ outNeighbors G Q).ncard ≤ (closedOutNeighbors G I).ncard) :
    HasSmallQuasiKernel G := by
  apply hasSmallQuasiKernel_of_lift_budget hI hQ hQR hreach
  rw [Nat.mul_add]
  exact (Nat.add_le_add hresidual hdeleted).trans_eq
    (Set.ncard_compl_add_ncard (closedOutNeighbors G I))

theorem lift_sources_eq (G : Digraph V) (Q : Set V) :
    lift G (sources G) Q = Q ∪ sources G := by
  apply congrArg (Q ∪ ·)
  apply Set.Subset.antisymm Set.sdiff_subset
  intro v hv
  refine ⟨hv, ?_⟩
  rintro ⟨q, _, hqv⟩
  exact hv q hqv

/-- Sources can be included unconditionally before recursing. -/
theorem sources_union_induced_isQuasiKernel
    {Q' : Set (residual G (sources G))}
    (hQ' : IsQuasiKernel (induce G (residual G (sources G))) Q') :
    IsQuasiKernel G (sources G ∪ Subtype.val '' Q') := by
  have h := lift_induced_isQuasiKernel (independent_sources G) hQ'
  rwa [lift_sources_eq, Set.union_comm] at h

/-- New residual sources receive all their old predecessors from the deleted layer. -/
theorem residual_source_predecessors {v : residual G I}
    (hv : v ∈ sources (induce G (residual G I))) :
    ∀ u, G.Adj u v.1 → u ∈ outNeighbors G I := by
  classical
  intro u huv
  have hu : u ∉ residual G I := by
    intro hu
    exact hv ⟨u, hu⟩ huv
  have hclosed : u ∈ closedOutNeighbors G I := by
    by_contra h
    exact hu h
  rcases hclosed with huI | huOut
  · exact (v.2 (Or.inr ⟨u, huI, huv⟩)).elim
  · exact huOut

/-- Every residual source in a source-free graph has a predecessor in the deleted out-neighborhood. -/
theorem residual_source_has_deleted_predecessor (hG : SourceFree G)
    {v : residual G I} (hv : v ∈ sources (induce G (residual G I))) :
    ∃ u ∈ outNeighbors G I, G.Adj u v.1 := by
  obtain ⟨u, huv⟩ := hG v.1
  exact ⟨u, residual_source_predecessors hv u huv, huv⟩

end SmallQuasiKernel
