import Conjectures.SmallQuasiKernel.Basic
import Mathlib.Order.Preorder.Finite

/-! Neighborhood-preserving selection (Ai–Gutin–Liu–Meng, Lemma 2.1).
This is support only, with no small-quasi-kernel or weighted-coverage conclusion.
-/
namespace SmallQuasiKernel
namespace CrownSelection

universe u
variable {V : Type u} {G : Digraph V} {H C I K X F R : Set V}

structure Partition (G : Digraph V) (H C I : Set V) : Prop where
  cover : ∀ v, v ∈ H ∨ v ∈ C ∨ v ∈ I
  disjointHC : Disjoint H C
  disjointHI : Disjoint H I
  disjointCI : Disjoint C I
  independentI : Independent G I
  anticomplete : ∀ i ∈ I, ∀ h ∈ H, ¬G.Adj i h ∧ ¬G.Adj h i

/-- Inclusion-minimal thinning above a forced set supplies private witnesses. -/
theorem exists_thinning [Finite V] (hFK : F ⊆ K) :
    ∃ R, F ⊆ R ∧ R ⊆ K ∧ outNeighbors G R = outNeighbors G K ∧
      ∀ j ∈ R \ F, ∃ c, G.Adj j c ∧ c ∉ outNeighbors G (R \ {j}) := by
  classical
  let A : Set (Set V) := {R | F ⊆ R ∧ R ⊆ K ∧ outNeighbors G R = outNeighbors G K}
  obtain ⟨R, hR, hmin⟩ := (Set.toFinite A).exists_minimal
    (show A.Nonempty from ⟨K, hFK, Set.Subset.rfl, rfl⟩)
  refine ⟨R, hR.1, hR.2.1, hR.2.2, ?_⟩
  intro j hj
  by_contra hn
  push Not at hn
  have he : outNeighbors G (R \ {j}) = outNeighbors G K := by
    rw [← hR.2.2]
    apply Set.Subset.antisymm
    · rintro c ⟨r, hr, hrc⟩
      exact ⟨r, hr.1, hrc⟩
    · rintro c ⟨r, hr, hrc⟩
      by_cases hrj : r = j
      · exact hn c (hrj ▸ hrc)
      · exact ⟨r, ⟨hr, hrj⟩, hrc⟩
  have hFR : F ⊆ R \ {j} := by
    intro v hv
    exact ⟨hR.1 hv, fun heq => hj.2 (heq ▸ hv)⟩
  have hsub : R ⊆ R \ {j} := hmin ⟨hFR, Set.sdiff_subset.trans hR.2.1, he⟩
    Set.sdiff_subset
  exact (hsub hj.1).2 rfl

theorem neighbor_in_C (hp : Partition G H C I) {i c : V}
    (hi : i ∈ I) (hic : G.Adj i c) : c ∈ C := by
  rcases hp.cover c with hc | hc | hc
  · exact ((hp.anticomplete i hi c hc).1 hic).elim
  · exact hc
  · exact (hp.independentI i hi c hc hic).elim

/-- Forced matching edges and private witnesses combine into a matching on the retained I-part. -/
theorem exists_retained_matching (hp : Partition G H C I)
    (phi : X → C) (hinj : Function.Injective phi)
    (hedge : ∀ x, G.Adj x.val (phi x).val)
    (hprivate : ∀ j ∈ R \ ((K \ I) ∪ X),
      ∃ c, G.Adj j c ∧ c ∉ outNeighbors G (R \ {j})) :
    ∃ psi : ↥(R ∩ I) → C, Function.Injective psi ∧
      ∀ x, G.Adj x.val (psi x).val := by
  classical
  have hw : ∀ a : ↥(R ∩ I), ∃ c : C, G.Adj a.val c.val ∧
      (∀ ha : a.val ∈ X, c = phi ⟨a.val, ha⟩) ∧
      (a.val ∉ X → c.val ∉ outNeighbors G (R \ {a.val})) := by
    intro a
    by_cases ha : a.val ∈ X
    · exact ⟨phi ⟨a.val, ha⟩, hedge ⟨a.val, ha⟩, (fun _ => rfl), fun hn => (hn ha).elim⟩
    · have hnot : a.val ∉ (K \ I) ∪ X := by
        rintro (h | h)
        · exact h.2 a.property.2
        · exact ha h
      obtain ⟨c, hac, hc⟩ := hprivate a.val ⟨a.property.1, hnot⟩
      exact ⟨⟨c, neighbor_in_C hp a.property.2 hac⟩, hac,
        (fun h => (ha h).elim), fun _ => hc⟩
  choose psi hpsi using hw
  refine ⟨psi, ?_, fun a => (hpsi a).1⟩
  intro a b hab
  by_cases ha : a.val ∈ X
  · by_cases hb : b.val ∈ X
    · have he : phi ⟨a.val, ha⟩ = phi ⟨b.val, hb⟩ :=
        (hpsi a).2.1 ha ▸ (hpsi b).2.1 hb ▸ hab
      exact Subtype.ext (congrArg (fun x : X => x.val) (hinj he))
    · by_contra hne
      apply (hpsi b).2.2 hb
      refine ⟨a.val, ⟨a.property.1, ?_⟩, ?_⟩
      · exact fun h => hne (Subtype.ext h)
      · exact congrArg Subtype.val hab ▸ (hpsi a).1
  · by_contra hne
    apply (hpsi a).2.2 ha
    refine ⟨b.val, ⟨b.property.1, ?_⟩, ?_⟩
    · exact fun h => hne (Subtype.ext h.symm)
    · exact congrArg Subtype.val hab.symm ▸ (hpsi b).1

/-- Charge retained I-vertices to their matching neighbors, and other vertices to themselves. -/
theorem matching_card_bound [Finite V] (hp : Partition G H C I)
    (hK : Independent G K) (hRK : R ⊆ K)
    (psi : ↥(R ∩ I) → C) (hinj : Function.Injective psi)
    (hedge : ∀ x, G.Adj x.val (psi x).val) :
    R.ncard ≤ (K ∩ H).ncard + (C ∩ closedOutNeighbors G K).ncard := by
  classical
  let T := (K ∩ H) ∪ (C ∩ closedOutNeighbors G K)
  let f : R → T := fun r => if hi : r.val ∈ I then
      ⟨(psi ⟨r.val, r.property, hi⟩).val, Or.inr
        ⟨(psi ⟨r.val, r.property, hi⟩).property,
          Or.inr ⟨r.val, hRK r.property, hedge ⟨r.val, r.property, hi⟩⟩⟩⟩
    else ⟨r.val, by
      rcases hp.cover r.val with hh | hc | hi'
      · exact Or.inl ⟨hRK r.property, hh⟩
      · exact Or.inr ⟨hc, Or.inl (hRK r.property)⟩
      · exact (hi hi').elim⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hv := congrArg Subtype.val hab
    by_cases ha : a.val ∈ I <;> by_cases hb : b.val ∈ I
    · simp only [f, dite_eq_left ha, dite_eq_left hb] at hv
      exact Subtype.ext (congrArg (fun x : ↥(R ∩ I) => x.val) (hinj (Subtype.ext hv)))
    · simp only [f, dite_eq_left ha, dite_eq_right hb] at hv
      exact (hK a.val (hRK a.property) b.val (hRK b.property) (hv ▸ hedge ⟨a.val, a.property, ha⟩)).elim
    · simp only [f, dite_eq_right ha, dite_eq_left hb] at hv
      exact (hK b.val (hRK b.property) a.val (hRK a.property) (hv.symm ▸ hedge ⟨b.val, b.property, hb⟩)).elim
    · simp only [f, dite_eq_right ha, dite_eq_right hb] at hv
      exact Subtype.ext hv
  have hcard : R.ncard ≤ T.ncard := Nat.card_le_card_of_injective f hf
  exact hcard.trans (Set.ncard_union_le _ _)

/-- Equal first-step neighborhoods preserve two-step coverage outside the old selection. -/
theorem reaches_outside (hK : IsQuasiKernel G K)
    (he : outNeighbors G R = outNeighbors G K) {v : V} (hv : v ∉ K) :
    Reaches₂ G R v := by
  obtain ⟨k, hk, hp⟩ := hK.2 v
  rcases hp with rfl | hkv | ⟨m, hkm, hmv⟩
  · exact (hv hk).elim
  · obtain ⟨r, hr, hrv⟩ := he.symm ▸ (show v ∈ outNeighbors G K from ⟨k, hk, hkv⟩)
    exact ⟨r, hr, Or.inr (Or.inl hrv)⟩
  · obtain ⟨r, hr, hrm⟩ := he.symm ▸ (show m ∈ outNeighbors G K from ⟨k, hk, hkm⟩)
    exact ⟨r, hr, Or.inr (Or.inr ⟨m, hrm, hmv⟩)⟩

def missed (G : Digraph V) (R : Set V) : Set V := {v | ¬Reaches₂ G R v}

theorem missed_subset (hK : IsQuasiKernel G K) (hretain : K \ I ⊆ R)
    (he : outNeighbors G R = outNeighbors G K) : missed G R ⊆ K ∩ I := by
  classical
  intro v hv
  have hvK : v ∈ K := by
    by_contra hn
    exact hv (reaches_outside hK he hn)
  refine ⟨hvK, ?_⟩
  by_contra hvI
  exact hv ⟨v, hretain ⟨hvK, hvI⟩, Or.inl rfl⟩

theorem completion (hK : IsQuasiKernel G K) (hRK : R ⊆ K)
    (hretain : K \ I ⊆ R) (he : outNeighbors G R = outNeighbors G K) :
    R ∪ missed G R ⊆ K ∧ IsQuasiKernel G (R ∪ missed G R) := by
  classical
  have hsub : R ∪ missed G R ⊆ K :=
    Set.union_subset hRK ((missed_subset hK hretain he).trans Set.inter_subset_left)
  refine ⟨hsub, (fun x hx y hy => hK.1 x (hsub hx) y (hsub hy)), ?_⟩
  intro v
  by_cases hv : Reaches₂ G R v
  · exact reaches₂_mono Set.subset_union_left hv
  · exact ⟨v, Or.inr hv, Or.inl rfl⟩

/-- Ai–Gutin–Liu–Meng Lemma 2.1: selection, exact neighborhoods, size bound, and completion. -/
theorem exists_selection [Finite V] (hp : Partition G H C I)
    (hK : IsQuasiKernel G K) (hX : X ⊆ K ∩ I)
    (phi : X → C) (hinj : Function.Injective phi)
    (hedge : ∀ x, G.Adj x.val (phi x).val) :
    ∃ R, R ⊆ K ∧ (K \ I) ∪ X ⊆ R ∧
      outNeighbors G R = outNeighbors G K ∧
      C ∩ closedOutNeighbors G R = C ∩ closedOutNeighbors G K ∧
      R.ncard ≤ (K ∩ H).ncard + (C ∩ closedOutNeighbors G K).ncard ∧
      missed G R ⊆ K ∩ I ∧ R ∪ missed G R ⊆ K ∧
      IsQuasiKernel G (R ∪ missed G R) := by
  classical
  have hFK : (K \ I) ∪ X ⊆ K :=
    Set.union_subset Set.sdiff_subset (hX.trans Set.inter_subset_left)
  obtain ⟨R, hFR, hRK, he, hprivate⟩ := exists_thinning (G := G) hFK
  have hretain : K \ I ⊆ R := Set.subset_union_left.trans hFR
  obtain ⟨psi, hpsi, hpsiEdge⟩ := exists_retained_matching hp phi hinj hedge hprivate
  refine ⟨R, hRK, hFR, he, ?_, matching_card_bound hp hK.1 hRK psi hpsi hpsiEdge,
    missed_subset hK hretain he, completion hK hRK hretain he⟩
  apply Set.Subset.antisymm
  · rintro v ⟨hc, hv | hv⟩
    · exact ⟨hc, Or.inl (hRK hv)⟩
    · exact ⟨hc, Or.inr (he ▸ hv)⟩
  · rintro v ⟨hc, hv | hv⟩
    · exact ⟨hc, Or.inl (hretain ⟨hv, fun hi => Set.disjoint_left.mp hp.disjointCI hc hi⟩)⟩
    · exact ⟨hc, Or.inr (he.symm ▸ hv)⟩

end CrownSelection
end SmallQuasiKernel
