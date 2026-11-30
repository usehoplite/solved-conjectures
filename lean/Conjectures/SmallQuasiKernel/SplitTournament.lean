import Conjectures.SmallQuasiKernel.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Choose
import Mathlib.Tactic.ByContra

/-!
# One-way split tournament budget

The auxiliary satellite graph is adapted from the reversed proof of Theorem 12
of arXiv:2207.12157v1. Only its elementary half-bound consequence is used here.
-/

namespace SmallQuasiKernel
namespace SplitTournament

open Finset

variable {V : Type*}

/-- Finite semicomplete averaging, with a subtraction-free conclusion. -/
theorem semicomplete_average [Fintype V] [Nonempty V] (E : V → V → Prop) [DecidableRel E]
    (ht : ∀ x y, x ≠ y → E x y ∨ E y x) :
    ∃ x, Fintype.card V ≤ 2 * (univ.filter (E x)).card + 1 := by
  classical
  let d (x : V) := (univ.filter (E x)).card
  let e (x : V) := (univ.filter (fun y => E y x)).card
  have localBound (x : V) : Fintype.card V ≤ d x + e x + 1 := by
    have hsub : univ.erase x ⊆ (univ.filter (E x)) ∪
        (univ.filter (fun y => E y x)) := by
      intro y hy
      have hne : x ≠ y := (mem_erase.mp hy).1.symm
      rcases ht x y hne with h | h
      · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, h⟩))
      · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hcard := le_trans (card_le_card hsub) (card_union_le _ _)
    have he := card_erase_add_one (mem_univ x)
    change (univ.erase x).card ≤ d x + e x at hcard
    simpa using (show (univ : Finset V).card ≤ d x + e x + 1 by omega)
  have balance : ∑ x, d x = ∑ x, e x := by
    simp only [d, e, card_filter]
    exact sum_comm
  by_contra hn
  have hbad (x : V) : 2 * d x + 1 < Fintype.card V := by
    have := not_exists.mp hn x
    change ¬ Fintype.card V ≤ 2 * d x + 1 at this
    omega
  have hstrict : ∑ x, (2 * d x + 1) < ∑ x, (d x + e x + 1) := by
    apply sum_lt_sum_of_nonempty
    · exact univ_nonempty
    · intro x _
      exact lt_of_lt_of_le (hbad x) (localBound x)
  simp only [two_mul, sum_add_distrib] at hstrict
  omega

/-- A closed-neighborhood extension can be chosen to be a core king. -/
theorem promote [Fintype V] (E : V → V → Prop)
    (ht : ∀ x y, x ≠ y → E x y ∨ E y x) (p : V) :
    ∃ r, (∀ y, y = p ∨ E p y → y = r ∨ E r y) ∧
      ∀ y, r = y ∨ E r y ∨ ∃ x, E r x ∧ E x y := by
  classical
  let C (x : V) : Finset V := univ.filter (fun y => y = x ∨ E x y)
  let candidates := univ.filter (fun r => C p ⊆ C r)
  have hp : p ∈ candidates := by simp [candidates]
  obtain ⟨r, hr, hmax⟩ := candidates.exists_max_image (fun r => (C r).card) ⟨p, hp⟩
  have hpr : C p ⊆ C r := (mem_filter.mp hr).2
  refine ⟨r, ?_, ?_⟩
  · intro y hy
    exact (mem_filter.mp (hpr (mem_filter.mpr ⟨mem_univ _, hy⟩))).2
  · intro y
    by_contra hn
    have hyr : y ≠ r := by intro h; exact hn (Or.inl h.symm)
    have hnot : ¬ E r y := fun h => hn (Or.inr (Or.inl h))
    have hyC : ∀ z ∈ C r, E y z := by
      intro z hz
      have hz' := (mem_filter.mp hz).2
      rcases hz' with hzEq | hrz
      · subst z
        exact (ht y r hyr).resolve_right hnot
      · have hzy : ¬ E z y := fun h => hn (Or.inr (Or.inr ⟨z, hrz, h⟩))
        have hyz : y ≠ z := by intro h; subst z; exact hnot hrz
        exact (ht y z hyz).resolve_right hzy
    have hsub : C r ⊆ C y := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _, Or.inr (hyC z hz)⟩
    have hstrict : C r ⊂ C y := by
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨hsub, ?_⟩
      intro heq
      have : y ∈ C r := heq ▸ (by simp [C])
      rcases (mem_filter.mp this).2 with h | h
      · exact hyr h
      · exact hnot h
    have hycand : y ∈ candidates := mem_filter.mpr ⟨mem_univ _, hpr.trans hsub⟩
    have := hmax y hycand
    have := card_lt_card hstrict
    omega

/-- The explicit canonical witness needed when satellite arcs are restored. -/
theorem canonical [Finite V] [Nonempty V] (G : Digraph V) (M : Set V)
    (hl : Loopless G) (hs : SourceFree G)
    (tails : ∀ ⦃x y⦄, G.Adj x y → x ∈ M)
    (total : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj x y ∨ G.Adj y x) :
    ∃ r ∈ M,
      (∀ m ∈ M, r = m ∨ G.Adj r m ∨ ∃ x ∈ M, G.Adj r x ∧ G.Adj x m) ∧
      2 * (1 + Nat.card {v // v ∉ M ∧ ¬ Reaches₂ G {r} v}) ≤ Nat.card V := by
  classical
  let := Fintype.ofFinite V
  let := Fintype.ofFinite M
  let I := {v : V // v ∉ M}
  let := Fintype.ofFinite I
  have coreNonempty : Nonempty M := by
    obtain ⟨v⟩ := ‹Nonempty V›
    obtain ⟨p, hp⟩ := hs v
    exact ⟨⟨p, tails hp⟩⟩
  let := coreNonempty
  let E : M → M → Prop := fun x y => G.Adj x.val y.val
  have ht : ∀ x y : M, x ≠ y → E x y ∨ E y x := by
    intro x y hne
    exact total x x.property y y.property (fun h => hne (Subtype.ext h))
  have liftKing (r : M)
      (hk : ∀ y, r = y ∨ E r y ∨ ∃ x, E r x ∧ E x y) :
      ∀ m ∈ M, r.val = m ∨ G.Adj r.val m ∨
        ∃ x ∈ M, G.Adj r.val x ∧ G.Adj x m := by
    intro m hm
    rcases hk ⟨m, hm⟩ with h | h | ⟨x, hx, hy⟩
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨x.val, x.property, hx, hy⟩)
  by_cases hi : Nonempty I
  · let := hi
    have parents : ∀ x : I, ∃ p : M, G.Adj p.val x.val := by
      intro x
      obtain ⟨p, hp⟩ := hs x.val
      exact ⟨⟨p, tails hp⟩, hp⟩
    choose p hp using parents
    let A : I → I → Prop := fun x y => x ≠ y ∧ (p x = p y ∨ E (p x) (p y))
    have hA : ∀ x y, x ≠ y → A x y ∨ A y x := by
      intro x y hxy
      by_cases h : p x = p y
      · exact Or.inl ⟨hxy, Or.inl h⟩
      · rcases ht (p x) (p y) h with h | h
        · exact Or.inl ⟨hxy, Or.inr h⟩
        · exact Or.inr ⟨hxy.symm, Or.inr h⟩
    obtain ⟨x, hx⟩ := semicomplete_average A hA
    obtain ⟨r, hr, hk⟩ := promote E ht (p x)
    let good : Finset I := insert x (univ.filter (A x))
    let bad : Finset I := univ.filter (fun y => ¬ Reaches₂ G {r.val} y.val)
    have reaches (y : I) (hy : y ∈ good) : Reaches₂ G {r.val} y.val := by
      have hparent : p y = p x ∨ E (p x) (p y) := by
        rcases mem_insert.mp hy with rfl | hy
        · exact Or.inl rfl
        · rcases (mem_filter.mp hy).2.2 with h | h
          · exact Or.inl h.symm
          · exact Or.inr h
      rcases hr (p y) hparent with heq | hedge
      · exact ⟨r.val, by simp, Or.inr (Or.inl (heq ▸ hp y))⟩
      · exact ⟨r.val, by simp, Or.inr (Or.inr ⟨(p y).val, hedge, hp y⟩)⟩
    have hd : Disjoint bad good := by
      apply disjoint_left.mpr
      intro y hy hyg
      exact (mem_filter.mp hy).2 (reaches y hyg)
    have hg : good.card = (univ.filter (A x)).card + 1 := by
      apply card_insert_of_notMem
      simp [A]
    have hcount : bad.card + (univ.filter (A x)).card + 1 ≤ Fintype.card I := by
      have hle := card_le_card (subset_univ (bad ∪ good))
      rw [card_union_of_disjoint hd, hg] at hle
      simpa only [card_univ, Nat.add_assoc] using hle
    have badCard : Nat.card {v // v ∉ M ∧ ¬ Reaches₂ G {r.val} v} = bad.card := by
      rw [Nat.card_eq_fintype_card]
      let equiv : {v // v ∉ M ∧ ¬ Reaches₂ G {r.val} v} ≃
          {y : I // ¬ Reaches₂ G {r.val} y.val} :=
        { toFun := fun v => ⟨⟨v.val, v.property.1⟩, v.property.2⟩
          invFun := fun y => ⟨y.val.val, y.val.property, y.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr equiv, Fintype.card_subtype]
    have hpart : Fintype.card M + Fintype.card I = Fintype.card V := by
      have hc := Fintype.card_subtype_compl (fun v => v ∈ M)
      have hle := Fintype.card_subtype_le (fun v => v ∈ M)
      change Fintype.card I = Fintype.card V - Fintype.card M at hc
      omega
    have hm : 0 < Fintype.card M := Fintype.card_pos
    refine ⟨r.val, r.property, liftKing r hk, ?_⟩
    rw [badCard, Nat.card_eq_fintype_card]
    omega
  · have hempty : IsEmpty I := not_nonempty_iff.mp hi
    have hall (v : V) : v ∈ M := by
      by_contra hv
      exact hempty.false ⟨v, hv⟩
    let p : M := Classical.choice coreNonempty
    obtain ⟨r, _, hk⟩ := promote E ht p
    have hbad : IsEmpty {v // v ∉ M ∧ ¬ Reaches₂ G {r.val} v} :=
      ⟨fun v => v.property.1 (hall v.val)⟩
    have hn : 2 ≤ Fintype.card V := by
      obtain ⟨v⟩ := ‹Nonempty V›
      obtain ⟨w, hw⟩ := hs v
      have hne : w ≠ v := by intro h; subst w; exact hl v hw
      have hle := card_le_card (subset_univ ({w, v} : Finset V))
      simpa [hne] using hle
    refine ⟨r.val, r.property, liftKing r hk, ?_⟩
    let := hbad
    simpa [Nat.card_eq_fintype_card] using hn

/-- The split budget yields a quasi-kernel, including on an empty vertex type. -/
theorem hasSmallQuasiKernel [Finite V] (G : Digraph V) (M : Set V)
    (hl : Loopless G) (hs : SourceFree G)
    (tails : ∀ ⦃x y⦄, G.Adj x y → x ∈ M)
    (total : ∀ x ∈ M, ∀ y ∈ M, x ≠ y → G.Adj x y ∨ G.Adj y x) :
    HasSmallQuasiKernel G := by
  classical
  cases isEmpty_or_nonempty V with
  | inl h => exact hasSmallQuasiKernel_of_isEmpty G
  | inr h =>
    obtain ⟨r, hr, hk, hb⟩ := canonical G M hl hs tails total
    let U : Set V := {v | v ∉ M ∧ ¬ Reaches₂ G {r} v}
    let Q : Set V := insert r U
    have hind : Independent G Q := by
      intro x hx y hy hxy
      have hxM := tails hxy
      have hxr : x = r := by
        rcases hx with hx | hx
        · exact hx
        · exact (hx.1 hxM).elim
      subst x
      rcases hy with hy | hy
      · subst y; exact hl r hxy
      · exact hy.2 ⟨r, by simp, Or.inr (Or.inl hxy)⟩
    have hreach : ∀ v, Reaches₂ G Q v := by
      intro v
      by_cases hv : Reaches₂ G {r} v
      · exact reaches₂_mono (by intro x hx; exact Or.inl (Set.mem_singleton_iff.mp hx)) hv
      · have hvM : v ∉ M := by
          intro hvm
          rcases hk v hvm with h | h | ⟨x, _, h₁, h₂⟩
          · exact hv ⟨r, by simp, Or.inl h⟩
          · exact hv ⟨r, by simp, Or.inr (Or.inl h)⟩
          · exact hv ⟨r, by simp, Or.inr (Or.inr ⟨x, h₁, h₂⟩)⟩
        exact ⟨v, Or.inr ⟨hvM, hv⟩, Or.inl rfl⟩
    refine ⟨Q, ⟨hind, hreach⟩, ?_⟩
    have hn : r ∉ U := fun hu => hu.1 hr
    have hcard : Q.ncard = 1 + Nat.card {v // v ∉ M ∧ ¬ Reaches₂ G {r} v} := by
      rw [show Q = insert r U from rfl, Set.ncard_insert_of_notMem hn]
      change Nat.card U + 1 = 1 + Nat.card U
      omega
    rw [hcard]
    exact hb

end SplitTournament
end SmallQuasiKernel
