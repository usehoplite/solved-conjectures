import Conjectures.SmallQuasiKernel.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Incoming-uniform contraction: conditional support, not a proof of SQK. -/
namespace SmallQuasiKernel
namespace Contraction

universe u
variable {V : Type u} (G : Digraph V) (M : Set V)

abbrev Outside := {v : V // v ∉ M}
abbrev Vertex := Option (Outside M)

def IncomingUniform : Prop :=
  ∀ x, x ∉ M → ∀ a ∈ M, ∀ b ∈ M, G.Adj x a → G.Adj x b

def graph (Q : Set M) : Digraph (Vertex M) where
  Adj
    | some x, some y => G.Adj x.val y.val
    | some x, none => ∀ m : M, G.Adj x.val m.val
    | none, some y => ∃ q ∈ Q, G.Adj q.val y.val
    | none, none => False

def lift (Q : Set M) (R : Set (Vertex M)) : Set V :=
  {v | (∃ x : Outside M, some x ∈ R ∧ x.val = v) ∨
    (none ∈ R ∧ ∃ q ∈ Q, q.val = v)}

variable {G M} {Q : Set M} {R : Set (Vertex M)}

@[simp] theorem lift_outside (x : Outside M) :
    x.val ∈ lift M Q R ↔ some x ∈ R := by
  constructor
  · rintro (⟨y, hy, he⟩ | ⟨_, q, _, he⟩)
    · exact Subtype.ext he ▸ hy
    · exact (x.property (he ▸ q.property)).elim
  · intro h; exact Or.inl ⟨x, h, rfl⟩

@[simp] theorem lift_inside (m : M) :
    m.val ∈ lift M Q R ↔ none ∈ R ∧ m ∈ Q := by
  constructor
  · rintro (⟨x, _, he⟩ | ⟨hc, q, hq, he⟩)
    · exact (x.property (he ▸ m.property)).elim
    · exact ⟨hc, Subtype.ext he ▸ hq⟩
  · rintro ⟨hc, hq⟩; exact Or.inr ⟨hc, m, hq, rfl⟩

theorem graph_loopless (hG : Loopless G) : Loopless (graph G M Q) := by
  rintro (_ | x)
  · exact id
  · exact hG x.val

theorem lift_independent (hu : IncomingUniform G M)
    (hQ : Independent (induce G M) Q) (hR : Independent (graph G M Q) R) :
    Independent G (lift M Q R) := by
  rintro x (⟨a, ha, rfl⟩ | ⟨hc, a, ha, rfl⟩)
    y (⟨b, hb, rfl⟩ | ⟨hd, b, hb, rfl⟩) hab
  · exact hR (some a) ha (some b) hb hab
  · apply hR (some a) ha none hd
    intro m
    exact hu a.val a.property b.val b.property m.val m.property hab
  · exact hR none hc (some b) hb ⟨a, ha, hab⟩
  · exact hQ a ha b hb hab

theorem lift_reaches_outside (h : Reaches₂ (graph G M Q) R (some x)) :
    Reaches₂ G (lift M Q R) x.val := by
  obtain ⟨q, hq, hp⟩ := h
  cases q with
  | none =>
    rcases hp with he | he | ⟨m, hqm, hmx⟩
    · cases he
    · obtain ⟨a, ha, hax⟩ := he
      exact ⟨a.val, Or.inr ⟨hq, a, ha, rfl⟩, Or.inr (Or.inl hax)⟩
    · cases m with
      | none => exact hqm.elim
      | some m =>
        obtain ⟨a, ha, ham⟩ := hqm
        exact ⟨a.val, Or.inr ⟨hq, a, ha, rfl⟩,
          Or.inr (Or.inr ⟨m.val, ham, hmx⟩)⟩
  | some q =>
    refine ⟨q.val, Or.inl ⟨q, hq, rfl⟩, ?_⟩
    rcases hp with he | he | ⟨m, hqm, hmx⟩
    · exact Or.inl (congrArg Subtype.val (Option.some.inj he))
    · exact Or.inr (Or.inl he)
    · cases m with
      | none =>
        obtain ⟨a, _, hax⟩ := hmx
        exact Or.inr (Or.inr ⟨a.val, hqm a, hax⟩)
      | some m => exact Or.inr (Or.inr ⟨m.val, hqm, hmx⟩)

theorem lift_reaches_inside (hQ : ∀ m, Reaches₂ (induce G M) Q m)
    (hR : Reaches₂ (graph G M Q) R none) (m : M) :
    Reaches₂ G (lift M Q R) m.val := by
  classical
  by_cases hc : none ∈ R
  · apply reaches₂_mono (fun _ h => Or.inr ⟨hc, h⟩)
    exact reaches₂_image_induce (hQ m)
  · obtain ⟨q, hq, hp⟩ := hR
    cases q with
    | none => exact (hc hq).elim
    | some q =>
      refine ⟨q.val, Or.inl ⟨q, hq, rfl⟩, ?_⟩
      rcases hp with he | he | ⟨a, hqa, ham⟩
      · cases he
      · exact Or.inr (Or.inl (he m))
      · cases a with
        | none => exact ham.elim
        | some a => exact Or.inr (Or.inr ⟨a.val, hqa, ham m⟩)

theorem lift_isQuasiKernel (hu : IncomingUniform G M)
    (hQ : IsQuasiKernel (induce G M) Q) (hR : IsQuasiKernel (graph G M Q) R) :
    IsQuasiKernel G (lift M Q R) := by
  classical
  refine ⟨lift_independent hu hQ.1 hR.1, fun v => ?_⟩
  by_cases hv : v ∈ M
  · exact lift_reaches_inside hQ.2 (hR.2 none) ⟨v, hv⟩
  · exact lift_reaches_outside (hR.2 (some ⟨v, hv⟩))

theorem neighbors_outside (x : Outside M) :
    x.val ∈ outNeighbors G (lift M Q R) ↔
      some x ∈ outNeighbors (graph G M Q) R := by
  constructor
  · rintro ⟨v, (⟨a, ha, rfl⟩ | ⟨hc, a, ha, rfl⟩), hav⟩
    · exact ⟨some a, ha, hav⟩
    · exact ⟨none, hc, a, ha, hav⟩
  · rintro ⟨a, ha, hav⟩
    cases a with
    | none =>
      obtain ⟨q, hq, hqx⟩ := hav
      exact ⟨q.val, Or.inr ⟨ha, q, hq, rfl⟩, hqx⟩
    | some a => exact ⟨a.val, Or.inl ⟨a, ha, rfl⟩, hav⟩

theorem neighbors_inside_selected (hu : IncomingUniform G M)
    (hR : Independent (graph G M Q) R) (hc : none ∈ R) (m : M) :
    m.val ∈ outNeighbors G (lift M Q R) ↔ m ∈ outNeighbors (induce G M) Q := by
  constructor
  · rintro ⟨v, (⟨a, ha, rfl⟩ | ⟨_, a, ha, rfl⟩), hav⟩
    · exact (hR (some a) ha none hc
        (fun b => hu a.val a.property m.val m.property b.val b.property hav)).elim
    · exact ⟨a, ha, hav⟩
  · rintro ⟨a, ha, ham⟩
    exact ⟨a.val, Or.inr ⟨hc, a, ha, rfl⟩, ham⟩

theorem neighbors_inside_unselected (hu : IncomingUniform G M)
    (hc : none ∉ R) (m : M) :
    m.val ∈ outNeighbors G (lift M Q R) ↔
      none ∈ outNeighbors (graph G M Q) R := by
  constructor
  · rintro ⟨v, (⟨a, ha, rfl⟩ | ⟨hd, _, _, _⟩), hav⟩
    · exact ⟨some a, ha,
        fun b => hu a.val a.property m.val m.property b.val b.property hav⟩
    · exact (hc hd).elim
  · rintro ⟨a, ha, ham⟩
    cases a with
    | none => exact ham.elim
    | some a => exact ⟨a.val, Or.inl ⟨a, ha, rfl⟩, ham m⟩

noncomputable def contribution (G : Digraph V) (w : V → ℝ) (S : Set V) (v : V) : ℝ := by
  classical
  exact if v ∈ S then w v / 2 else if v ∈ outNeighbors G S then w v else 0

noncomputable def score [Fintype V] (G : Digraph V) (w : V → ℝ) (S : Set V) : ℝ :=
  ∑ v, contribution G w S v

noncomputable def weight [Fintype V] (w : V → ℝ) (M : Set V) : ℝ := by
  classical
  exact ∑ m : M, w m.val

noncomputable def quotientWeight [Fintype V] (w : V → ℝ) : Vertex M → ℝ
  | none => weight w M
  | some x => w x.val

attribute [local instance] Classical.propDecidable

variable [Fintype V] (w : V → ℝ)

/-- The pointwise definition is exactly external-neighborhood weight plus half selection weight. -/
theorem score_eq_external {S : Set V} :
    score G w S = (∑ v, if v ∈ outNeighbors G S \ S then w v else 0) +
      (∑ v, if v ∈ S then w v else 0) / 2 := by
  classical
  rw [score, Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  by_cases hv : v ∈ S <;> by_cases hn : v ∈ outNeighbors G S <;>
    simp [contribution, hv, hn]

theorem quotientWeight_total :
    (∑ v, quotientWeight (M := M) w v) = ∑ v, w v := by
  classical
  rw [Fintype.sum_option]
  exact Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ M) w

theorem contribution_outside (x : Outside M) :
    contribution G w (lift M Q R) x.val =
      contribution (graph G M Q) (quotientWeight w) R (some x) := by
  classical
  simp only [contribution, lift_outside, neighbors_outside, quotientWeight]

theorem score_identity (hu : IncomingUniform G M)
    (hR : Independent (graph G M Q) R) :
    score G w (lift M Q R) = score (graph G M Q) (quotientWeight w) R +
      if none ∈ R then score (induce G M) (fun m => w m.val) Q - weight w M / 2
      else 0 := by
  classical
  have hs := Fintype.sum_subtype_add_sum_subtype (fun v => v ∈ M)
    (contribution G w (lift M Q R))
  have ho : (∑ x : Outside M, contribution G w (lift M Q R) x.val) =
      ∑ x : Outside M, contribution (graph G M Q) (quotientWeight w) R (some x) :=
    Finset.sum_congr rfl (fun x _ => contribution_outside w x)
  unfold score
  rw [← hs, ho, Fintype.sum_option]
  by_cases hc : none ∈ R
  · have hi : ∀ m : M, contribution G w (lift M Q R) m.val =
        contribution (induce G M) (fun m => w m.val) Q m := by
      intro m
      simp only [contribution, lift_inside, hc, true_and,
        neighbors_inside_selected hu hR hc]
    rw [Finset.sum_congr rfl (fun m _ => hi m)]
    have hcval : contribution (graph G M Q) (quotientWeight w) R none =
        weight w M / 2 := by simp only [contribution, hc, ite_true, quotientWeight]
    rw [hcval, ite_eq_left hc]
    ring
  · have hi : ∀ m : M, contribution G w (lift M Q R) m.val =
        if none ∈ outNeighbors (graph G M Q) R then w m.val else 0 := by
      intro m
      simp only [contribution, lift_inside, hc, false_and, ite_false,
        neighbors_inside_unselected hu hc]
    rw [Finset.sum_congr rfl (fun m _ => hi m)]
    simp only [contribution, hc, ite_false, quotientWeight, add_zero]
    split_ifs <;> simp [weight]

theorem quotientWeight_nonnegative (hw : ∀ v, 0 ≤ w v) :
    ∀ v : Vertex M, 0 ≤ quotientWeight w v := by
  classical
  rintro (_ | x)
  · exact Finset.sum_nonneg (fun m _ => hw m.val)
  · exact hw x.val

/-- Local and quotient sharp bounds are hypotheses, not universal existence claims. -/
theorem sharp_lift (hu : IncomingUniform G M)
    (hQ : IsQuasiKernel (induce G M) Q) (hR : IsQuasiKernel (graph G M Q) R)
    (hlocal : weight w M / 2 ≤ score (induce G M) (fun m => w m.val) Q)
    (hquotient : (∑ v, quotientWeight (M := M) w v) / 2 ≤
      score (graph G M Q) (quotientWeight w) R) :
    IsQuasiKernel G (lift M Q R) ∧ (∑ v, w v) / 2 ≤ score G w (lift M Q R) := by
  classical
  refine ⟨lift_isQuasiKernel hu hQ hR, ?_⟩
  rw [quotientWeight_total] at hquotient
  rw [score_identity w hu hR.1]
  split_ifs <;> linarith

end Contraction
end SmallQuasiKernel
