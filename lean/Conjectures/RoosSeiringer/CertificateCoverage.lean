module

public import Conjectures.RoosSeiringer.CertificateArithmetic

@[expose] public section
namespace RoosSeiringer.Certificate

structure Cell where
  left : ℚ
  right : ℚ
  lower : ℤ
  deriving DecidableEq, Repr

def Cell.midpoint (c : Cell) : ℚ := (c.left + c.right) / 2

def Cell.loss (c : Cell) : ℚ := (14 + c.right / 2) * (c.right - c.left) / 2

def Cell.margin (c : Cell) : ℤ := c.lower - (Interval.ofRat c.loss).hi

def Chain (a b : ℚ) : List Cell → Prop
  | [] => False
  | c :: [] => a = c.left ∧ c.left ≤ c.right ∧ c.right = b
  | c :: d :: cs => a = c.left ∧ c.left ≤ c.right ∧ Chain c.right b (d :: cs)

def chainDecidable (a b : ℚ) : (cs : List Cell) → Decidable (Chain a b cs)
  | [] => inferInstanceAs (Decidable False)
  | [_] => inferInstanceAs (Decidable (_ ∧ _ ∧ _))
  | _ :: _ :: _ => @instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance (chainDecidable _ _ _))

instance (a b : ℚ) (cs : List Cell) : Decidable (Chain a b cs) :=
  chainDecidable a b cs

theorem Chain.covers {a b : ℚ} {cs : List Cell} (hc : Chain a b cs)
    {x : ℝ} (hx : (a : ℝ) ≤ x ∧ x ≤ (b : ℝ)) :
    ∃ c ∈ cs, (c.left : ℝ) ≤ x ∧ x ≤ (c.right : ℝ) := by
  induction cs generalizing a with
  | nil => exact False.elim hc
  | cons c cs ih =>
    cases cs with
    | nil =>
      obtain ⟨rfl, _, rfl⟩ := hc
      exact ⟨c, List.mem_cons_self, hx⟩
    | cons d ds =>
      obtain ⟨rfl, _, hrest⟩ := hc
      by_cases h : x ≤ (c.right : ℝ)
      · exact ⟨c, List.mem_cons_self, hx.1, h⟩
      · obtain ⟨e, he, hxe⟩ := ih hrest ⟨(lt_of_not_ge h).le, hx.2⟩
        exact ⟨e, List.mem_cons_of_mem _ he, hxe⟩

theorem Cell.positive_of_margin (c : Cell) (f : ℝ → ℝ)
    (hleft : (0 : ℚ) ≤ c.left) (horder : c.left ≤ c.right)
    (hlower : (c.lower : ℝ) ≤ (intervalScale : ℝ) * f c.midpoint)
    (hmargin : 0 < c.margin)
    (hlip : ∀ x ∈ Set.Icc (c.left : ℝ) (c.right : ℝ),
      |f x - f c.midpoint| ≤ (14 + (c.right : ℝ) / 2) * |x - c.midpoint|) :
    ∀ x ∈ Set.Icc (c.left : ℝ) (c.right : ℝ), 0 < f x := by
  intro x hx
  have hl : (0 : ℝ) ≤ c.left := by exact_mod_cast hleft
  have ho : (c.left : ℝ) ≤ c.right := by exact_mod_cast horder
  have hr : (0 : ℝ) ≤ c.right := hl.trans ho
  have hmid : (c.midpoint : ℝ) = ((c.left : ℝ) + c.right) / 2 := by
    simp only [Cell.midpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat]
  have hdist : |x - (c.midpoint : ℝ)| ≤ ((c.right : ℝ) - c.left) / 2 := by
    rw [hmid, abs_le]
    constructor <;> linarith [hx.1, hx.2]
  have hconstant : 0 ≤ 14 + (c.right : ℝ) / 2 := by positivity
  have hf : |f x - f c.midpoint| ≤ (c.loss : ℝ) := by
    refine (hlip x hx).trans ?_
    simpa only [Cell.loss, Rat.cast_div, Rat.cast_sub, Rat.cast_add,
      Rat.cast_mul, Rat.cast_ofNat, mul_div_assoc] using
      mul_le_mul_of_nonneg_left hdist hconstant
  have hupper := (Interval.contains_ofRat c.loss).2
  have hm : ((Interval.ofRat c.loss).hi : ℝ) < c.lower := by
    have hm' : (Interval.ofRat c.loss).hi < c.lower := by
      unfold Cell.margin at hmargin
      omega
    exact_mod_cast hm'
  have hloss : (intervalScale : ℝ) * (c.loss : ℝ) <
      (intervalScale : ℝ) * f c.midpoint := hupper.trans_lt (hm.trans_le hlower)
  have hpos : (c.loss : ℝ) < f c.midpoint :=
    lt_of_mul_lt_mul_left hloss intervalScale_cast_pos.le
  have := (abs_le.mp hf).1
  linarith

theorem positive_on_cover {cs : List Cell} (hc : Chain 1 40 cs) (f : ℝ → ℝ)
    (hchecks : ∀ c ∈ cs, 0 ≤ c.left ∧ c.left ≤ c.right ∧ 0 < c.margin)
    (hlower : ∀ c ∈ cs, (c.lower : ℝ) ≤ (intervalScale : ℝ) * f c.midpoint)
    (hlip : ∀ c ∈ cs, ∀ x ∈ Set.Icc (c.left : ℝ) (c.right : ℝ),
      |f x - f c.midpoint| ≤ (14 + (c.right : ℝ) / 2) * |x - c.midpoint|) :
    ∀ x ∈ Set.Icc (1 : ℝ) 40, 0 < f x := by
  intro x hx
  obtain ⟨c, hmem, hxc⟩ := hc.covers (by simpa using hx)
  obtain ⟨hl, ho, hm⟩ := hchecks c hmem
  exact c.positive_of_margin f hl ho (hlower c hmem) hm (hlip c hmem) x hxc

end RoosSeiringer.Certificate
