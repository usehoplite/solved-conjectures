module

public import Conjectures.RoosSeiringer.CertificateArithmetic
public import Conjectures.RoosSeiringer.Definitions
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section
open scoped BigOperators

namespace RoosSeiringer.Certificate

def harmonicQ (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, 1 / ((j : ℚ) + 1)

def oddHarmonicQ (k : ℕ) : ℚ := ∑ j ∈ Finset.range k, 1 / (2 * (j : ℚ) + 1)

def evenCoefficientQ (k : ℕ) : ℚ := ((k : ℚ) - 1) / (2 * (k : ℚ) - 1)

def oddCoefficientQ (k : ℕ) : ℚ :=
  1 - (2 * (k : ℚ) - 1) * oddHarmonicQ k / ((k : ℚ) * (2 * (k : ℚ) + 1)) -
    2 * harmonicQ k / (2 * (k : ℚ) + 1)

@[simp] theorem cast_harmonicQ (k : ℕ) : (harmonicQ k : ℝ) = harmonic k := by
  simp [harmonicQ, harmonic]

@[simp] theorem cast_oddHarmonicQ (k : ℕ) : (oddHarmonicQ k : ℝ) = oddHarmonic k := by
  simp [oddHarmonicQ, oddHarmonic]

@[simp] theorem cast_evenCoefficientQ (k : ℕ) :
    (evenCoefficientQ k : ℝ) = evenCoefficient k := by
  simp [evenCoefficientQ, evenCoefficient]

@[simp] theorem cast_oddCoefficientQ (k : ℕ) :
    (oddCoefficientQ k : ℝ) = oddCoefficient k := by
  simp [oddCoefficientQ, oddCoefficient]

structure EvalState where
  term : Interval
  even : Interval
  odd : Interval
  deriving DecidableEq, Repr

/-- The term magnitude and the two signed partial sums through index `n`. -/
def evalState (x : ℚ) : ℕ → EvalState
  | 0 => ⟨Interval.one, Interval.zero, Interval.zero⟩
  | k + 1 =>
    let prev := evalState x k
    let term := prev.term.scale (4 * x * x / ((2 * (k : ℚ) + 1) * (2 * k + 2)))
    let ea := term.scale (evenCoefficientQ (k + 1))
    let ob := term.scale (oddCoefficientQ (k + 1))
    if (k + 1) % 2 = 0 then
      ⟨term, prev.even.add ea, prev.odd.add ob⟩
    else
      ⟨term, prev.even.sub ea, prev.odd.sub ob⟩

def piInterval : Interval :=
  ⟨(Interval.ofRat (314159265358979323846 / 10 ^ 20)).lo,
    (Interval.ofRat (314159265358979323847 / 10 ^ 20)).hi⟩

theorem piInterval_contains : piInterval.Contains Real.pi := by
  have hl : ((314159265358979323846 / 10 ^ 20 : ℚ) : ℝ) ≤ Real.pi := by
    have h := Real.pi_gt_d20
    norm_num at h ⊢
    exact h.le
  have hu : Real.pi ≤ ((314159265358979323847 / 10 ^ 20 : ℚ) : ℝ) := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    exact h.le
  exact ⟨(Interval.contains_ofRat _).1.trans
      (mul_le_mul_of_nonneg_left hl intervalScale_cast_pos.le),
    (mul_le_mul_of_nonneg_left hu intervalScale_cast_pos.le).trans
      (Interval.contains_ofRat _).2⟩

def finiteInterval (x : ℚ) (n : ℕ) : Interval :=
  ((piInterval.mul (evalState x n).even).add ((evalState x n).odd.scale x)).scale (1 / 4)

noncomputable def partialValue (x : ℝ) (n : ℕ) : ℝ :=
  Real.pi / 4 * (∑ i ∈ Finset.range n, seriesTerm x (i + 1) * evenCoefficient (i + 1)) +
    x / 4 * (∑ i ∈ Finset.range n, seriesTerm x (i + 1) * oddCoefficient (i + 1))

private noncomputable def unsignedTerm (x : ℝ) (k : ℕ) : ℝ :=
  (2 * x) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

private theorem unsignedTerm_succ (x : ℝ) (k : ℕ) :
    unsignedTerm x (k + 1) =
      unsignedTerm x k * (4 * x * x / ((2 * (k : ℝ) + 1) * (2 * k + 2))) := by
  have hfactorial : (Nat.factorial (2 * (k + 1)) : ℝ) =
      (2 * (k : ℝ) + 2) * (2 * k + 1) * (Nat.factorial (2 * k) : ℝ) := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have hf : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
  have h1 : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h2 : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  simp only [unsignedTerm]
  rw [hfactorial, show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
  field_simp
  ring

private theorem seriesTerm_eq_unsigned (x : ℝ) (k : ℕ) :
    seriesTerm x k = if k % 2 = 0 then unsignedTerm x k else -unsignedTerm x k := by
  unfold seriesTerm unsignedTerm
  rw [neg_one_pow_eq_pow_mod_two]
  split_ifs with hk
  · simp [hk]
  · have hmod : k % 2 = 1 := by omega
    simp [hmod, neg_div]

theorem evalState_contains (x : ℚ) (n : ℕ) :
    (evalState x n).term.Contains ((2 * (x : ℝ)) ^ (2 * n) / (Nat.factorial (2 * n) : ℝ)) ∧
    (evalState x n).even.Contains
      (∑ i ∈ Finset.range n, seriesTerm x (i + 1) * evenCoefficient (i + 1)) ∧
    (evalState x n).odd.Contains
      (∑ i ∈ Finset.range n, seriesTerm x (i + 1) * oddCoefficient (i + 1)) := by
  change (evalState x n).term.Contains (unsignedTerm x n) ∧ _
  induction n with
  | zero =>
    simpa [evalState, unsignedTerm] using
      And.intro Interval.contains_one (And.intro Interval.contains_zero Interval.contains_zero)
  | succ k ih =>
    have ht : ((evalState x k).term.scale
        (4 * x * x / ((2 * (k : ℚ) + 1) * (2 * k + 2)))).Contains
        (unsignedTerm x (k + 1)) := by
      simpa only [unsignedTerm_succ, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
        Rat.cast_ofNat, Rat.cast_one, Rat.cast_natCast] using
        ih.1.scale (4 * x * x / ((2 * (k : ℚ) + 1) * (2 * k + 2)))
    by_cases hk : (k + 1) % 2 = 0
    · simp only [evalState, hk, ite_true]
      refine ⟨ht, ?_, ?_⟩
      · simpa only [Finset.sum_range_succ, seriesTerm_eq_unsigned, hk, ite_true,
          cast_evenCoefficientQ] using ih.2.1.add (ht.scale (evenCoefficientQ (k + 1)))
      · simpa only [Finset.sum_range_succ, seriesTerm_eq_unsigned, hk, ite_true,
          cast_oddCoefficientQ] using ih.2.2.add (ht.scale (oddCoefficientQ (k + 1)))
    · simp only [evalState, hk, ite_false]
      refine ⟨ht, ?_, ?_⟩
      · simpa only [Finset.sum_range_succ, seriesTerm_eq_unsigned, hk, ite_false,
          cast_evenCoefficientQ, neg_mul, sub_eq_add_neg] using
          ih.2.1.sub (ht.scale (evenCoefficientQ (k + 1)))
      · simpa only [Finset.sum_range_succ, seriesTerm_eq_unsigned, hk, ite_false,
          cast_oddCoefficientQ, neg_mul, sub_eq_add_neg] using
          ih.2.2.sub (ht.scale (oddCoefficientQ (k + 1)))

theorem finiteInterval_contains (x : ℚ) (n : ℕ) :
    (finiteInterval x n).Contains (partialValue x n) := by
  obtain ⟨_, he, ho⟩ := evalState_contains x n
  have h := ((piInterval_contains.mul he).add (ho.scale x)).scale (1 / 4)
  unfold finiteInterval
  convert h using 1
  unfold partialValue
  push_cast
  ring

end RoosSeiringer.Certificate
