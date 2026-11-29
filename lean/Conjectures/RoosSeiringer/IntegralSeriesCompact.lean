import Conjectures.RoosSeiringer.Definitions
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Topology
open MeasureTheory Set

noncomputable section

namespace RoosSeiringer

private theorem cancel_scaled_quotient {c : ℝ} (hc : c ≠ 0) (a t : ℝ) :
    c * (a / (c * t)) = a / t := by
  rw [← mul_div_assoc, mul_div_mul_left _ _ hc]

theorem intervalIntegrable_sin_mul_div (c a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.sin (c * t) / t) volume a b := by
  by_cases hc : c = 0
  · simp [hc]
  have h : Continuous (fun t : ℝ => c * Real.sinc (c * t)) := by fun_prop
  refine (h.intervalIntegrable a b).congr_ae ?_
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht
  rw [Real.sinc_of_ne_zero (mul_ne_zero hc ht)]
  exact cancel_scaled_quotient hc _ _

private theorem one_sub_cos_div_eq_neg_dslope (t : ℝ) :
    (1 - Real.cos t) / t = -dslope Real.cos 0 t := by
  by_cases ht : t = 0
  · simp [ht, Real.deriv_cos]
  rw [dslope_of_ne _ ht]
  simp only [slope, sub_zero, smul_eq_mul, Real.cos_zero]
  ring

theorem continuous_one_sub_cos_div : Continuous (fun t : ℝ => (1 - Real.cos t) / t) := by
  have h : Continuous (dslope Real.cos 0) := by
    rw [← continuousOn_univ, continuousOn_dslope (by simp)]
    exact ⟨Real.continuous_cos.continuousOn, Real.differentiable_cos 0⟩
  simpa only [one_sub_cos_div_eq_neg_dslope] using h.neg

theorem continuous_one_sub_cos_mul_div (c : ℝ) :
    Continuous (fun t : ℝ => (1 - Real.cos (c * t)) / t) := by
  by_cases hc : c = 0
  · simpa [hc] using (continuous_const : Continuous (fun _ : ℝ => (0 : ℝ)))
  have h : Continuous (fun t : ℝ => c * ((1 - Real.cos (c * t)) / (c * t))) :=
    (continuous_one_sub_cos_div.comp (continuous_const.mul continuous_id)).const_mul c
  simpa only [cancel_scaled_quotient hc] using h

theorem intervalIntegrable_one_sub_cos_mul_div (c a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => (1 - Real.cos (c * t)) / t) volume a b :=
  (continuous_one_sub_cos_mul_div c).intervalIntegrable a b

theorem Si_mul_eq_integral (c b : ℝ) :
    Si (c * b) = ∫ t in (0 : ℝ)..b, Real.sin (c * t) / t := by
  by_cases hc : c = 0
  · simp [hc, Si]
  unfold Si
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ => Real.sin t / t) (a := 0) (b := b) c
  simp only [smul_eq_mul, mul_zero] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => cancel_scaled_quotient hc _ _

theorem Cin_mul_eq_integral (c b : ℝ) :
    Cin (c * b) = ∫ t in (0 : ℝ)..b, (1 - Real.cos (c * t)) / t := by
  by_cases hc : c = 0
  · simp [hc, Cin]
  unfold Cin
  have h := intervalIntegral.smul_integral_comp_mul_left
    (fun t : ℝ => (1 - Real.cos t) / t) (a := 0) (b := b) c
  simp only [smul_eq_mul, mul_zero] at h
  rw [← h, ← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_congr fun t _ => cancel_scaled_quotient hc _ _

private theorem compact_sine_integrand (x t : ℝ) :
    (Real.sin (2 * x * t) - Real.sin (2 * x) + Real.sin (2 * x * (1 - t))) / t =
      2 * (Real.sin x ^ 2 * (Real.sin (2 * x * t) / t) -
        Real.sin x * Real.cos x * ((1 - Real.cos (2 * x * t)) / t)) := by
  rw [show 2 * x * (1 - t) = 2 * x - 2 * x * t by ring, Real.sin_sub,
    Real.sin_two_mul, Real.cos_two_mul_eq_one_sub]
  ring

theorem intervalIntegrable_compact_sine (x a b : ℝ) :
    IntervalIntegrable (fun t : ℝ =>
      (Real.sin (2 * x * t) - Real.sin (2 * x) + Real.sin (2 * x * (1 - t))) / t)
      volume a b := by
  simp_rw [compact_sine_integrand]
  exact (((intervalIntegrable_sin_mul_div (2 * x) a b).const_mul (Real.sin x ^ 2)).sub
    ((intervalIntegrable_one_sub_cos_mul_div (2 * x) a b).const_mul
      (Real.sin x * Real.cos x))).const_mul 2

/-- The compact-interval identity in equation (6), before the power-series expansion. -/
theorem sin_sq_Si_sub_sin_cos_Cin_eq_integral (x : ℝ) :
    Real.sin x ^ 2 * Si (2 * x) - Real.sin x * Real.cos x * Cin (2 * x) =
      (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
        (Real.sin (2 * x * t) - Real.sin (2 * x) + Real.sin (2 * x * (1 - t))) / t := by
  have hs := Si_mul_eq_integral (2 * x) 1
  have hc := Cin_mul_eq_integral (2 * x) 1
  simp only [mul_one] at hs hc
  simp_rw [compact_sine_integrand]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub
      ((intervalIntegrable_sin_mul_div (2 * x) 0 1).const_mul (Real.sin x ^ 2))
      ((intervalIntegrable_one_sub_cos_mul_div (2 * x) 0 1).const_mul
        (Real.sin x * Real.cos x)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hs, ← hc]
  ring

private theorem shifted_cosine_integrand (y v : ℝ) :
    (Real.cos y - Real.cos (y * (1 - v))) / v =
      Real.cos y * ((1 - Real.cos (y * v)) / v) -
        Real.sin y * (Real.sin (y * v) / v) := by
  rw [show y * (1 - v) = y - y * v by ring, Real.cos_sub]
  ring

theorem intervalIntegrable_shifted_cosine (y a b : ℝ) :
    IntervalIntegrable (fun v : ℝ => (Real.cos y - Real.cos (y * (1 - v))) / v)
      volume a b := by
  simp_rw [shifted_cosine_integrand]
  exact ((intervalIntegrable_one_sub_cos_mul_div y a b).const_mul (Real.cos y)).sub
    ((intervalIntegrable_sin_mul_div y a b).const_mul (Real.sin y))

theorem cos_Cin_sub_sin_Si_eq_integral_shifted (y : ℝ) :
    Real.cos y * Cin (2 * y) - Real.sin y * Si (2 * y) =
      ∫ v in (0 : ℝ)..2, (Real.cos y - Real.cos (y * (1 - v))) / v := by
  have hs := Si_mul_eq_integral y 2
  have hc := Cin_mul_eq_integral y 2
  rw [mul_comm y 2] at hs hc
  simp_rw [shifted_cosine_integrand]
  rw [intervalIntegral.integral_sub
      ((intervalIntegrable_one_sub_cos_mul_div y 0 2).const_mul (Real.cos y))
      ((intervalIntegrable_sin_mul_div y 0 2).const_mul (Real.sin y)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ← hs, ← hc]

private theorem paired_shifted_cosine (y u : ℝ) (hm : 1 - u ≠ 0) (hp : 1 + u ≠ 0) :
    (Real.cos y - Real.cos (y * (1 - (1 - u)))) / (1 - u) +
        (Real.cos y - Real.cos (y * (1 - (1 + u)))) / (1 + u) =
      2 * ((Real.cos y - Real.cos (y * u)) / (1 - u ^ 2)) := by
  rw [show 1 - (1 - u) = u by ring, show 1 - (1 + u) = -u by ring,
    mul_neg, Real.cos_neg, show 1 - u ^ 2 = (1 - u) * (1 + u) by ring]
  field_simp
  <;> ring

private theorem intervalIntegrable_paired_shifted_cosine (y : ℝ) :
    IntervalIntegrable (fun u : ℝ =>
      (Real.cos y - Real.cos (y * (1 - (1 - u)))) / (1 - u) +
        (Real.cos y - Real.cos (y * (1 - (1 + u)))) / (1 + u)) volume 0 1 := by
  have hm := (intervalIntegrable_shifted_cosine y 0 1).comp_sub_left 1
  have hp := (intervalIntegrable_shifted_cosine y 1 2).comp_add_left 1
  norm_num only [sub_self, sub_zero, show (2 : ℝ) - 1 = 1 by norm_num] at hm hp
  exact hm.symm.add hp

theorem intervalIntegrable_compact_cosine (y : ℝ) :
    IntervalIntegrable (fun u : ℝ => (Real.cos y - Real.cos (y * u)) / (1 - u ^ 2))
      volume 0 1 := by
  refine ((intervalIntegrable_paired_shifted_cosine y).div_const 2).congr_uIoo ?_
  intro u hu
  rw [uIoo_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hu
  rw [paired_shifted_cosine y u (by linarith [hu.2]) (by linarith [hu.1])]
  ring

/-- The compact-interval identity in equation (4); endpoint values do not affect the integral. -/
theorem cos_Cin_sub_sin_Si_eq_integral (y : ℝ) :
    Real.cos y * Cin (2 * y) - Real.sin y * Si (2 * y) =
      2 * ∫ u in (0 : ℝ)..1, (Real.cos y - Real.cos (y * u)) / (1 - u ^ 2) := by
  let g : ℝ → ℝ := fun v => (Real.cos y - Real.cos (y * (1 - v))) / v
  have hg (a b : ℝ) : IntervalIntegrable g volume a b :=
    intervalIntegrable_shifted_cosine y a b
  have hm : IntervalIntegrable (fun u => g (1 - u)) volume 0 1 := by
    simpa using ((hg 0 1).comp_sub_left 1).symm
  have hp : IntervalIntegrable (fun u => g (1 + u)) volume 0 1 := by
    simpa using (hg 1 2).comp_add_left 1
  have hleft : (∫ v in (0 : ℝ)..1, g v) = ∫ u in (0 : ℝ)..1, g (1 - u) := by
    simpa using (intervalIntegral.integral_comp_sub_left g (a := 0) (b := 1) 1).symm
  have hright : (∫ v in (1 : ℝ)..2, g v) = ∫ u in (0 : ℝ)..1, g (1 + u) := by
    simpa using (intervalIntegral.integral_comp_add_left g (a := 0) (b := 1) 1).symm
  rw [cos_Cin_sub_sin_Si_eq_integral_shifted]
  change (∫ v in (0 : ℝ)..2, g v) = _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg 0 1) (hg 1 2), hleft, hright,
    ← intervalIntegral.integral_add hm hp, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr_Ioo_of_le (by norm_num)
  intro u hu
  exact paired_shifted_cosine y u (by linarith [hu.2]) (by linarith [hu.1])

end RoosSeiringer
