import Conjectures.RoosSeiringer.Definitions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.MetricSpace.Cauchy

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace RoosSeiringer

lemma intervalIntegrable_sin_div (a b : ℝ) :
    IntervalIntegrable (fun t : ℝ => Real.sin t / t) volume a b := by
  apply (Real.continuous_sinc.intervalIntegrable a b).congr_ae
  filter_upwards [ae_restrict_of_ae (volume.ae_ne (0 : ℝ))] with t ht
  exact Real.sinc_of_ne_zero ht

lemma Si_sub_Si (a b : ℝ) :
    Si b - Si a = ∫ t in a..b, Real.sin t / t := by
  exact intervalIntegral.integral_interval_sub_left
    (intervalIntegrable_sin_div 0 b) (intervalIntegrable_sin_div 0 a)

lemma integral_sin_div_by_parts {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    (∫ t in a..b, Real.sin t / t) =
      Real.cos a / a - Real.cos b / b - ∫ t in a..b, Real.cos t / t ^ 2 := by
  have hn : ∀ t ∈ uIcc a b, t ≠ 0 := by
    intro t ht
    exact ne_of_gt (ha.trans_le ((uIcc_of_le hab ▸ ht).1))
  have hi2 : ContinuousOn (fun t : ℝ => -(t ^ 2)⁻¹) (uIcc a b) :=
    (continuousOn_id.pow 2).inv₀ (fun t ht => pow_ne_zero _ (hn t ht)) |>.neg
  have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := fun t : ℝ => t⁻¹) (u' := fun t : ℝ => -(t ^ 2)⁻¹)
    (v := fun t : ℝ => -Real.cos t) (v' := Real.sin)
    (fun t ht => by simpa using (hasDerivAt_inv (hn t ht)))
    (fun t _ => by simpa only [neg_neg] using! (Real.hasDerivAt_cos t).neg)
    hi2.intervalIntegrable (Real.continuous_sin.intervalIntegrable a b)
  have heq : (∫ t in a..b, Real.cos t / t ^ 2) =
      ∫ t in a..b, -(t ^ 2)⁻¹ * -Real.cos t := by
    apply intervalIntegral.integral_congr
    intro t ht
    simp only [div_eq_mul_inv]
    ring
  rw [heq]
  convert h using 1
  · apply intervalIntegral.integral_congr
    intro t ht
    simp only [div_eq_mul_inv]
    ring
  · simp only [div_eq_mul_inv]
    ring

lemma abs_integral_sin_div_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |∫ t in a..b, Real.sin t / t| ≤ 2 / a := by
  have hb : 0 < b := ha.trans_le hab
  have hn : ∀ t ∈ uIcc a b, t ≠ 0 := by
    intro t ht
    exact ne_of_gt (ha.trans_le ((uIcc_of_le hab ▸ ht).1))
  have hi2 : ContinuousOn (fun t : ℝ => 1 / t ^ 2) (uIcc a b) :=
    continuousOn_const.div (continuousOn_id.pow 2) (fun t ht => pow_ne_zero _ (hn t ht))
  have hc2 : ContinuousOn (fun t : ℝ => Real.cos t / t ^ 2) (uIcc a b) :=
    Real.continuous_cos.continuousOn.div (continuousOn_id.pow 2)
      (fun t ht => pow_ne_zero _ (hn t ht))
  have h_eval : (∫ t in a..b, 1 / t ^ 2) = 1 / a - 1 / b := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ => -t⁻¹) (f' := fun t : ℝ => 1 / t ^ 2)
      (fun t ht => by simpa only [one_div, neg_neg] using! (hasDerivAt_inv (hn t ht)).neg)
      hi2.intervalIntegrable
    simpa [one_div, neg_add_eq_sub] using h
  have hcos : |∫ t in a..b, Real.cos t / t ^ 2| ≤ 1 / a - 1 / b := by
    refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
    rw [← h_eval]
    apply intervalIntegral.integral_mono_on hab hc2.abs.intervalIntegrable hi2.intervalIntegrable
    intro t ht
    rw [abs_div, abs_of_nonneg (sq_nonneg t)]
    exact div_le_div_of_nonneg_right (Real.abs_cos_le_one t) (sq_nonneg t)
  rw [integral_sin_div_by_parts ha hab]
  calc
    |Real.cos a / a - Real.cos b / b - ∫ t in a..b, Real.cos t / t ^ 2| ≤
        |Real.cos a / a| + |Real.cos b / b| + |∫ t in a..b, Real.cos t / t ^ 2| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 1 / a + 1 / b + (1 / a - 1 / b) := by
      gcongr
      · rw [abs_div, abs_of_pos ha]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one a) ha.le
      · rw [abs_div, abs_of_pos hb]
        exact div_le_div_of_nonneg_right (Real.abs_cos_le_one b) hb.le
    _ = 2 / a := by ring

lemma abs_Si_sub_Si_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    |Si b - Si a| ≤ 2 / a := by
  rw [Si_sub_Si]
  exact abs_integral_sin_div_le ha hab

lemma abs_sub_Si_le_of_tendsto {c : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hSi : Tendsto (fun n => Si (u n)) atTop (𝓝 c))
    {y : ℝ} (hy : 0 < y) : |c - Si y| ≤ 2 / y := by
  apply le_of_tendsto ((hSi.sub_const (Si y)).abs)
  filter_upwards [hu.eventually (eventually_ge_atTop y)] with n hn
  exact abs_Si_sub_Si_le hy hn

lemma tendsto_Si_of_subseq {c : ℝ} {u : ℕ → ℝ}
    (hu : Tendsto u atTop atTop) (hSi : Tendsto (fun n => Si (u n)) atTop (𝓝 c)) :
    Tendsto Si atTop (𝓝 c) := by
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  refine ⟨max 1 (4 / ε), fun y hy => ?_⟩
  have h1 : 1 ≤ y := (le_max_left _ _).trans hy
  have hypos : 0 < y := lt_of_lt_of_le zero_lt_one h1
  have h4 : 4 / ε ≤ y := (le_max_right _ _).trans hy
  rw [Real.dist_eq, abs_sub_comm]
  refine (abs_sub_Si_le_of_tendsto hu hSi hypos).trans_lt ?_
  apply (div_lt_iff₀ hypos).mpr
  have : 4 ≤ y * ε := (div_le_iff₀ hε).mp h4
  nlinarith

end RoosSeiringer
