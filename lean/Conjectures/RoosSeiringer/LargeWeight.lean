import Conjectures.RoosSeiringer.Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped BigOperators
open MeasureTheory Set

noncomputable section
namespace RoosSeiringer

lemma arccoth_nonneg {k : ℝ} (hk : 1 < k) : 0 ≤ arccoth k := by
  unfold arccoth
  apply div_nonneg _ (by norm_num)
  apply Real.log_nonneg
  apply (le_div_iff₀ (by linarith : 0 < k - 1)).2
  linarith

lemma arccoth_le_inv_sub_one {k : ℝ} (hk : 1 < k) :
    arccoth k ≤ 1 / (k - 1) := by
  have hp : 0 < (k + 1) / (k - 1) := div_pos (by linarith) (by linarith)
  have h := Real.log_le_sub_one_of_pos hp
  unfold arccoth
  have he : ((k + 1) / (k - 1) - 1) / 2 = 1 / (k - 1) := by
    field_simp
    ring
  rw [← he]
  exact div_le_div_of_nonneg_right h (by norm_num)

lemma measurable_arccoth : Measurable arccoth := by
  unfold arccoth
  fun_prop

lemma arccoth_eq_log_sub {k : ℝ} (hk : 1 < k) :
    arccoth k = (Real.log (k + 1) - Real.log (k - 1)) / 2 := by
  unfold arccoth
  rw [Real.log_div (by linarith : k + 1 ≠ 0) (by linarith : k - 1 ≠ 0)]

lemma arccoth_div_le_two_div_sq {k : ℝ} (hk : 2 ≤ k) :
    arccoth k / k ≤ 2 / k ^ 2 := by
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k - 1 := by linarith
  calc
    arccoth k / k ≤ (1 / (k - 1)) / k :=
      div_le_div_of_nonneg_right (arccoth_le_inv_sub_one (by linarith)) hk0.le
    _ ≤ (2 / k) / k := by
      apply div_le_div_of_nonneg_right _ hk0.le
      apply (div_le_div_iff₀ hk1 hk0).2
      linarith
    _ = 2 / k ^ 2 := by rw [div_div, pow_two]

lemma integrableOn_arccoth_div :
    IntegrableOn (fun k : ℝ => arccoth k / k) (Ioi 1) := by
  have hm : Measurable (fun k : ℝ => arccoth k / k) := measurable_arccoth.div measurable_id
  have hnear : IntegrableOn (fun k : ℝ => arccoth k / k) (Ioc 1 2) := by
    have hlogp : IntervalIntegrable (fun k : ℝ => Real.log (k + 1)) volume 1 2 := by
      simpa using (intervalIntegrable_log' (a := (2 : ℝ)) (b := 3)).comp_add_right 1
    have hlogm : IntervalIntegrable (fun k : ℝ => Real.log (k - 1)) volume 1 2 := by
      simpa using (intervalIntegrable_log' (a := (0 : ℝ)) (b := 1)).comp_sub_right 1
    have hbound := ((hlogp.abs.add hlogm.abs).div_const 2).1
    refine hbound.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (arccoth_nonneg hk.1) (by linarith))]
    calc
      arccoth k / k ≤ arccoth k :=
        div_le_self (arccoth_nonneg hk.1) (le_of_lt hk.1)
      _ ≤ (|Real.log (k + 1)| + |Real.log (k - 1)|) / 2 := by
        rw [arccoth_eq_log_sub hk.1]
        gcongr
        exact le_trans (le_abs_self _) (abs_sub _ _)
  have hfar : IntegrableOn (fun k : ℝ => arccoth k / k) (Ioi 2) := by
    have hpow : IntegrableOn (fun k : ℝ => 2 / k ^ 2) (Ioi 2) := by
      refine ((integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (by norm_num)
        (by norm_num : (0 : ℝ) < 2)).const_mul 2).congr_fun (fun k hk => ?_)
        measurableSet_Ioi
      rw [Real.rpow_neg (by linarith : 0 ≤ k), Real.rpow_two]
      simp [div_eq_mul_inv]
    refine hpow.mono' hm.aestronglyMeasurable.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (arccoth_nonneg (by linarith))
      (by linarith))]
    exact arccoth_div_le_two_div_sq hk.le
  rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (1 : ℝ) ≤ 2)]
  exact hnear.union hfar

lemma integrableOn_J_integrand (x : ℝ) :
    IntegrableOn (fun k : ℝ => Real.sin (x * k) ^ 2 / k * arccoth k) (Ioi 1) := by
  refine integrableOn_arccoth_div.mono' ?_ ?_
  · exact ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).pow_const 2
      |>.div measurable_id |>.mul measurable_arccoth).aestronglyMeasurable.restrict
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  have hw : 0 ≤ arccoth k / k := div_nonneg (arccoth_nonneg hk) (by linarith)
  rw [show Real.sin (x * k) ^ 2 / k * arccoth k =
      Real.sin (x * k) ^ 2 * (arccoth k / k) by ring,
    Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw)]
  exact mul_le_of_le_one_left hw (Real.sin_sq_le_one _)

/-- The finite positive arccoth series used for the large-argument estimate. -/
def largeQ (k : ℝ) : ℝ :=
  ∑ j ∈ Finset.range 8, 1 / ((2 * (j : ℝ) + 1) * k ^ (2 * j + 2))

lemma largeQ_nonneg {k : ℝ} (hk : 0 ≤ k) : 0 ≤ largeQ k := by
  unfold largeQ
  exact Finset.sum_nonneg fun j _ => by positivity

lemma largeQ_le_arccoth_div {k : ℝ} (hk : 1 < k) :
    largeQ k ≤ arccoth k / k := by
  have hk0 : 0 < k := by linarith
  have hs := Real.sum_range_le_log_div (x := 1 / k) (by positivity)
    ((div_lt_one hk0).2 hk) 8
  have he : (1 + 1 / k) / (1 - 1 / k) = (k + 1) / (k - 1) := by
    field_simp
  calc
    largeQ k = (∑ j ∈ Finset.range 8, (1 / k) ^ (2 * j + 1) /
        (2 * (j : ℝ) + 1)) / k := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro j _
      rw [show 2 * j + 2 = (2 * j + 1) + 1 by omega, pow_succ]
      simp only [one_div_pow, div_div]
      ring
    _ ≤ (1 / 2 * Real.log ((1 + 1 / k) / (1 - 1 / k))) / k :=
      div_le_div_of_nonneg_right hs hk0.le
    _ = arccoth k / k := by rw [he]; simp [arccoth, div_eq_mul_inv]

lemma measurable_largeQ : Measurable largeQ := by
  unfold largeQ
  fun_prop

lemma integrableOn_largeQ : IntegrableOn largeQ (Ioi 1) := by
  refine integrableOn_arccoth_div.mono' measurable_largeQ.aestronglyMeasurable.restrict ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (largeQ_nonneg (by linarith))]
  exact largeQ_le_arccoth_div hk

lemma integrableOn_largeQ_cos (x : ℝ) :
    IntegrableOn (fun k => largeQ k * Real.cos (2 * x * k)) (Ioi 1) := by
  refine integrableOn_largeQ.mul_bdd ?_ (Eventually.of_forall fun k => Real.norm_cos_le_one _)
  exact (Real.measurable_cos.comp (measurable_const.mul measurable_id)).aestronglyMeasurable.restrict

lemma integrableOn_largeQ_sin_sq (x : ℝ) :
    IntegrableOn (fun k => largeQ k * Real.sin (x * k) ^ 2) (Ioi 1) := by
  refine integrableOn_largeQ.mul_bdd ?_ (Eventually.of_forall fun k => ?_)
  · exact ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).pow_const 2)
      .aestronglyMeasurable.restrict
  · simpa only [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] using Real.sin_sq_le_one (x * k)

lemma integral_largeQ_sin_sq (x : ℝ) :
    (∫ k in Ioi (1 : ℝ), largeQ k * Real.sin (x * k) ^ 2) =
      (∫ k in Ioi (1 : ℝ), largeQ k) / 2 -
        (∫ k in Ioi (1 : ℝ), largeQ k * Real.cos (2 * x * k)) / 2 := by
  have he : (fun k => largeQ k * Real.sin (x * k) ^ 2) =
      (fun k => largeQ k / 2 - (largeQ k * Real.cos (2 * x * k)) / 2) := by
    funext k
    rw [Real.sin_sq_eq_half_sub]
    simp only [mul_assoc]
    ring
  rw [he, integral_sub (integrableOn_largeQ.div_const 2)
      ((integrableOn_largeQ_cos x).div_const 2), integral_div, integral_div]

lemma integral_largeQ_sin_sq_le_J (x : ℝ) :
    (∫ k in Ioi (1 : ℝ), largeQ k * Real.sin (x * k) ^ 2) ≤ J x := by
  apply integral_mono_ae (integrableOn_largeQ_sin_sq x) (integrableOn_J_integrand x)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  calc
    largeQ k * Real.sin (x * k) ^ 2 ≤ arccoth k / k * Real.sin (x * k) ^ 2 :=
      mul_le_mul_of_nonneg_right (largeQ_le_arccoth_div hk) (sq_nonneg _)
    _ = Real.sin (x * k) ^ 2 / k * arccoth k := by ring

lemma J_lower_of_largeQ (x : ℝ) :
    (∫ k in Ioi (1 : ℝ), largeQ k) / 2 -
        (∫ k in Ioi (1 : ℝ), largeQ k * Real.cos (2 * x * k)) / 2 ≤ J x := by
  rw [← integral_largeQ_sin_sq]
  exact integral_largeQ_sin_sq_le_J x

end RoosSeiringer
