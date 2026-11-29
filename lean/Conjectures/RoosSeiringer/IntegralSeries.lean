import Conjectures.RoosSeiringer.Definitions
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

open scoped BigOperators Topology
open MeasureTheory Filter Set

noncomputable section

namespace RoosSeiringer

/-- Removing the nonintegrable `1 / k` derivative tail permits dominated differentiation. -/
def arccothRemainder (k : ℝ) : ℝ := arccoth k - 1 / k

def Jremainder (x : ℝ) : ℝ :=
  ∫ k in Ioi (1 : ℝ), Real.sin (x * k) ^ 2 / k * arccothRemainder k

private theorem measurable_arccoth : Measurable arccoth := by
  unfold arccoth
  fun_prop

theorem measurable_arccothRemainder : Measurable arccothRemainder := by
  exact measurable_arccoth.sub (measurable_const.div measurable_id)

theorem inv_le_arccoth {k : ℝ} (hk : 1 < k) : 1 / k ≤ arccoth k := by
  have hk0 : 0 < k := by linarith
  have hkm : 0 < k - 1 := by linarith
  have h := Real.le_log_one_add_of_nonneg (show 0 ≤ 2 / (k - 1) by positivity)
  have heq : 1 + 2 / (k - 1) = (k + 1) / (k - 1) := by field_simp; ring
  have hfrac : 2 * (2 / (k - 1)) / (2 / (k - 1) + 2) = 2 / k := by
    field_simp
    ring
  rw [heq, hfrac] at h
  unfold arccoth
  simp only [div_eq_mul_inv] at h ⊢
  linarith

private theorem arccoth_le_inv_sub_one {k : ℝ} (hk : 1 < k) : arccoth k ≤ 1 / (k - 1) := by
  have hkm : 0 < k - 1 := by linarith
  have hkp : 0 < k + 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hkp hkm)
  have heq : (k + 1) / (k - 1) - 1 = 2 / (k - 1) := by field_simp; ring
  rw [heq] at h
  unfold arccoth
  simp only [div_eq_mul_inv] at h ⊢
  linarith

theorem arccothRemainder_nonneg {k : ℝ} (hk : 1 < k) : 0 ≤ arccothRemainder k :=
  sub_nonneg.mpr (inv_le_arccoth hk)

theorem arccothRemainder_le_weight {k : ℝ} (hk : 1 < k) :
    arccothRemainder k ≤ arccoth k / k := by
  have hk0 : 0 < k := by linarith
  have hkm : 0 < k - 1 := by linarith
  have h := (le_div_iff₀ hkm).mp (arccoth_le_inv_sub_one hk)
  unfold arccothRemainder
  apply (le_div_iff₀ hk0).mpr
  rw [sub_mul, div_mul_cancel₀ _ hk0.ne']
  nlinarith

theorem hasDerivAt_arccoth {k : ℝ} (hk : 1 < k) :
    HasDerivAt arccoth (-(1 / (k ^ 2 - 1))) k := by
  have hm : k - 1 ≠ 0 := by linarith
  have hp : k + 1 ≠ 0 := by linarith
  have hsq : k ^ 2 - 1 ≠ 0 := by nlinarith
  have h := (((hasDerivAt_id k).add_const 1).div
    ((hasDerivAt_id k).sub_const 1) hm).log (div_ne_zero hp hm)
  convert h.div_const 2 using 1
  · ext t
    rfl
  · simp only [Pi.div_apply, id_eq]
    field_simp [hsq]
    ring

theorem hasDerivAt_arccothRemainder {k : ℝ} (hk : 1 < k) :
    HasDerivAt arccothRemainder (-(1 / (k ^ 2 * (k ^ 2 - 1)))) k := by
  have hk0 : k ≠ 0 := by linarith
  have hsq : k ^ 2 - 1 ≠ 0 := by nlinarith
  convert (hasDerivAt_arccoth hk).sub ((hasDerivAt_const k (1 : ℝ)).div (hasDerivAt_id k) hk0) using 1
  · ext t
    rfl
  · simp only [id_eq]
    field_simp
    ring

theorem integrableOn_arccothRemainder_of_weight
    (hw : IntegrableOn (fun k : ℝ => arccoth k / k) (Ioi 1)) :
    IntegrableOn arccothRemainder (Ioi (1 : ℝ)) := by
  refine hw.mono' measurable_arccothRemainder.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (arccothRemainder_nonneg hk)]
  exact arccothRemainder_le_weight hk

theorem integrableOn_Jremainder_integrand {x : ℝ}
    (ha : IntegrableOn arccothRemainder (Ioi (1 : ℝ))) :
    IntegrableOn (fun k : ℝ => Real.sin (x * k) ^ 2 / k * arccothRemainder k) (Ioi 1) := by
  refine ha.mono' ?_ ?_
  · exact (((Real.measurable_sin.comp (measurable_const.mul measurable_id)).pow_const 2).div
      measurable_id |>.mul measurable_arccothRemainder).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    change 1 < k at hk
    have ha0 := arccothRemainder_nonneg hk
    have hk0 : 0 < k := by linarith
    have hs : Real.sin (x * k) ^ 2 / k ≤ 1 := by
      apply (div_le_one hk0).mpr
      exact (Real.sin_sq_le_one _).trans (le_of_lt hk)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ Real.sin (x * k) ^ 2 / k * arccothRemainder k)]
    exact mul_le_of_le_one_left (arccothRemainder_nonneg hk) hs

theorem hasDerivAt_Jremainder_integrand (x : ℝ) {k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (fun x : ℝ => Real.sin (x * k) ^ 2 / k * arccothRemainder k)
      (Real.sin (2 * x * k) * arccothRemainder k) x := by
  convert (((((hasDerivAt_id x).mul_const k).sin).pow 2).div_const k).mul_const
    (arccothRemainder k) using 1
  · ext t
    rfl
  · simp only [id_eq, Nat.cast_ofNat]
    rw [show 2 * x * k = 2 * (x * k) by ring, Real.sin_two_mul]
    field_simp
    ring

theorem hasDerivAt_Jremainder (x : ℝ)
    (ha : IntegrableOn arccothRemainder (Ioi (1 : ℝ))) :
    HasDerivAt Jremainder
      (∫ k in Ioi (1 : ℝ), Real.sin (2 * x * k) * arccothRemainder k) x := by
  apply (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume.restrict (Ioi (1 : ℝ))) (s := univ)
    (F := fun x k : ℝ => Real.sin (x * k) ^ 2 / k * arccothRemainder k) (x₀ := x)
    (bound := arccothRemainder) (F' := fun x k => Real.sin (2 * x * k) * arccothRemainder k)
    (by simp) ?_ (integrableOn_Jremainder_integrand ha) ?_ ?_ ha ?_).2
  · filter_upwards [] with y
    exact (((Real.measurable_sin.comp (measurable_const.mul measurable_id)).pow_const 2).div
      measurable_id |>.mul measurable_arccothRemainder).aestronglyMeasurable
  · exact ((Real.measurable_sin.comp (measurable_const.mul measurable_id)).mul
      measurable_arccothRemainder).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro y _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (arccothRemainder_nonneg hk)]
    exact mul_le_of_le_one_left (arccothRemainder_nonneg hk) (Real.abs_sin_le_one _)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    intro y _
    exact hasDerivAt_Jremainder_integrand y (by have : 1 < k := hk; linarith)

end RoosSeiringer
