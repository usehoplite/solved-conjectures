import Conjectures.RoosSeiringer.Definitions
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Positivity

open scoped Topology
open MeasureTheory Filter Set

noncomputable section

namespace RoosSeiringer

theorem Si_eq_integral_sinc (y : ℝ) : Si y = ∫ t in (0 : ℝ)..y, Real.sinc t := by
  apply intervalIntegral.integral_congr_ae
  filter_upwards [ae_neq (0 : ℝ)] with t ht _
  exact (Real.sinc_of_ne_zero ht).symm

theorem hasDerivAt_Si_sinc (y : ℝ) : HasDerivAt Si (Real.sinc y) y := by
  have h := intervalIntegral.integral_hasDerivAt_right
    (Real.continuous_sinc.intervalIntegrable (0 : ℝ) y)
    Real.continuous_sinc.stronglyMeasurable.stronglyMeasurableAtFilter
    Real.continuous_sinc.continuousAt
  convert h using 1
  ext t
  exact Si_eq_integral_sinc t

theorem hasDerivAt_Si {y : ℝ} (hy : y ≠ 0) : HasDerivAt Si (Real.sin y / y) y := by
  simpa [Real.sinc_of_ne_zero hy] using hasDerivAt_Si_sinc y

theorem continuous_Si : Continuous Si :=
  continuous_iff_continuousAt.mpr fun y => (hasDerivAt_Si_sinc y).continuousAt

theorem integrableOn_inv_sq_Ioi_one :
    IntegrableOn (fun k : ℝ => 1 / k ^ 2) (Ioi 1) := by
  simpa [Real.rpow_neg_ofNat, zpow_neg, zpow_ofNat, one_div] using
    (integrableOn_Ioi_rpow_of_lt (a := (-2 : ℝ)) (c := 1) (by norm_num) (by norm_num))

theorem integrableOn_sin_sq_div_sq (x : ℝ) :
    IntegrableOn (fun k : ℝ => Real.sin (x * k) ^ 2 / k ^ 2) (Ioi 1) := by
  refine integrableOn_inv_sq_Ioi_one.mono' ?_ ?_
  · fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity :
      0 ≤ Real.sin (x * k) ^ 2 / k ^ 2)]
    exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)

theorem hasDerivAt_sin_sq_primitive {x k : ℝ} (hx : x ≠ 0) (hk : k ≠ 0) :
    HasDerivAt (fun k : ℝ => x * Si (2 * x * k) - Real.sin (x * k) ^ 2 / k)
      (Real.sin (x * k) ^ 2 / k ^ 2) k := by
  have h1 := (hasDerivAt_Si (show 2 * x * k ≠ 0 by positivity)).comp k
    ((hasDerivAt_id k).const_mul (2 * x))
  have h2 := (((hasDerivAt_id k).const_mul x).sin.pow 2).div (hasDerivAt_id k) hk
  convert (h1.const_mul x).sub h2 using 1
  · ext t
    rfl
  · simp only [id_eq, Nat.cast_ofNat, pow_one]
    rw [show 2 * x * k = 2 * (x * k) by ring, Real.sin_two_mul]
    field_simp
    <;> ring

/-- The sole improper-input hypothesis is the Dirichlet sine-integral limit. -/
theorem integral_sin_sq_div_sq_of_tendsto_Si {x : ℝ} (hx : 0 < x)
    (hSi : Tendsto Si atTop (𝓝 (Real.pi / 2))) :
    (∫ k in Ioi (1 : ℝ), Real.sin (x * k) ^ 2 / k ^ 2) =
      Real.sin x ^ 2 + x * (Real.pi / 2 - Si (2 * x)) := by
  have hb : Tendsto (fun k : ℝ => Real.sin (x * k) ^ 2 / k) atTop (𝓝 0) := by
    apply tendsto_bdd_div_atTop_nhds_zero (b := (0 : ℝ)) (B := 1)
    · filter_upwards [] with k
      exact sq_nonneg _
    · filter_upwards [] with k
      exact Real.sin_sq_le_one _
    · exact tendsto_id
  have hlim : Tendsto (fun k : ℝ => x * Si (2 * x * k) - Real.sin (x * k) ^ 2 / k)
      atTop (𝓝 (x * (Real.pi / 2))) := by
    have ht : Tendsto (fun k : ℝ => 2 * x * k) atTop atTop :=
      (tendsto_const_mul_atTop_of_pos (show 0 < 2 * x by positivity)).2 tendsto_id
    simpa using ((hSi.comp ht).const_mul x).sub hb
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := (1 : ℝ)) (m := x * (Real.pi / 2))
    (fun k hk => hasDerivAt_sin_sq_primitive hx.ne' (by linarith [hk.out]))
    (integrableOn_sin_sq_div_sq x) hlim
  simpa only [mul_one, div_one] using hi.trans (by ring)

end RoosSeiringer
