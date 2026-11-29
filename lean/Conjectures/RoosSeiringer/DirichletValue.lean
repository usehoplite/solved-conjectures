import Conjectures.RoosSeiringer.Definitions
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Set
open scoped BigOperators Topology Real FourierTransform

noncomputable section
namespace RoosSeiringer

private def dirichletCosSum (n : ℕ) (t : ℝ) : ℝ :=
  1 + 2 * ∑ k ∈ Finset.range n, Real.cos (2 * ((k : ℝ) + 1) * t)

private theorem sin_odd_mul_eq (n : ℕ) (t : ℝ) :
    Real.sin ((2 * (n : ℝ) + 1) * t) = Real.sin t * dirichletCosSum n t := by
  induction n with
  | zero => simp [dirichletCosSum]
  | succ n ih =>
    have h := Real.sin_sub_sin (x := (2 * ((n : ℝ) + 1) + 1) * t)
      (y := (2 * (n : ℝ) + 1) * t)
    rw [show ((2 * ((n : ℝ) + 1) + 1) * t - (2 * (n : ℝ) + 1) * t) / 2 = t by ring,
      show ((2 * ((n : ℝ) + 1) + 1) * t + (2 * (n : ℝ) + 1) * t) / 2 =
        2 * ((n : ℝ) + 1) * t by ring] at h
    simp only [dirichletCosSum, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one] at ih ⊢
    nlinarith

private theorem continuous_dirichletCosSum (n : ℕ) : Continuous (dirichletCosSum n) := by
  unfold dirichletCosSum
  fun_prop

private theorem integral_dirichletCosSum (n : ℕ) :
    (∫ t in (0 : ℝ)..Real.pi / 2, dirichletCosSum n t) = Real.pi / 2 := by
  have hcos (k : ℕ) :
      (∫ t in (0 : ℝ)..Real.pi / 2, Real.cos (2 * ((k : ℝ) + 1) * t)) = 0 := by
    rw [intervalIntegral.integral_comp_mul_left Real.cos (by positivity), integral_cos]
    rw [show 2 * ((k : ℝ) + 1) * (Real.pi / 2) = (k + 1 : ℕ) * Real.pi by push_cast; ring]
    rw [Real.sin_nat_mul_pi]
    simp
  unfold dirichletCosSum
  rw [intervalIntegral.integral_add intervalIntegrable_const
    ((show Continuous (fun t : ℝ => 2 * ∑ k ∈ Finset.range n,
      Real.cos (2 * ((k : ℝ) + 1) * t)) by fun_prop).intervalIntegrable _ _)]
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_finsetSum (fun (k : ℕ) _ => (by fun_prop :
      Continuous (fun t : ℝ => Real.cos (2 * ((k : ℝ) + 1) * t))).intervalIntegrable _ _)]
  simp [hcos]

private theorem sin_pos_half_pi {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) (Real.pi / 2)) :
    0 < Real.sin t :=
  Real.sin_pos_of_pos_of_lt_pi ht.1 (lt_of_le_of_lt ht.2 (by linarith [Real.pi_pos]))

private theorem dirichlet_quotient_eq {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (Real.pi / 2)) (n : ℕ) :
    Real.sin ((2 * (n : ℝ) + 1) * t) / Real.sin t = dirichletCosSum n t := by
  apply (div_eq_iff (sin_pos_half_pi ht).ne').2
  rw [sin_odd_mul_eq]
  ring

private theorem inv_sub_inv_sin_bound {t : ℝ}
    (ht : t ∈ Ioc (0 : ℝ) (Real.pi / 2)) : ‖1 / t - 1 / Real.sin t‖ ≤ 1 := by
  have ht0 := ht.1
  have ht2 : t ≤ 2 := by linarith [ht.2, Real.pi_le_four]
  have hs := sin_pos_half_pi ht
  have hc := Real.sin_ge_sub_cube ht0.le
  have hcube : t ^ 3 ≤ 4 * t := by
    nlinarith [mul_nonneg (mul_nonneg ht0.le (by linarith : 0 ≤ t + 2))
      (by linarith : 0 ≤ 2 - t)]
  have hcube' : t ^ 3 ≤ 2 * t ^ 2 := by
    nlinarith [mul_nonneg (sq_nonneg t) (by linarith : 0 ≤ 2 - t)]
  have hlinear : t / 3 ≤ Real.sin t := by linarith
  have herr : t - Real.sin t ≤ t ^ 2 / 3 := by linarith
  have hprod : t ^ 2 / 3 ≤ t * Real.sin t := by
    nlinarith [mul_le_mul_of_nonneg_left hlinear ht0.le]
  have hnonpos : 1 / t - 1 / Real.sin t ≤ 0 := by
    exact sub_nonpos.mpr (one_div_le_one_div_of_le hs (Real.sin_le ht0.le))
  rw [Real.norm_eq_abs, abs_of_nonpos hnonpos, neg_sub]
  simp only [one_div]
  rw [inv_sub_inv hs.ne' ht0.ne', div_le_iff₀ (mul_pos hs ht0)]
  nlinarith

private theorem integrableOn_inv_sub_inv_sin :
    IntegrableOn (fun t : ℝ => 1 / t - 1 / Real.sin t) (Ioc 0 (Real.pi / 2)) := by
  apply Integrable.of_bound (by fun_prop) 1
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact inv_sub_inv_sin_bound ht

private theorem tendsto_integral_sin_mul_odd {f : ℝ → ℝ} (hf : Integrable f) :
    Tendsto (fun n : ℕ => ∫ t : ℝ, Real.sin ((2 * (n : ℝ) + 1) * t) * f t)
      atTop (𝓝 0) := by
  have hn : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun n => by nlinarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have hw := hn.atTop_div_const (show 0 < 2 * Real.pi by positivity)
  have hw' : Tendsto (fun n : ℕ => -((2 * (n : ℝ) + 1) / (2 * Real.pi)))
      atTop (cocompact ℝ) :=
    (tendsto_neg_atTop_atBot.comp hw).mono_right atBot_le_cocompact
  have hF := (Real.tendsto_integral_exp_smul_cocompact (fun t => (f t : ℂ))).comp hw'
  have hI := Complex.continuous_im.continuousAt.tendsto.comp hF
  have heq (n : ℕ) :
      (∫ t : ℝ, 𝐞 (-(t * (-((2 * (n : ℝ) + 1) / (2 * Real.pi))))) • (f t : ℂ)).im =
        ∫ t : ℝ, Real.sin ((2 * (n : ℝ) + 1) * t) * f t := by
    have hi : Integrable (fun t : ℝ =>
        𝐞 (-(t * (-((2 * (n : ℝ) + 1) / (2 * Real.pi))))) • (f t : ℂ)) := by
      simpa only [Real.inner_apply] using
        (Real.fourierIntegral_convergent_iff (μ := volume) (f := fun t => (f t : ℂ))
          (-((2 * (n : ℝ) + 1) / (2 * Real.pi)))).2 hf.ofReal
    change (RCLike.im : ℂ → ℝ) _ = _
    rw [← integral_im hi]
    apply integral_congr_ae
    filter_upwards [] with t
    change (𝐞 (-(t * (-((2 * (n : ℝ) + 1) / (2 * Real.pi))))) • (f t : ℂ)).im = _
    have harg : 2 * Real.pi * (-(t * (-((2 * (n : ℝ) + 1) / (2 * Real.pi))))) =
        (2 * (n : ℝ) + 1) * t := by field_simp
    simp only [Circle.smul_def, Real.fourierChar_apply, harg, smul_eq_mul]
    simp [Complex.mul_im, Complex.exp_im]
  simpa only [Function.comp_def, heq, Complex.zero_im] using hI

private theorem Si_mul_half_pi (c : ℝ) (hc : c ≠ 0) :
    Si (c * (Real.pi / 2)) = ∫ t in (0 : ℝ)..Real.pi / 2, Real.sin (c * t) / t := by
  calc
    Si (c * (Real.pi / 2)) =
        c * ∫ t in (0 : ℝ)..Real.pi / 2, Real.sin (c * t) / (c * t) := by
      simpa only [Si, mul_zero, smul_eq_mul] using
        (intervalIntegral.smul_integral_comp_mul_left (fun t : ℝ => Real.sin t / t)
          (a := 0) (b := Real.pi / 2) c).symm
    _ = ∫ t in (0 : ℝ)..Real.pi / 2, Real.sin (c * t) / t := by
      rw [← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t ht
      by_cases ht0 : t = 0
      · simp [ht0]
      · field_simp

private theorem Si_odd_mul_half_pi_eq (n : ℕ) :
    Si ((2 * (n : ℝ) + 1) * (Real.pi / 2)) = Real.pi / 2 +
      ∫ t in (0 : ℝ)..Real.pi / 2,
        Real.sin ((2 * (n : ℝ) + 1) * t) * (1 / t - 1 / Real.sin t) := by
  have hw : IntervalIntegrable (fun t : ℝ => 1 / t - 1 / Real.sin t)
      volume 0 (Real.pi / 2) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity)).2
      integrableOn_inv_sub_inv_sin
  have hs := hw.continuousOn_mul (g := fun t : ℝ => Real.sin ((2 * (n : ℝ) + 1) * t))
    (by fun_prop)
  rw [Si_mul_half_pi _ (by positivity)]
  calc
    (∫ t in (0 : ℝ)..Real.pi / 2, Real.sin ((2 * (n : ℝ) + 1) * t) / t) =
        ∫ t in (0 : ℝ)..Real.pi / 2, dirichletCosSum n t +
          Real.sin ((2 * (n : ℝ) + 1) * t) * (1 / t - 1 / Real.sin t) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [] with t ht
      have ht' : t ∈ Ioc (0 : ℝ) (Real.pi / 2) := by
        simpa only [uIoc_of_le (show (0 : ℝ) ≤ Real.pi / 2 by positivity)] using ht
      rw [← dirichlet_quotient_eq ht' n]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_add ((continuous_dirichletCosSum n).intervalIntegrable _ _) hs,
        integral_dirichletCosSum]

/-- The sine integral has value `π / 2` along the odd half-period cutoffs. -/
theorem tendsto_Si_odd_mul_pi_div_two :
    Tendsto (fun n : ℕ => Si ((2 * (n : ℝ) + 1) * (Real.pi / 2)))
      atTop (𝓝 (Real.pi / 2)) := by
  let f : ℝ → ℝ := (Ioc (0 : ℝ) (Real.pi / 2)).indicator
    (fun t => 1 / t - 1 / Real.sin t)
  have hf : Integrable f :=
    (integrable_indicator_iff measurableSet_Ioc).2 integrableOn_inv_sub_inv_sin
  have heq (n : ℕ) :
      (∫ t : ℝ, Real.sin ((2 * (n : ℝ) + 1) * t) * f t) =
        ∫ t in (0 : ℝ)..Real.pi / 2,
          Real.sin ((2 * (n : ℝ) + 1) * t) * (1 / t - 1 / Real.sin t) := by
    rw [intervalIntegral.integral_of_le (by positivity), ← integral_indicator measurableSet_Ioc]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : t ∈ Ioc (0 : ℝ) (Real.pi / 2) <;> simp [f, ht]
  have h := (tendsto_const_nhds (x := Real.pi / 2)).add (tendsto_integral_sin_mul_odd hf)
  simpa only [heq, ← Si_odd_mul_half_pi_eq, add_zero] using h

end RoosSeiringer
