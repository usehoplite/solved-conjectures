module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

public section

open MeasureTheory Filter Set
open scoped Topology

noncomputable section

namespace RoosSeiringer

theorem integrableOn_one_div_pow_Ioi {p : ℕ} (hp : 2 ≤ p) :
    IntegrableOn (fun k : ℝ => 1 / k ^ p) (Ioi 1) := by
  have hp' : -(p : ℝ) < -1 := by exact_mod_cast (show -(p : ℤ) < -1 by omega)
  simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, one_div] using
    (integrableOn_Ioi_rpow_of_lt hp' zero_lt_one)

theorem integral_one_div_pow_Ioi {p : ℕ} (hp : 2 ≤ p) :
    (∫ k : ℝ in Ioi 1, 1 / k ^ p) = 1 / ((p : ℝ) - 1) := by
  have hp' : -(p : ℝ) < -1 := by exact_mod_cast (show -(p : ℤ) < -1 by omega)
  have h := integral_Ioi_rpow_of_lt hp' (c := 1) zero_lt_one
  simp only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, Real.one_rpow] at h
  simpa only [one_div, show -(p : ℝ) + 1 = -((p : ℝ) - 1) by ring,
    div_neg, neg_div, neg_neg] using h

theorem integrableOn_cos_div_pow_Ioi {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    IntegrableOn (fun k : ℝ => Real.cos (2 * x * k) / k ^ p) (Ioi 1) := by
  have hm : AEStronglyMeasurable (fun k : ℝ => Real.cos (2 * x * k))
      (volume.restrict (Ioi 1)) :=
    (Real.continuous_cos.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  simpa only [IntegrableOn, mul_one_div] using
    (integrableOn_one_div_pow_Ioi hp).bdd_mul hm
      (Eventually.of_forall fun k => by
        simpa only [Real.norm_eq_abs] using Real.abs_cos_le_one (2 * x * k))

theorem integrableOn_sin_div_pow_Ioi {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    IntegrableOn (fun k : ℝ => Real.sin (2 * x * k) / k ^ p) (Ioi 1) := by
  have hm : AEStronglyMeasurable (fun k : ℝ => Real.sin (2 * x * k))
      (volume.restrict (Ioi 1)) :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).aestronglyMeasurable
  simpa only [IntegrableOn, mul_one_div] using
    (integrableOn_one_div_pow_Ioi hp).bdd_mul hm
      (Eventually.of_forall fun k => by
        simpa only [Real.norm_eq_abs] using Real.abs_sin_le_one (2 * x * k))

theorem abs_integral_sin_div_pow_Ioi_le {p : ℕ} (hp : 2 ≤ p) (x : ℝ) :
    |∫ k : ℝ in Ioi 1, Real.sin (2 * x * k) / k ^ p| ≤ 1 / ((p : ℝ) - 1) := by
  rw [← integral_one_div_pow_Ioi hp, ← Real.norm_eq_abs]
  apply norm_integral_le_of_norm_le (integrableOn_one_div_pow_Ioi hp)
  filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with k hk
  have hk0 : 0 ≤ k := le_of_lt (lt_trans zero_lt_one hk)
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (pow_nonneg hk0 p)]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (pow_nonneg hk0 p)

private theorem hasDerivAt_one_div_pow {p : ℕ} {k : ℝ} (hk : k ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 / t ^ p) (-(p : ℝ) / k ^ (p + 1)) k := by
  have h := Real.hasDerivAt_rpow_const (p := -(p : ℝ)) (Or.inl hk)
  rw [show -(p : ℝ) - 1 = -((p + 1 : ℕ) : ℝ) by push_cast; ring] at h
  simpa only [Real.rpow_neg_natCast, zpow_neg, zpow_natCast, one_div,
    div_eq_mul_inv, one_mul] using h

/-- Integration by parts retains the endpoint at `1`; the endpoint at infinity vanishes. -/
theorem integral_cos_div_pow_Ioi_eq {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) :
    (∫ k : ℝ in Ioi 1, Real.cos (2 * x * k) / k ^ p) =
      -Real.sin (2 * x) / (2 * x) +
        (p : ℝ) / (2 * x) * ∫ k : ℝ in Ioi 1, Real.sin (2 * x * k) / k ^ (p + 1) := by
  let f (k : ℝ) := 1 / k ^ p
  let f' (k : ℝ) := -(p : ℝ) / k ^ (p + 1)
  let g (k : ℝ) := Real.sin (2 * x * k) / (2 * x)
  let g' (k : ℝ) := Real.cos (2 * x * k)
  have h2x : 2 * x ≠ 0 := ne_of_gt (mul_pos (by norm_num) hx)
  have hf (k : ℝ) (hk : k ∈ Ioi 1) : HasDerivAt f (f' k) k :=
    hasDerivAt_one_div_pow (ne_of_gt (lt_trans zero_lt_one hk))
  have hg (k : ℝ) (_ : k ∈ Ioi 1) : HasDerivAt g (g' k) k := by
    simpa only [g, g', id_eq, mul_one, mul_div_cancel_right₀ _ h2x] using
      (((hasDerivAt_id k).const_mul (2 * x)).sin.div_const (2 * x))
  have hi1 : IntegrableOn (f * g') (Ioi 1) := by
    simpa only [f, g', Pi.mul_def, one_div_mul_eq_div] using
      integrableOn_cos_div_pow_Ioi hp x
  have heq : f' * g = fun k => (-(p : ℝ) / (2 * x)) *
      (Real.sin (2 * x * k) / k ^ (p + 1)) := by
    funext k
    dsimp [f', g]
    ring
  have hi2 : IntegrableOn (f' * g) (Ioi 1) := by
    rw [heq]
    exact (integrableOn_sin_div_pow_Ioi (by omega : 2 ≤ p + 1) x).const_mul _
  have hfc : ContinuousAt f 1 :=
    continuousAt_const.div (continuousAt_id.pow p) (by simp)
  have hgc : Continuous g :=
    (Real.continuous_sin.comp (continuous_const.mul continuous_id)).div_const _
  have hzero : Tendsto (f * g) (𝓝[>] (1 : ℝ)) (𝓝 (Real.sin (2 * x) / (2 * x))) := by
    have ht : Tendsto (f * g) (𝓝[>] (1 : ℝ)) (𝓝 ((f * g) 1)) :=
      (hfc.mul hgc.continuousAt).continuousWithinAt
    simpa only [f, g, Pi.mul_apply, one_pow, div_one, one_mul, mul_one] using
      ht
  have hlim : Tendsto f atTop (𝓝 0) := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
    simpa only [f, Real.rpow_neg_natCast, zpow_neg, zpow_natCast, one_div] using
      tendsto_rpow_neg_atTop hp0
  have hbound : ∀ᶠ k in atTop, |g k| ≤ 1 / (2 * x) :=
    Eventually.of_forall fun k => by
      dsimp [g]
      rw [abs_div, abs_of_pos (mul_pos (by norm_num) hx)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by positivity)
  have hinfty : Tendsto (f * g) atTop (𝓝 0) := by
    simpa only [Pi.mul_def, mul_comm] using bdd_le_mul_tendsto_zero' _ hbound hlim
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hf hg hi1 hi2 hzero hinfty
  change (∫ k : ℝ in Ioi 1, f k * g' k) =
    0 - Real.sin (2 * x) / (2 * x) - ∫ k : ℝ in Ioi 1, (f' * g) k at h
  rw [heq, integral_const_mul] at h
  simpa only [f, g', one_div_mul_eq_div, zero_sub, neg_div, sub_neg_eq_add,
    neg_mul] using h

/-- Uniform oscillatory decay for every inverse-power weight used in the large-`x` bound. -/
theorem abs_integral_cos_div_pow_Ioi_le {p : ℕ} (hp : 2 ≤ p) {x : ℝ} (hx : 0 < x) :
    |∫ k : ℝ in Ioi 1, Real.cos (2 * x * k) / k ^ p| ≤ 1 / x := by
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have h2x : 0 < 2 * x := by positivity
  have hs : |∫ k : ℝ in Ioi 1, Real.sin (2 * x * k) / k ^ (p + 1)| ≤
      1 / (p : ℝ) := by
    simpa only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right] using
      abs_integral_sin_div_pow_Ioi_le (by omega : 2 ≤ p + 1) x
  rw [integral_cos_div_pow_Ioi_eq hp hx]
  calc
    _ ≤ |-Real.sin (2 * x) / (2 * x)| +
        |(p : ℝ) / (2 * x) * ∫ k : ℝ in Ioi 1, Real.sin (2 * x * k) / k ^ (p + 1)| :=
      abs_add_le _ _
    _ = |Real.sin (2 * x)| / (2 * x) + (p : ℝ) / (2 * x) *
        |∫ k : ℝ in Ioi 1, Real.sin (2 * x * k) / k ^ (p + 1)| := by
      rw [abs_div, abs_neg, abs_of_pos h2x, abs_mul,
        abs_of_pos (div_pos hp0 h2x)]
    _ ≤ 1 / (2 * x) + (p : ℝ) / (2 * x) * (1 / (p : ℝ)) :=
      add_le_add (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) h2x.le)
        (mul_le_mul_of_nonneg_left hs (div_nonneg hp0.le h2x.le))
    _ = 1 / x := by field_simp; ring

end RoosSeiringer
