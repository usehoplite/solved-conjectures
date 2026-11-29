import Conjectures.RoosSeiringer.Definitions
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace RoosSeiringer

/-- The finite polynomial moment used in equation (4). -/
theorem integral_sum_even_powers (n : ℕ) :
    (∫ u in (0 : ℝ)..1, ∑ j ∈ Finset.range n, u ^ (2 * j)) = oddHarmonic n := by
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (continuous_id.pow (2 * j)).intervalIntegrable 0 1)]
  simp [oddHarmonic, intervalIntegral.integral_pow]

theorem one_sub_pow_even_div_one_sub_sq (n : ℕ) {u : ℝ}
    (hu : u ≠ 1) (hu' : u ≠ -1) :
    (1 - u ^ (2 * n)) / (1 - u ^ 2) = ∑ j ∈ Finset.range n, u ^ (2 * j) := by
  apply (div_eq_iff (sub_ne_zero.mpr (sq_ne_one_iff.mpr ⟨hu, hu'⟩).symm)).2
  simpa only [← pow_mul] using (geom_sum_mul_neg (u ^ 2) n).symm

theorem one_sub_pow_even_div_one_sub_sq_ae (n : ℕ) :
    (fun u : ℝ => (1 - u ^ (2 * n)) / (1 - u ^ 2)) =ᵐ[volume]
      (fun u => ∑ j ∈ Finset.range n, u ^ (2 * j)) := by
  filter_upwards [volume.ae_ne (1 : ℝ), volume.ae_ne (-1 : ℝ)] with u hu hu'
  exact one_sub_pow_even_div_one_sub_sq n hu hu'

theorem intervalIntegrable_one_sub_pow_even_div_one_sub_sq (n : ℕ) :
    IntervalIntegrable (fun u : ℝ => (1 - u ^ (2 * n)) / (1 - u ^ 2))
      volume 0 1 := by
  have h : Continuous (fun u : ℝ => ∑ j ∈ Finset.range n, u ^ (2 * j)) := by
    fun_prop
  exact (h.intervalIntegrable 0 1).congr_ae
    (ae_restrict_of_ae (one_sub_pow_even_div_one_sub_sq_ae n).symm)

/-- The quotient is replaced by its polynomial away from its null endpoints. -/
theorem integral_one_sub_pow_even_div_one_sub_sq (n : ℕ) :
    (∫ u in (0 : ℝ)..1, (1 - u ^ (2 * n)) / (1 - u ^ 2)) = oddHarmonic n := by
  calc
    _ = ∫ u in (0 : ℝ)..1, ∑ j ∈ Finset.range n, u ^ (2 * j) := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [one_sub_pow_even_div_one_sub_sq_ae n] with u hu
      exact fun _ => hu
    _ = oddHarmonic n := integral_sum_even_powers n

theorem integral_sum_powers (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range n, t ^ j) = harmonic n := by
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => (continuous_id.pow j).intervalIntegrable 0 1)]
  simp [harmonic, intervalIntegral.integral_pow]

theorem integral_sum_one_sub_powers (n : ℕ) :
    (∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range n, (1 - t) ^ j) = harmonic n := by
  calc
    _ = ∫ t in (0 : ℝ)..1, ∑ j ∈ Finset.range n, t ^ j := by
      simpa using intervalIntegral.integral_comp_sub_left
        (fun t : ℝ => ∑ j ∈ Finset.range n, t ^ j) (a := 0) (b := 1) 1
    _ = harmonic n := integral_sum_powers n

theorem pow_sub_one_add_one_sub_pow_div_eq (n : ℕ) {t : ℝ} (ht : t ≠ 0) :
    (t ^ (n + 1) - 1 + (1 - t) ^ (n + 1)) / t =
      t ^ n - ∑ j ∈ Finset.range (n + 1), (1 - t) ^ j := by
  apply (div_eq_iff ht).2
  have h := geom_sum_mul_neg (1 - t) (n + 1)
  simp only [sub_sub_cancel] at h
  rw [pow_succ, sub_mul]
  linarith

theorem pow_sub_one_add_one_sub_pow_div_ae (n : ℕ) :
    (fun t : ℝ => (t ^ (n + 1) - 1 + (1 - t) ^ (n + 1)) / t) =ᵐ[volume]
      (fun t => t ^ n - ∑ j ∈ Finset.range (n + 1), (1 - t) ^ j) := by
  filter_upwards [volume.ae_ne (0 : ℝ)] with t ht
  exact pow_sub_one_add_one_sub_pow_div_eq n ht

theorem intervalIntegrable_pow_sub_one_add_one_sub_pow_div (n : ℕ) :
    IntervalIntegrable
      (fun t : ℝ => (t ^ (n + 1) - 1 + (1 - t) ^ (n + 1)) / t) volume 0 1 := by
  have h : Continuous
      (fun t : ℝ => t ^ n - ∑ j ∈ Finset.range (n + 1), (1 - t) ^ j) := by
    fun_prop
  exact (h.intervalIntegrable 0 1).congr_ae
    (ae_restrict_of_ae (pow_sub_one_add_one_sub_pow_div_ae n).symm)

/-- The general moment behind equation (6); its value is `-H_n`, not `-H_(n+1)`. -/
theorem integral_pow_sub_one_add_one_sub_pow_div (n : ℕ) :
    (∫ t in (0 : ℝ)..1, (t ^ (n + 1) - 1 + (1 - t) ^ (n + 1)) / t) =
      -harmonic n := by
  have h : Continuous (fun t : ℝ => ∑ j ∈ Finset.range (n + 1), (1 - t) ^ j) := by
    fun_prop
  calc
    _ = ∫ t in (0 : ℝ)..1, t ^ n - ∑ j ∈ Finset.range (n + 1), (1 - t) ^ j := by
      apply intervalIntegral.integral_congr_ae
      filter_upwards [pow_sub_one_add_one_sub_pow_div_ae n] with t ht
      exact fun _ => ht
    _ = (1 : ℝ) / (n + 1) - harmonic (n + 1) := by
      rw [intervalIntegral.integral_sub ((continuous_id.pow n).intervalIntegrable 0 1)
        (h.intervalIntegrable 0 1), integral_sum_one_sub_powers]
      simp
    _ = -harmonic n := by
      simp only [harmonic, Finset.sum_range_succ]
      ring

end RoosSeiringer
