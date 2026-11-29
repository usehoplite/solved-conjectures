import Conjectures.RoosSeiringer.Definitions

open scoped BigOperators

noncomputable section

namespace RoosSeiringer

def largeSlope : ℝ := 82172963 / 811620810

def largeH : ℝ := 91072 / 45045

def largeLower (x : ℝ) : ℝ :=
  largeSlope * x - largeH / 2 - (2 + Real.log x) / 2 - 1 / x

theorem log_forty_lt_four : Real.log (40 : ℝ) < 4 := by
  have hsum : (∑ k ∈ Finset.range 6, (4 : ℝ) ^ k / (Nat.factorial k : ℝ)) =
      643 / 15 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp := Real.sum_le_exp_of_nonneg (by norm_num : 0 ≤ (4 : ℝ)) 6
  rw [hsum] at hexp
  apply (Real.log_lt_iff_lt_exp (by norm_num : 0 < (40 : ℝ))).2
  linarith

theorem largeLower_forty_pos : 0 < largeLower 40 := by
  have hlog := log_forty_lt_four
  norm_num [largeLower, largeSlope, largeH]
  linarith

theorem largeLower_forty_le {x : ℝ} (hx : 40 ≤ x) :
    largeLower 40 ≤ largeLower x := by
  have hx0 : 0 < x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (div_pos hx0 (by norm_num : 0 < (40 : ℝ)))
  rw [Real.log_div hx0.ne' (by norm_num : (40 : ℝ) ≠ 0)] at hlog
  have hinv : 1 / x ≤ (1 : ℝ) / 40 := one_div_le_one_div_of_le (by norm_num) hx
  have hgrowth : 0 ≤ (largeSlope - 1 / 80) * (x - 40) :=
    mul_nonneg (by norm_num [largeSlope]) (by linarith)
  unfold largeLower
  nlinarith

theorem largeLower_pos {x : ℝ} (hx : 40 ≤ x) : 0 < largeLower x :=
  lt_of_lt_of_le largeLower_forty_pos (largeLower_forty_le hx)

/-- The analytic estimates are the only remaining inputs to the large-argument bound. -/
theorem F_pos_of_large_estimates {x : ℝ} (hx : 40 ≤ x)
    (hJ : (1 + 2 * largeSlope) / 2 - largeH / (2 * x) ≤ J x)
    (hSi : |Real.pi / 2 - Si (2 * x)| ≤ 1 / x)
    (hCin_nonneg : 0 ≤ Cin (2 * x))
    (hCin : Cin (2 * x) ≤ 2 + Real.log x) : 0 < F x := by
  have hx0 : 0 < x := by linarith
  have hsin0 := sq_nonneg (Real.sin x)
  have hsin1 := Real.sin_sq_le_one x
  have hsincos : |Real.sin x * Real.cos x| ≤ (1 : ℝ) / 2 := by
    apply abs_le.2
    constructor
    · nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x + Real.cos x)]
    · nlinarith [Real.sin_sq_add_cos_sq x, sq_nonneg (Real.sin x - Real.cos x)]
  have hJx : x / 2 + largeSlope * x - largeH / 2 ≤ x * J x := by
    calc
      x / 2 + largeSlope * x - largeH / 2 =
          x * ((1 + 2 * largeSlope) / 2 - largeH / (2 * x)) := by
        field_simp
        <;> ring
      _ ≤ x * J x := mul_le_mul_of_nonneg_left hJ hx0.le
  have hsinx : x / 2 * Real.sin x ^ 2 ≤ x / 2 := by
    simpa using mul_le_mul_of_nonneg_left hsin1 (show 0 ≤ x / 2 by positivity)
  have htail : Real.sin x ^ 2 * (Real.pi / 2 - Si (2 * x)) ≤ 1 / x := by
    calc
      _ ≤ Real.sin x ^ 2 * (1 / x) :=
        mul_le_mul_of_nonneg_left ((le_abs_self _).trans hSi) hsin0
      _ ≤ 1 / x := by
        simpa using mul_le_mul_of_nonneg_right hsin1 (show 0 ≤ 1 / x by positivity)
  have hcin : Real.sin x * Real.cos x * Cin (2 * x) ≤ (2 + Real.log x) / 2 := by
    calc
      _ ≤ 1 / 2 * Cin (2 * x) :=
        mul_le_mul_of_nonneg_right ((le_abs_self _).trans hsincos) hCin_nonneg
      _ ≤ (2 + Real.log x) / 2 := by linarith
  have hlower : largeLower x ≤ F x := by
    unfold largeLower F
    nlinarith only [hJx, hsinx, htail, hcin]
  exact lt_of_lt_of_le (largeLower_pos hx) hlower

end RoosSeiringer
