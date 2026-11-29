import Conjectures.RoosSeiringer.Definitions

open scoped BigOperators

namespace RoosSeiringer

theorem abs_seriesTerm (x : ℝ) (k : ℕ) :
    |seriesTerm x k| = |2 * x| ^ (2 * k) / (Nat.factorial (2 * k) : ℝ) := by
  simp [seriesTerm, abs_div, abs_mul, abs_pow]

theorem hasSum_seriesTerm (x : ℝ) : HasSum (seriesTerm x) (Real.cos (2 * x)) :=
  Real.hasSum_cos (2 * x)

theorem summable_seriesTerm (x : ℝ) : Summable (seriesTerm x) :=
  (hasSum_seriesTerm x).summable

theorem hasSum_abs_seriesTerm (x : ℝ) :
    HasSum (fun k => |seriesTerm x k|) (Real.cosh |2 * x|) := by
  simpa only [abs_seriesTerm] using Real.hasSum_cosh |2 * x|

theorem summable_abs_seriesTerm (x : ℝ) : Summable (fun k => |seriesTerm x k|) :=
  (hasSum_abs_seriesTerm x).summable

theorem summable_abs_seriesTerm_tail (x : ℝ) (N : ℕ) :
    Summable (fun n => |seriesTerm x (n + N)|) :=
  (summable_nat_add_iff N).2 (summable_abs_seriesTerm x)

theorem abs_seriesTerm_succ (x : ℝ) (k : ℕ) :
    |seriesTerm x (k + 1)| =
      |seriesTerm x k| * (2 * x) ^ 2 / ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by
  rw [abs_seriesTerm, abs_seriesTerm]
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
    Nat.factorial_succ, Nat.factorial_succ]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
  rw [show 2 * k + 1 + 1 = 2 * k + 2 by omega, pow_add, sq_abs]
  have hf : (Nat.factorial (2 * k) : ℝ) ≠ 0 := by positivity
  have h₁ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : 2 * (k : ℝ) + 2 ≠ 0 := by positivity
  field_simp
  <;> ring

theorem abs_seriesTerm_succ_le_half {x : ℝ} (hx₀ : 0 ≤ x) (hx₄₀ : x ≤ 40)
    {k : ℕ} (hk : 161 ≤ k) :
    |seriesTerm x (k + 1)| ≤ (1 / 2 : ℝ) * |seriesTerm x k| := by
  rw [abs_seriesTerm_succ]
  have hk' : (161 : ℝ) ≤ k := by exact_mod_cast hk
  have hd : 0 < (2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2) := by positivity
  have hsq : (2 * x) ^ 2 ≤ (80 : ℝ) ^ 2 := by nlinarith
  have hden : (80 : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * ((2 * (k : ℝ) + 1) * (2 * (k : ℝ) + 2)) := by
    nlinarith [sq_nonneg ((k : ℝ) - 161)]
  apply (div_le_iff₀ hd).2
  nlinarith [mul_le_mul_of_nonneg_left (hsq.trans hden) (abs_nonneg (seriesTerm x k))]

theorem abs_seriesTerm_tail_le_geometric {x : ℝ} (hx₀ : 0 ≤ x) (hx₄₀ : x ≤ 40)
    (n : ℕ) :
    |seriesTerm x (n + 161)| ≤
      (1 / 2 : ℝ) ^ n * ((80 : ℝ) ^ 322 / (Nat.factorial 322 : ℝ)) := by
  have hstep : ∀ k < n, |seriesTerm x (k + 1 + 161)| ≤
      (1 / 2 : ℝ) * |seriesTerm x (k + 161)| := by
    intro k _
    simpa only [Nat.add_right_comm k 1 161] using
      abs_seriesTerm_succ_le_half hx₀ hx₄₀ (k := k + 161) (by omega)
  have hgeom := le_geom (u := fun k => |seriesTerm x (k + 161)|)
    (c := (1 / 2 : ℝ)) (by norm_num) n hstep
  have hfirst : |seriesTerm x 161| ≤ (80 : ℝ) ^ 322 / (Nat.factorial 322 : ℝ) := by
    rw [abs_seriesTerm]
    change |2 * x| ^ 322 / (Nat.factorial 322 : ℝ) ≤ _
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_of_nonneg (by positivity : 0 ≤ 2 * x)]
    linarith
  exact hgeom.trans (mul_le_mul_of_nonneg_left hfirst (by positivity))

theorem tsum_abs_seriesTerm_tail_le {x : ℝ} (hx₀ : 0 ≤ x) (hx₄₀ : x ≤ 40) :
    (∑' n : ℕ, |seriesTerm x (n + 161)|) ≤
      2 * (80 : ℝ) ^ 322 / (Nat.factorial 322 : ℝ) := by
  have hgeom := hasSum_geometric_two.mul_right
    ((80 : ℝ) ^ 322 / (Nat.factorial 322 : ℝ))
  have hle := hasSum_le (abs_seriesTerm_tail_le_geometric hx₀ hx₄₀)
    (summable_abs_seriesTerm_tail x 161).hasSum hgeom
  simpa only [mul_div_assoc] using hle

theorem factorial322_bound :
    (22 : ℝ) * 80 ^ 322 * 2 ^ 128 < (Nat.factorial 322 : ℝ) := by
  norm_num

theorem tail_constant_lt_two_zpow :
    (22 : ℝ) * 80 ^ 322 / (Nat.factorial 322 : ℝ) < (2 : ℝ) ^ (-128 : ℤ) := by
  norm_num

end RoosSeiringer
