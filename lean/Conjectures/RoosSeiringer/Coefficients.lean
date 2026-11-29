import Conjectures.RoosSeiringer.Definitions

open scoped BigOperators

namespace RoosSeiringer

@[simp] theorem harmonic_zero : harmonic 0 = 0 := by simp [harmonic]

@[simp] theorem oddHarmonic_zero : oddHarmonic 0 = 0 := by simp [oddHarmonic]

theorem harmonic_succ (k : ℕ) :
    harmonic (k + 1) = harmonic k + 1 / ((k : ℝ) + 1) := by
  simp [harmonic, Finset.sum_range_succ]

theorem oddHarmonic_succ (k : ℕ) :
    oddHarmonic (k + 1) = oddHarmonic k + 1 / (2 * (k : ℝ) + 1) := by
  simp [oddHarmonic, Finset.sum_range_succ]

theorem harmonic_nonneg (k : ℕ) : 0 ≤ harmonic k := by
  unfold harmonic
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem oddHarmonic_nonneg (k : ℕ) : 0 ≤ oddHarmonic k := by
  unfold oddHarmonic
  exact Finset.sum_nonneg fun _ _ => by positivity

theorem harmonic_monotone : Monotone harmonic := by
  apply monotone_nat_of_le_succ
  intro k
  rw [harmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem oddHarmonic_monotone : Monotone oddHarmonic := by
  apply monotone_nat_of_le_succ
  intro k
  rw [oddHarmonic_succ]
  exact le_add_of_nonneg_right (by positivity)

theorem one_le_harmonic {k : ℕ} (hk : 1 ≤ k) : 1 ≤ harmonic k := by
  have h := harmonic_monotone hk
  simpa [harmonic, Finset.sum_range_succ] using h

theorem one_le_oddHarmonic {k : ℕ} (hk : 1 ≤ k) : 1 ≤ oddHarmonic k := by
  have h := oddHarmonic_monotone hk
  simpa [oddHarmonic, Finset.sum_range_succ] using h

theorem harmonic_two_mul (k : ℕ) :
    harmonic (2 * k) = oddHarmonic k + harmonic k / 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      harmonic_succ, harmonic_succ, oddHarmonic_succ, harmonic_succ, ih]
    push_cast
    have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
    have h₂ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
    have h₃ : 2 * (k : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

@[simp] theorem oddCoefficient_one : oddCoefficient 1 = 0 := by
  norm_num [oddCoefficient, harmonic, oddHarmonic, Finset.sum_range_succ]

@[simp] theorem oddCoefficient_two : oddCoefficient 2 = 0 := by
  norm_num [oddCoefficient, harmonic, oddHarmonic, Finset.sum_range_succ]

@[simp] theorem oddCoefficient_three : oddCoefficient 3 = 1 / 9 := by
  norm_num [oddCoefficient, harmonic, oddHarmonic, Finset.sum_range_succ]

theorem oddCoefficient_alt {k : ℕ} (hk : 1 ≤ k) :
    oddCoefficient k = 1 + oddHarmonic k / k - 4 * harmonic (2 * k) / (2 * k + 1) := by
  rw [oddCoefficient, harmonic_two_mul]
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h₂ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

theorem oddCoefficient_succ_sub {k : ℕ} (hk : 1 ≤ k) :
    oddCoefficient (k + 1) - oddCoefficient k =
      ((4 * (k : ℝ) ^ 2 + 4 * k) * harmonic k +
        (4 * (k : ℝ) ^ 2 - 3) * oddHarmonic k - 6 * (k : ℝ) ^ 2 - 3 * k) /
        ((k : ℝ) * (k + 1) * (2 * k + 1) * (2 * k + 3)) := by
  rw [oddCoefficient, oddCoefficient, harmonic_succ, oddHarmonic_succ]
  push_cast
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have h₁ : (k : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  have h₃ : 2 * ((k : ℝ) + 1) + 1 ≠ 0 := by positivity
  have h₄ : 2 * (k : ℝ) + 3 ≠ 0 := by positivity
  field_simp
  ring

theorem oddCoefficient_le_succ {k : ℕ} (hk : 1 ≤ k) :
    oddCoefficient k ≤ oddCoefficient (k + 1) := by
  apply sub_nonneg.mp
  rw [oddCoefficient_succ_sub hk]
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hH := one_le_harmonic hk
  have hO := one_le_oddHarmonic hk
  have h₂ : 0 ≤ (4 * (k : ℝ) ^ 2 - 3) * (oddHarmonic k - 1) :=
    mul_nonneg (by nlinarith) (by linarith)
  have h₁ : 0 ≤ (4 * (k : ℝ) ^ 2 + 4 * k) * (harmonic k - 1) :=
    mul_nonneg (by positivity) (by linarith)
  apply div_nonneg _ (by positivity)
  nlinarith [sq_nonneg ((k : ℝ) - 1)]

theorem oddCoefficient_mono {k l : ℕ} (hk : 1 ≤ k) (hkl : k ≤ l) :
    oddCoefficient k ≤ oddCoefficient l := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkl
  clear hkl
  induction d with
  | zero => simp
  | succ d ih =>
    exact ih.trans (oddCoefficient_le_succ (by omega))

theorem oddCoefficient_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ oddCoefficient k := by
  simpa using oddCoefficient_mono (k := 1) (by omega) hk

theorem oddCoefficient_lower {k : ℕ} (hk : 3 ≤ k) : 1 / 9 ≤ oddCoefficient k := by
  simpa using oddCoefficient_mono (k := 3) (by omega) hk

theorem oddCoefficient_lt_one {k : ℕ} (hk : 1 ≤ k) : oddCoefficient k < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hH := one_le_harmonic hk
  have hO := oddHarmonic_nonneg k
  have h₁ : 0 ≤ (2 * (k : ℝ) - 1) * oddHarmonic k / ((k : ℝ) * (2 * k + 1)) :=
    div_nonneg (mul_nonneg (by linarith) hO) (by positivity)
  have h₂ : 0 < 2 * harmonic k / (2 * (k : ℝ) + 1) := by positivity
  unfold oddCoefficient
  linarith

@[simp] theorem evenCoefficient_one : evenCoefficient 1 = 0 := by
  norm_num [evenCoefficient]

theorem evenCoefficient_nonneg {k : ℕ} (hk : 1 ≤ k) : 0 ≤ evenCoefficient k := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  exact div_nonneg (by linarith) (by linarith)

theorem evenCoefficient_lt_one {k : ℕ} (hk : 1 ≤ k) : evenCoefficient k < 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  apply (div_lt_one (by linarith : 0 < 2 * (k : ℝ) - 1)).2
  linarith

theorem evenCoefficient_lower {k : ℕ} (hk : 2 ≤ k) : 1 / 3 ≤ evenCoefficient k := by
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  apply (le_div_iff₀ (by linarith : 0 < 2 * (k : ℝ) - 1)).2
  linarith

end RoosSeiringer
