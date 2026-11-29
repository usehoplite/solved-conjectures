import Conjectures.RoosSeiringer.Definitions

/-!
Algebraic assembly of the entire series in §1 of `PROOF.md`. The analytic
expansions remain explicit `HasSum` hypotheses; `J` retains its integral definition.
-/

open scoped BigOperators

noncomputable section

namespace RoosSeiringer

/-- The even and odd pieces before substituting their series expansions. -/
theorem F_eq_series_parts {x : ℝ} (hx : x ≠ 0) :
    F x =
      Real.pi / 4 * (x * Si (2 * x) - (1 - Real.cos (2 * x))) +
        x / 4 * (Real.cos (2 * x) - 1 + (4 * J x - Real.pi * Si (2 * x)) -
          4 * (-(Real.sin x ^ 2 * Si (2 * x) -
            Real.sin x * Real.cos x * Cin (2 * x)) / x)) := by
  unfold F
  rw [Real.cos_two_mul_eq_one_sub]
  field_simp [hx]
  <;> ring

private theorem assembly_oddCoefficient {k : ℕ} (hk : k ≠ 0)
    (hH : harmonic (2 * k) = oddHarmonic k + harmonic k / 2) :
    oddCoefficient k = 1 + oddHarmonic k / (k : ℝ) -
      4 * harmonic (2 * k) / (2 * (k : ℝ) + 1) := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have hd : 2 * (k : ℝ) + 1 ≠ 0 := by positivity
  unfold oddCoefficient
  rw [hH]
  field_simp [hk', hd]
  <;> ring

/-- Combine the three odd-series inputs and discard the vanishing `k = 1, 2` terms. -/
theorem hasSum_oddSeries_of_hasSum {x j c t : ℝ}
    (hH : ∀ k : ℕ, harmonic (2 * k) = oddHarmonic k + harmonic k / 2)
    (hJ : HasSum (fun n : ℕ =>
      seriesTerm x (n + 1) * oddHarmonic (n + 1) / (n + 1 : ℝ)) j)
    (hC : HasSum (fun n : ℕ =>
      seriesTerm x (n + 1) * harmonic (2 * (n + 1)) / (2 * (n + 1 : ℝ) + 1)) c)
    (hCos : HasSum (fun n : ℕ => seriesTerm x (n + 1)) t) :
    HasSum (fun n : ℕ => seriesTerm x (n + 3) * oddCoefficient (n + 3))
      (t + j - 4 * c) := by
  have h : HasSum (fun n : ℕ => seriesTerm x (n + 1) * oddCoefficient (n + 1))
      (t + j - 4 * c) := by
    refine ((hCos.add hJ).sub (hC.mul_left 4)).congr_fun ?_
    intro n
    rw [assembly_oddCoefficient (Nat.succ_ne_zero n) (hH (n + 1))]
    push_cast
    ring
  have hz : (∑ n ∈ Finset.range 2,
      seriesTerm x (n + 1) * oddCoefficient (n + 1)) = 0 := by
    norm_num [Finset.sum_range_succ, oddCoefficient, oddHarmonic, harmonic]
  have hshift := (hasSum_nat_add_iff' 2).mpr h
  simpa only [hz, sub_zero, Nat.add_assoc, Nat.reduceAdd] using hshift

/-- The four explicit expansions suffice for the integral-to-series bridge.
This theorem does not assert those analytic expansions unconditionally. -/
theorem F_eq_seriesValue_of_hasSum {x : ℝ} (hx : x ≠ 0)
    (hH : ∀ k : ℕ, harmonic (2 * k) = oddHarmonic k + harmonic k / 2)
    (hJ : HasSum (fun n : ℕ =>
      seriesTerm x (n + 1) * oddHarmonic (n + 1) / (n + 1 : ℝ))
      (4 * J x - Real.pi * Si (2 * x)))
    (hC : HasSum (fun n : ℕ =>
      seriesTerm x (n + 1) * harmonic (2 * (n + 1)) / (2 * (n + 1 : ℝ) + 1))
      (-(Real.sin x ^ 2 * Si (2 * x) -
        Real.sin x * Real.cos x * Cin (2 * x)) / x))
    (hCos : HasSum (fun n : ℕ => seriesTerm x (n + 1)) (Real.cos (2 * x) - 1))
    (hEven : HasSum (fun n : ℕ => seriesTerm x (n + 2) * evenCoefficient (n + 2))
      (x * Si (2 * x) - (1 - Real.cos (2 * x)))) :
    F x = seriesValue x := by
  have hOdd := hasSum_oddSeries_of_hasSum hH hJ hC hCos
  rw [seriesValue, hEven.tsum_eq, hOdd.tsum_eq]
  exact F_eq_series_parts hx

end RoosSeiringer
