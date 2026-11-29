module

public import Conjectures.RoosSeiringer.CertificateChecks

set_option exponentiation.threshold 1024

@[expose] public section
namespace RoosSeiringer.Certificate

def seriesError : ℤ := 2^256

theorem scaled_error :
    (intervalScale : ℝ) * (1 / (2 : ℝ)^128) = (seriesError : ℝ) := by
  norm_num [intervalScale, seriesError]

def functionInterval (x : ℚ) : Interval := (finiteInterval x 160).inflate seriesError

theorem functionInterval_contains (x : ℚ) (y : ℝ)
    (herror : |y - partialValue x 160| ≤ 1 / (2 : ℝ)^128) :
    (functionInterval x).Contains y := by
  apply (finiteInterval_contains x 160).inflate
  calc
    (intervalScale : ℝ) * |y - partialValue x 160| ≤
        (intervalScale : ℝ) * (1 / (2 : ℝ)^128) :=
      mul_le_mul_of_nonneg_left herror intervalScale_cast_pos.le
    _ = (seriesError : ℝ) := scaled_error

theorem cells_midpoint_mem (c : Cell) (hc : c ∈ cells) :
    (c.midpoint : ℝ) ∈ Set.Icc (1 : ℝ) 40 := by
  obtain ⟨hl, hr, ho, _⟩ := cells_checks c hc
  have hl' : (1 : ℝ) ≤ c.left := by exact_mod_cast hl
  have hr' : (c.right : ℝ) ≤ 40 := by exact_mod_cast hr
  have ho' : (c.left : ℝ) ≤ c.right := by exact_mod_cast ho
  simp only [Cell.midpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat,
    Set.mem_Icc]
  constructor <;> linarith

/-- The arithmetic certificate becomes a theorem about a real function only
    after its truncation error and local Lipschitz estimates are supplied. -/
theorem compact_positive (f : ℝ → ℝ)
    (herror : ∀ x ∈ Set.Icc (1 : ℝ) 40,
      |f x - partialValue x 160| ≤ 1 / (2 : ℝ)^128)
    (hlipschitz : ∀ a b : ℝ, 1 ≤ a → a ≤ b → b ≤ 40 →
      ∀ x ∈ Set.Icc a b,
        |f x - f ((a+b)/2)| ≤ (14+b/2) * |x-(a+b)/2|) :
    ∀ x ∈ Set.Icc (1 : ℝ) 40, 0 < f x := by
  apply positive_on_cover cells_chain f
  · intro c hc
    obtain ⟨hl, _, ho, hm⟩ := cells_checks c hc
    exact ⟨(by norm_num : (0 : ℚ) ≤ 1).trans hl, ho, hm⟩
  · intro c hc
    rw [← cells_evaluated c hc]
    exact (functionInterval_contains c.midpoint (f c.midpoint)
      (herror c.midpoint (cells_midpoint_mem c hc))).1
  · intro c hc x hx
    obtain ⟨hl, hr, ho, _⟩ := cells_checks c hc
    have hl' : (1 : ℝ) ≤ c.left := by exact_mod_cast hl
    have hr' : (c.right : ℝ) ≤ 40 := by exact_mod_cast hr
    have ho' : (c.left : ℝ) ≤ c.right := by exact_mod_cast ho
    simpa only [Cell.midpoint, Rat.cast_div, Rat.cast_add, Rat.cast_ofNat] using
      hlipschitz c.left c.right hl' ho' hr' x hx

end RoosSeiringer.Certificate
