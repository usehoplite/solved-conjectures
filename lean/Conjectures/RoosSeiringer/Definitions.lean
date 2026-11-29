module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section

open scoped BigOperators
open MeasureTheory

noncomputable section

namespace RoosSeiringer

/-- The logarithmic weight in the source kernel, used only for `1 < k`. -/
def arccoth (k : ℝ) : ℝ := Real.log ((k + 1) / (k - 1)) / 2

def J (x : ℝ) : ℝ :=
  ∫ k in Set.Ioi (1 : ℝ), Real.sin (x * k) ^ 2 / k * arccoth k

def Si (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, Real.sin t / t

def Cin (y : ℝ) : ℝ := ∫ t in (0 : ℝ)..y, (1 - Real.cos t) / t

def F (x : ℝ) : ℝ :=
  x * J x - (x + Real.pi) / 2 * Real.sin x ^ 2 +
    Real.sin x ^ 2 * Si (2 * x) - Real.sin x * Real.cos x * Cin (2 * x)

/-- The scalar kernel in Lemma 5.1, before the source's positive scaling. -/
def kernel (x : ℝ) : ℝ :=
  4 * J x / (Real.pi * x) - 2 * Real.sin x ^ 2 / (Real.pi * x) -
    2 * Real.sin x ^ 2 / x ^ 2 +
    4 * Real.sin x / (Real.pi * x ^ 2) *
      (Real.sin x * Si (2 * x) - Real.cos x * Cin (2 * x))

def radialKernel (r μ : ℝ) : ℝ :=
  (Real.sqrt μ)⁻¹ * kernel (Real.sqrt μ * r)

def harmonic (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 1 / ((j : ℝ) + 1)

def oddHarmonic (k : ℕ) : ℝ := ∑ j ∈ Finset.range k, 1 / (2 * (j : ℝ) + 1)

def evenCoefficient (k : ℕ) : ℝ := ((k : ℝ) - 1) / (2 * (k : ℝ) - 1)

def oddCoefficient (k : ℕ) : ℝ :=
  1 - (2 * (k : ℝ) - 1) * oddHarmonic k / ((k : ℝ) * (2 * (k : ℝ) + 1)) -
    2 * harmonic k / (2 * (k : ℝ) + 1)

def seriesTerm (x : ℝ) (k : ℕ) : ℝ :=
  (-1 : ℝ) ^ k * (2 * x) ^ (2 * k) / (Nat.factorial (2 * k) : ℝ)

/-- Equation (1)'s series model; equality with `F` is a separate proof obligation. -/
def seriesValue (x : ℝ) : ℝ :=
  Real.pi / 4 * (∑' n : ℕ, seriesTerm x (n + 2) * evenCoefficient (n + 2)) +
    x / 4 * (∑' n : ℕ, seriesTerm x (n + 3) * oddCoefficient (n + 3))

theorem kernel_eq_F {x : ℝ} (hx : x ≠ 0) :
    kernel x = 4 * F x / (Real.pi * x ^ 2) := by
  unfold kernel F
  field_simp
  ring

theorem kernel_pos_of_F_pos {x : ℝ} (hx : 0 < x) (hF : 0 < F x) :
    0 < kernel x := by
  rw [kernel_eq_F hx.ne']
  exact div_pos (mul_pos (by norm_num) hF) (mul_pos Real.pi_pos (sq_pos_of_pos hx))

@[simp] theorem kernel_zero : kernel 0 = 0 := by simp [kernel]

@[simp] theorem radialKernel_zero (μ : ℝ) : radialKernel 0 μ = 0 := by
  simp [radialKernel]

theorem radialKernel_pos_of_kernel_pos
    (h : ∀ x : ℝ, 0 < x → 0 < kernel x) {r μ : ℝ} (hr : 0 < r) (hμ : 0 < μ) :
    0 < radialKernel r μ := by
  have hs : 0 < Real.sqrt μ := Real.sqrt_pos.2 hμ
  exact mul_pos (inv_pos.2 hs) (h _ (mul_pos hs hr))

end RoosSeiringer
