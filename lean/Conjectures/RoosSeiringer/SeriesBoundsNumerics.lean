import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

namespace RoosSeiringer

set_option maxRecDepth 4096 in
theorem truncation_numerical_bound :
    22 * (80 : ℝ) ^ 322 / (Nat.factorial 322 : ℝ) < 1 / (2 : ℝ) ^ 128 := by
  norm_num [Nat.factorial]

end RoosSeiringer
