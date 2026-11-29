module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.InformationTheoryAndUnicity

/-- **Shannon's Unicity Distance (`U = H(K) / D` in `Calibrate Before You Decipher`, Sec. 6)** -/
theorem unicity_distance_antitone_in_redundancy (H D₁ D₂ : ℝ)
    (hH : 0 < H) (hD₁ : 0 < D₁) (hD₁₂ : D₁ < D₂) :
    H / D₂ < H / D₁ :=
  div_lt_div_of_pos_left hH hD₁ hD₁₂

/-- **Sign test of formula expansion (`124 / 182` Textpaare, Sec. 5.8)** -/
theorem formula_growth_sign_test_majority :
    182 < 2 * 124 ∧ (2 * 124 - 182 : ℤ) = 66 := by
  decide

end Uniquant.InformationTheoryAndUnicity
