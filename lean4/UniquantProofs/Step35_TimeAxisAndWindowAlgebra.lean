module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.TimeAxisAndWindowAlgebra

/-- **Interval overlap and gap duality (`_overlap` in `quant_v5_cases.py`)** -/
theorem interval_overlap_or_positive_gap (a₁ b₁ a₂ b₂ : ℚ) :
    max a₁ a₂ ≤ min b₁ b₂ ∨ 0 < max a₁ a₂ - min b₁ b₂ := by
  rcases le_or_gt (max a₁ a₂) (min b₁ b₂) with hle | hgt
  · exact Or.inl hle
  · exact Or.inr (sub_pos.mpr hgt)

/-- **Exact variance decomposition (`centered_mse = mse - bias²` in `quant_integer_diagnostics.py`)** -/
theorem weighted_bias_variance_identity (w₁ w₂ r₁ r₂ : ℝ) (hw : w₁ + w₂ ≠ 0) :
    let μ := (w₁ * r₁ + w₂ * r₂) / (w₁ + w₂)
    (w₁ * r₁ ^ 2 + w₂ * r₂ ^ 2) / (w₁ + w₂) - μ ^ 2 =
      (w₁ * (r₁ - μ) ^ 2 + w₂ * (r₂ - μ) ^ 2) / (w₁ + w₂) := by
  dsimp only
  field_simp [hw]
  ring

end Uniquant.TimeAxisAndWindowAlgebra
