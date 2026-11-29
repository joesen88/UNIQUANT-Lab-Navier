module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.InterpolationAndZeroCrossing

theorem linear_interp_between_endpoints (η₀ η₁ w : ℝ) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    min η₀ η₁ ≤ η₀ + w * (η₁ - η₀) ∧ η₀ + w * (η₁ - η₀) ≤ max η₀ η₁ := by
  have hconv : η₀ + w * (η₁ - η₀) = (1 - w) * η₀ + w * η₁ := by ring
  rw [hconv]
  have h1w : 0 ≤ 1 - w := by linarith
  refine ⟨?_, ?_⟩
  · nlinarith [min_le_left η₀ η₁, min_le_right η₀ η₁]
  · nlinarith [le_max_left η₀ η₁, le_max_right η₀ η₁]

theorem zero_crossing_in_interval (t₀ t₁ a b : ℝ) (ht : t₀ < t₁) (ha : 0 < a) (hb : 0 < b) :
    let t_star := t₀ + (t₁ - t₀) * (a / (a + b))
    t₀ < t_star ∧ t_star < t₁ := by
  dsimp only
  have hden : 0 < a + b := by linarith
  have hfrac0 : 0 < a / (a + b) := div_pos ha hden
  have hfrac1 : a / (a + b) < 1 := by rw [div_lt_one hden]; linarith
  refine ⟨?_, ?_⟩ <;> nlinarith

end Uniquant.InterpolationAndZeroCrossing
