module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.ExactQuadraticProgramming

/-- **Strict convexity of ridge-QP Hessian (`bounded_qp` in `fit_phase_targets_quant.py`)** -/
theorem ridge_qp_strictly_convex (j₁ j₂ r₁ r₂ x₁ x₂ : ℝ)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hx : x₁ ≠ 0 ∨ x₂ ≠ 0) :
    0 < (j₁ * x₁ + j₂ * x₂) ^ 2 + r₁ ^ 2 * x₁ ^ 2 + r₂ ^ 2 * x₂ ^ 2 := by
  have h0 : 0 ≤ (j₁ * x₁ + j₂ * x₂) ^ 2 := sq_nonneg _
  rcases hx with h1 | h2
  · have hpos : 0 < r₁ ^ 2 * x₁ ^ 2 := mul_pos (sq_pos_of_pos hr₁) (sq_pos_of_ne_zero h1)
    have h2_nn : 0 ≤ r₂ ^ 2 * x₂ ^ 2 := by positivity
    linarith
  · have hpos : 0 < r₂ ^ 2 * x₂ ^ 2 := mul_pos (sq_pos_of_pos hr₂) (sq_pos_of_ne_zero h2)
    have h1_nn : 0 ≤ r₁ ^ 2 * x₁ ^ 2 := by positivity
    linarith

/-- **Polytope equivalence of L1 bound (`constraints` in `fit_phase_targets_quant.py`)** -/
theorem l1_ball_polytope_equiv (x₀ x₁ C : ℝ) :

    |x₀| + |x₁| ≤ C ↔
      x₀ + x₁ ≤ C ∧ x₀ - x₁ ≤ C ∧ -x₀ + x₁ ≤ C ∧ -x₀ - x₁ ≤ C := by
  constructor
  · intro h
    have hx0 : -|x₀| ≤ x₀ ∧ x₀ ≤ |x₀| := abs_le.mp le_rfl
    have hx1 : -|x₁| ≤ x₁ ∧ x₁ ≤ |x₁| := abs_le.mp le_rfl
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩
    rcases le_total 0 x₀ with hp0 | hn0 <;> rcases le_total 0 x₁ with hp1 | hn1
    · rw [abs_of_nonneg hp0, abs_of_nonneg hp1]; linarith
    · rw [abs_of_nonneg hp0, abs_of_nonpos hn1]; linarith
    · rw [abs_of_nonpos hn0, abs_of_nonneg hp1]; linarith
    · rw [abs_of_nonpos hn0, abs_of_nonpos hn1]; linarith

end Uniquant.ExactQuadraticProgramming
