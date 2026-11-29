module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.BoundaryAndQPInvariants

/-- **Trapezoidal quadrature exactness for linear flows (`quant_boundary_reaches.py`)** -/
theorem trapezoid_rule_exact_linear (α β q₀ q₁ : ℝ) :
    ((q₁ - q₀) / 2) * ((α + β * q₀) + (α + β * q₁)) =
      (q₁ - q₀) * (α + β * ((q₀ + q₁) / 2)) := by
  ring

/-- **Convex feasibility of backtracking steps (`quant_backtracking_v6b.py`)** -/
theorem convex_backtracking_feasible (a θ δ b α : ℝ)
    (h0 : a * θ ≤ b) (h1 : a * (θ + δ) ≤ b) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    a * (θ + α * δ) ≤ b := by
  have hconv : a * (θ + α * δ) = (1 - α) * (a * θ) + α * (a * (θ + δ)) := by ring
  rw [hconv]
  have h1a : 0 ≤ 1 - α := by linarith
  nlinarith

/-- **Minimal L1 inward projection (`quant_integer_training_workers.py`)** -/
theorem l1_inward_reduction_exact (x y e : ℤ) (he : 0 ≤ e) (hx : e ≤ x) :

    |x - e| + |y| = (|x| + |y|) - e := by
  have hx0 : 0 ≤ x := le_trans he hx
  have hxe : 0 ≤ x - e := sub_nonneg.mpr hx
  rw [abs_of_nonneg hxe, abs_of_nonneg hx0]
  ring

end Uniquant.BoundaryAndQPInvariants
