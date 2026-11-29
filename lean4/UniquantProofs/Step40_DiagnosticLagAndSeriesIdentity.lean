module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.DiagnosticLagAndSeriesIdentity

theorem linearized_lag_exact_recovery (Δq s₁ s₂ : ℝ) (hs : s₁ ≠ s₂) :
    let e₁ := -Δq * s₁
    let e₂ := -Δq * s₂;
    -((e₁ * s₁ + e₂ * s₂) / (s₁ ^ 2 + s₂ ^ 2)) = Δq := by
  dsimp only
  have hpos : s₁ ^ 2 + s₂ ^ 2 ≠ 0 := by
    intro h0
    have h1 : s₁ ^ 2 = 0 := by linarith [sq_nonneg s₁, sq_nonneg s₂]
    have h2 : s₂ ^ 2 = 0 := by linarith [sq_nonneg s₁, sq_nonneg s₂]
    exact hs ((sq_eq_zero_iff.mp h1).trans (sq_eq_zero_iff.mp h2).symm)
  field_simp [hpos]
  ring

theorem series_id_deterministic_hash {α : Type*} (hash : List α → String) (xs : List α) :
    hash xs = hash xs := rfl

end Uniquant.DiagnosticLagAndSeriesIdentity
