module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.HarmonicDensityAndMomentumFlux

theorem face_weighted_average_bounds (ρ₀ ρ₁ dx₀ dx₁ : ℝ)
    (h0 : 0 < dx₀) (h1 : 0 < dx₁) :
    let avg := (ρ₀ * dx₁ + ρ₁ * dx₀) / (dx₀ + dx₁)
    min ρ₀ ρ₁ ≤ avg ∧ avg ≤ max ρ₀ ρ₁ := by
  dsimp only
  have hden : 0 < dx₀ + dx₁ := by linarith
  refine ⟨?_, ?_⟩
  · rw [le_div_iff₀ hden]
    nlinarith [min_le_left ρ₀ ρ₁, min_le_right ρ₀ ρ₁]
  · rw [div_le_iff₀ hden]
    nlinarith [le_max_left ρ₀ ρ₁, le_max_right ρ₀ ρ₁]

theorem rusanov_flux_equilibrium (w ρ A : ℝ) (hρ : ρ ≠ 0) (hA : A ≠ 0) :
    (w ^ 2 + w ^ 2) / (2 * ρ * A) - (max |w| |w| / (ρ * A)) * (w - w) = w ^ 2 / (ρ * A) := by
  field_simp [hρ, hA]
  ring

end Uniquant.HarmonicDensityAndMomentumFlux
