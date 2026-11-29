/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-!
# Step 60: Damped Reservoir Energy Closure, Dipole Absorption, and Ellis-Baldwin Factor

Formalizes three conservation and kinematic response theorems from
*Relativity Check* and *Reference, Invariance and Quantized Time*:
1. Closed energy balance `dE_W/dt + dU/dt = 0` for a damped weighted-norm
   system (`dE_W/dt = -2 * γ * E_W ≤ 0`) coupled to a complementary reservoir
   (`dU/dt = 2 * γ * E_W`).
2. Non-negative cycle-averaged dipole power absorption
   `P_bar = (ω / 2) * (χ₁ * E₁² + χ₂ * E₂² + χ₃ * E₃²) ≥ 0` for `ω ≥ 0`
   and dissipative susceptibilities `χ_i ≥ 0`.
3. Ellis-Baldwin kinematic source-count dipole amplification factor
   `A = 2 + x * (1 + α)`, evaluating to `15 / 4 = 3.75` at `x = 1, α = 3 / 4`.
-/

namespace UniquantProofs.Step60

/-- Damped system energy rate `dE_W/dt = -2 * γ * E_W`. -/
public def dampedSystemRate (γ E_W : ℚ) : ℚ :=
  -2 * γ * E_W

/-- Complementary reservoir energy uptake rate `dU/dt = 2 * γ * E_W`. -/
public def reservoirUptakeRate (γ E_W : ℚ) : ℚ :=
  2 * γ * E_W

/-- Theorem 1: Coupling a damped system to its complementary reservoir restores
    exact total energy conservation (`dE_W/dt + dU/dt = 0`), while the subsystem
    energy decays monotonically (`dE_W/dt ≤ 0`) for `γ, E_W ≥ 0`. -/
public theorem damped_reservoir_energy_closure {γ E_W : ℚ}
    (hγ : 0 ≤ γ) (hE : 0 ≤ E_W) :
    dampedSystemRate γ E_W + reservoirUptakeRate γ E_W = 0 ∧
    dampedSystemRate γ E_W ≤ 0 := by
  unfold dampedSystemRate reservoirUptakeRate
  constructor
  · ring
  · have hprod : 0 ≤ γ * E_W := mul_nonneg hγ hE
    linarith

/-- Mean power absorbed by an anisotropic electric dipole in its principal frame. -/
public def anisotropicDipolePower (ω χ₁ χ₂ χ₃ E₁ E₂ E₃ : ℚ) : ℚ :=
  (ω / 2) * (χ₁ * E₁ ^ 2 + χ₂ * E₂ ^ 2 + χ₃ * E₃ ^ 2)

/-- Theorem 2: Non-negative susceptibility eigenvalues `χ₁, χ₂, χ₃ ≥ 0` and
    frequency `ω ≥ 0` guarantee non-negative absorbed power `P_bar ≥ 0`. -/
public theorem anisotropic_dipole_power_nonneg {ω χ₁ χ₂ χ₃ E₁ E₂ E₃ : ℚ}
    (hω : 0 ≤ ω) (h1 : 0 ≤ χ₁) (h2 : 0 ≤ χ₂) (h3 : 0 ≤ χ₃) :
    0 ≤ anisotropicDipolePower ω χ₁ χ₂ χ₃ E₁ E₂ E₃ := by
  unfold anisotropicDipolePower
  have hs1 : 0 ≤ χ₁ * E₁ ^ 2 := mul_nonneg h1 (sq_nonneg E₁)
  have hs2 : 0 ≤ χ₂ * E₂ ^ 2 := mul_nonneg h2 (sq_nonneg E₂)
  have hs3 : 0 ≤ χ₃ * E₃ ^ 2 := mul_nonneg h3 (sq_nonneg E₃)
  exact mul_nonneg (by linarith) (by linarith)

/-- Ellis-Baldwin kinematic dipole amplification factor `2 + x * (1 + α)`. -/
public def ellisBaldwinFactor (x α : ℚ) : ℚ :=
  2 + x * (1 + α)

/-- Theorem 3: At canonical quasar source-count slope `x = 1` and spectral
    index `α = 3 / 4`, the Ellis-Baldwin factor equals `15 / 4 = 3.75`. -/
public theorem ellis_baldwin_canonical_factor :
    ellisBaldwinFactor 1 (3 / 4) = 15 / 4 := by
  unfold ellisBaldwinFactor
  norm_num

end UniquantProofs.Step60
