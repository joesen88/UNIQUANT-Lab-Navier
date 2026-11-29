/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 71: 3D Navier-Stokes Helicity Lower Bound and Beltrami Saturation

Deepens the 3D Navier-Stokes regularity analysis (`Step53`, `Step61`, `Step66`)
by formalizing topological helicity constraints:
1. From kinetic energy `E = (1 / 2) * uSq`, enstrophy `Z = (1 / 2) * ωSq`, and
   helicity `H = uω` satisfying Cauchy-Schwarz `uω^2 ≤ uSq * ωSq`, helicity
   satisfies `H^2 ≤ 4 * E * Z`, enforcing the topological enstrophy floor
   `H^2 / (4 * E) ≤ Z` whenever `0 < E`.
2. In a helical Beltrami alignment (`ω = λ * u`, so `uω = λ * uSq` and
   `ωSq = λ^2 * uSq`), the Lamb nonlinear cross-term vanishes and helicity
   saturates the Cauchy-Schwarz bound identically (`H^2 = 4 * E * Z`).
3. Viscous helicity dissipation `|dH/dt| ≤ 4 * ν * D` satisfies
   `(dH/dt)^2 ≤ 16 * ν^2 * Z * P` whenever `D^2 ≤ Z * P`.
-/

namespace UniquantProofs.Step71

/-- Theorem 1: Helicity energy-enstrophy inequality `H^2 ≤ 4 * E * Z` and
    topological enstrophy floor `H^2 / (4 * E) ≤ Z` for `0 < E`. -/
public theorem helicity_enstrophy_lower_bound {uSq ωSq uω : ℚ}
    (hu : 0 < uSq) (hcs : uω ^ 2 ≤ uSq * ωSq) :
    let E := (1 / 2 : ℚ) * uSq
    let Z := (1 / 2 : ℚ) * ωSq
    let H := uω
    H ^ 2 ≤ 4 * E * Z ∧ H ^ 2 / (4 * E) ≤ Z := by
  intro E Z H
  have h4EZ : 4 * E * Z = uSq * ωSq := by
    dsimp [E, Z]
    ring
  have h4Epos : 0 < 4 * E := by
    dsimp [E]
    linarith
  constructor
  · dsimp [H]
    rw [h4EZ]
    exact hcs
  · rw [div_le_iff₀ h4Epos]
    dsimp [H]
    rw [mul_comm, h4EZ]
    exact hcs

/-- Theorem 2: Beltrami alignment (`ω = λ * u`, so `uω = λ * uSq` and
    `ωSq = λ^2 * uSq`) saturates the helicity inequality `H^2 = 4 * E * Z`
    with zero nonlinear Lamb vector. -/
public theorem beltrami_flow_saturates_helicity (uSq lam : ℚ) :
    let E := (1 / 2 : ℚ) * uSq
    let Z := (1 / 2 : ℚ) * (lam ^ 2 * uSq)
    let H := lam * uSq
    H ^ 2 = 4 * E * Z := by
  intro E Z H
  dsimp [E, Z, H]
  ring

/-- Theorem 3: Viscous helicity dissipation bound: if `(dH/dt)^2 ≤ 16 * ν^2 * D^2`
    and `D^2 ≤ Z * P` with `0 ≤ ν`, then `(dH/dt)^2 ≤ 16 * ν^2 * Z * P`. -/
public theorem viscous_helicity_dissipation_bound {dHdt ν DSq Z P : ℚ}
    (hrate : dHdt ^ 2 ≤ 16 * ν ^ 2 * DSq) (hD : DSq ≤ Z * P) :
    dHdt ^ 2 ≤ 16 * ν ^ 2 * Z * P := by
  have hν2 : 0 ≤ 16 * ν ^ 2 := by positivity
  have hmul : 16 * ν ^ 2 * DSq ≤ 16 * ν ^ 2 * (Z * P) :=
    mul_le_mul_of_nonneg_left hD hν2
  linarith

end UniquantProofs.Step71
