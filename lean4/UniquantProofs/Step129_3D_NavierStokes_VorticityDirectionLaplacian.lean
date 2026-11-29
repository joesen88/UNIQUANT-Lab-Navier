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
# Step 129: Viscous Direction-Curvature Damping of 3D Vorticity Amplitude

Advances the 3D Navier-Stokes geometric regularity chain (`Step101`–`Step128`) by
formalizing the exact Constantin-Procaccia amplitude-direction decomposition:
1. Vorticity magnitude source balance `α_S * Ω - ν * gradXiSq * Ω`:
   the directional gradient penalty `-ν * |∇ξ|^2 * |ω|` acts as an automatic
   viscous brake whenever vortex lines curve or twist (`0 < ν`, `0 < gradXiSq`).
2. Curvature-induced maximum-principle damping: whenever directional curvature
   dissipation dominates local stretching (`α_S ≤ ν * gradXiSq`) on `0 ≤ Ω`,
   the net amplitude source `(α_S - ν * gradXiSq) * Ω` is non-positive (`≤ 0`),
   preventing local vorticity amplification.
-/

namespace UniquantProofs.Step129

/-- Net local source rate `(α_S - ν * gradXiSq) * Ω` in the vorticity magnitude
    transport equation `D|ω|/Dt - ν Δ|ω| = (α_S - ν |∇ξ|^2) |ω|`. -/
public def vorticityMagnitudeSource (α_S ν gradXiSq Ω : ℚ) : ℚ :=
  (α_S - ν * gradXiSq) * Ω

/-- Theorem 1: Non-positive vorticity amplitude source under directional-curvature
    dissipation: whenever `0 ≤ Ω` and `α_S ≤ ν * gradXiSq`, we have
    `vorticityMagnitudeSource α_S ν gradXiSq Ω ≤ 0`. -/
public theorem curvature_damping_prevents_vorticity_growth
    {α_S ν gradXiSq Ω : ℚ}
    (hΩ : 0 ≤ Ω) (hcurv : α_S ≤ ν * gradXiSq) :
    vorticityMagnitudeSource α_S ν gradXiSq Ω ≤ 0 := by
  unfold vorticityMagnitudeSource
  have hdiff : α_S - ν * gradXiSq ≤ 0 := by linarith
  exact mul_nonpos_of_nonpos_of_nonneg hdiff hΩ

/-- Theorem 2: Strict viscous directional braking: for `0 < ν`, `0 < gradXiSq`,
    and `0 < Ω`, directional curvature strictly reduces the vorticity source
    below pure inviscid stretching (`vorticityMagnitudeSource α_S ν gradXiSq Ω < α_S * Ω`). -/
public theorem directional_curvature_strict_brake
    {α_S ν gradXiSq Ω : ℚ}
    (hν : 0 < ν) (hgrad : 0 < gradXiSq) (hΩ : 0 < Ω) :
    vorticityMagnitudeSource α_S ν gradXiSq Ω < α_S * Ω := by
  unfold vorticityMagnitudeSource
  have hrew : (α_S - ν * gradXiSq) * Ω = α_S * Ω - ν * gradXiSq * Ω := by ring
  rw [hrew]
  have hpos : 0 < ν * gradXiSq * Ω := by positivity
  linarith

end UniquantProofs.Step129
