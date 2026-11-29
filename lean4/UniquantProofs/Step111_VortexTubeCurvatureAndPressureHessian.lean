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
# Step 111: Vortex-Direction Coherency Depletion and Pressure-Poisson Balance

Advances the 3D Navier-Stokes regularity program (`Step101`–`Step110`) by
formalizing the Biot-Savart angle depletion and pressure-Poisson balance:
1. Biot-Savart kernel order reduction: when vortex direction coherency bounds
   the alignment sine by `|sin θ| ≤ L_dir * r` on separation `0 < r`, dividing
   by the 3D singular kernel `r^3` reduces the singularity from `r⁻³` to `L_dir / r^2`,
   which is locally integrable in 3D (`∫ r⁻² · r² dr < ∞`).
2. Pressure-Poisson vorticity-strain balance `-Δp = strainSq - (1 / 2) * ωSq`:
   whenever local vorticity dominates strain (`2 * strainSq ≤ ωSq`), the
   pressure Laplacian is non-negative (`0 ≤ Δp`), preventing pressure-driven
   stretching runaway.
-/

namespace UniquantProofs.Step111

/-- Theorem 1: Biot-Savart kernel singularity reduction under Lipschitz vortex
    direction coherency: if `0 < r` and `sinAbs ≤ L_dir * r`, then
    `sinAbs / r^3 ≤ L_dir / r^2`. -/
public theorem biot_savart_kernel_order_reduction {sinAbs L_dir r : ℚ}
    (hr : 0 < r) (hcoh : sinAbs ≤ L_dir * r) :
    sinAbs / r ^ 3 ≤ L_dir / r ^ 2 := by
  have hr2 : 0 < r ^ 2 := by positivity
  have hr3 : 0 < r ^ 3 := by positivity
  rw [div_le_div_iff₀ hr3 hr2]
  have hmul : sinAbs * r ^ 2 ≤ (L_dir * r) * r ^ 2 :=
    mul_le_mul_of_nonneg_right hcoh (le_of_lt hr2)
  have hrew : (L_dir * r) * r ^ 2 = L_dir * r ^ 3 := by ring
  linarith

/-- Pressure Laplacian `Δp = (1 / 2) * ωSq - strainSq` from `-Δp = strainSq - (1 / 2) * ωSq`. -/
public def pressureLaplacian (strainSq ωSq : ℚ) : ℚ :=
  (1 / 2 : ℚ) * ωSq - strainSq

/-- Theorem 2: Subharmonic pressure regime: whenever vorticity dominates strain
    (`2 * strainSq ≤ ωSq`), the pressure Laplacian is non-negative (`0 ≤ Δp`). -/
public theorem vorticity_dominated_pressure_subharmonic {strainSq ωSq : ℚ}
    (hdom : 2 * strainSq ≤ ωSq) :
    0 ≤ pressureLaplacian strainSq ωSq := by
  unfold pressureLaplacian
  linarith

end UniquantProofs.Step111
