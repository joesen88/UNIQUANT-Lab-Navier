/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.LinearCombination

/-!
# Step 58: Gravitational Multipole Equivalence, Lorentz Mass Shell, and Two-Way Timing

Formalizes three relativistic and metrological invariants from *Relativity Check*
and *Reference, Invariance and Quantized Time*:
1. Local multipole expansion `Φ(x) = Φ₀ + g * x + (1 / 2) * T * x^2`: subtracting
   the reference constant `Φ₀` and uniform free-fall acceleration `g * x`
   cancels orders `0` and `1` identically, leaving only the tidal tensor term.
2. Exact invariance of the energy-momentum mass shell `E'^2 - p'^2 = E^2 - p^2`
   under 1D Lorentz boosts `E' = γ * (E - β * p)`, `p' = γ * (p - β * E)`
   whenever `γ^2 * (1 - β^2) = 1`.
3. Two-way laser ranging `r = (c / 2) * (Δτ - τ_inst)`: an unmodeled timing
   offset `δτ` induces an exact distance bias `-(c / 2) * δτ`.
-/

namespace UniquantProofs.Step58

/-- Local quadratic gravitational potential expansion `Φ(x) = Φ₀ + g x + ½ T x²`. -/
public def localPotential (Φ₀ g T x : ℚ) : ℚ :=
  Φ₀ + g * x + (1 / 2) * T * x ^ 2

/-- Theorem 1: Einstein Equivalence Principle cancellation: subtracting the
    reference potential `Φ₀` and free-fall linear term `g * x` leaves solely
    the tidal curvature term `(1 / 2) * T * x^2`. -/
public theorem equivalence_principle_tidal_residual (Φ₀ g T x : ℚ) :
    localPotential Φ₀ g T x - (Φ₀ + g * x) = (1 / 2) * T * x ^ 2 := by
  unfold localPotential
  ring

/-- 1D Lorentz boosted energy `E' = γ * (E - β * p)` (in `c = 1` units). -/
public def boostEnergy (γ β E p : ℚ) : ℚ :=
  γ * (E - β * p)

/-- 1D Lorentz boosted momentum `p' = γ * (p - β * E)` (in `c = 1` units). -/
public def boostMomentum (γ β E p : ℚ) : ℚ :=
  γ * (p - β * E)

/-- Theorem 2: Exact invariance of the relativistic mass shell `E'^2 - p'^2 = E^2 - p^2`
    under any Lorentz boost satisfying `γ^2 * (1 - β^2) = 1`. -/
public theorem lorentz_mass_shell_invariant {γ β E p : ℚ}
    (hγ : γ ^ 2 * (1 - β ^ 2) = 1) :
    boostEnergy γ β E p ^ 2 - boostMomentum γ β E p ^ 2 = E ^ 2 - p ^ 2 := by
  unfold boostEnergy boostMomentum
  have hid : (γ * (E - β * p)) ^ 2 - (γ * (p - β * E)) ^ 2 =
      (γ ^ 2 * (1 - β ^ 2)) * (E ^ 2 - p ^ 2) := by
    ring
  rw [hid, hγ]
  ring

/-- Two-way vacuum laser range `r = (c / 2) * (Δτ - τ_inst)`. -/
public def twoWayLaserRange (c dτ τ_inst : ℚ) : ℚ :=
  (c / 2) * (dτ - τ_inst)

/-- Theorem 3: An unmodeled timing calibration offset `δτ` shifts the inferred
    two-way range by `-(c / 2) * δτ`. -/
public theorem two_way_timing_offset_bias (c dτ τ_inst δτ : ℚ) :
    twoWayLaserRange c dτ (τ_inst + δτ) - twoWayLaserRange c dτ τ_inst =
      -(c / 2) * δτ := by
  unfold twoWayLaserRange
  ring

end UniquantProofs.Step58
