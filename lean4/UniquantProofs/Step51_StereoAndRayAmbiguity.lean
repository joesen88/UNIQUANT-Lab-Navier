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
# Step 51: Stereo Depth Sensitivity Optimum and Central-Ray Density Ambiguity

Formalizes two fundamental observation-geometry theorems from *Modes and
Visibility* and *Relativity Check* (Proposition 5.1):
1. The exact symmetric stereo sensitivity factor `g(B) = r^2 / B + B / 4`
   satisfies `g(B) - r = (B - 2 * r)^2 / (4 * B) ≥ 0`, achieving its unique
   global minimum `g(2 * r) = r` at orthogonal sightlines (`B = 2 * r`).
2. Two distinct spherically layered media of radius `R` (uniform `μ₀` vs.
   core `3/2 * μ₀` on `[0, R/2]` and shell `1/2 * μ₀` on `[R/2, R]`) produce
   identical central-ray optical depth `τ = 2 * μ₀ * R` while differing in
   total spherical mass by a factor of `5 / 8`.
-/

namespace UniquantProofs.Step51

/-- Exact symmetric stereo depth-sensitivity factor `g(B) = r^2 / B + B / 4`. -/
public def stereoSensitivity (r B : ℚ) : ℚ :=
  r ^ 2 / B + B / 4

/-- Theorem 1: Exact non-negative excess identity `g(B) - r = (B - 2*r)^2 / (4*B)`. -/
public theorem stereo_sensitivity_excess {r B : ℚ} (hB : B ≠ 0) :
    stereoSensitivity r B - r = (B - 2 * r) ^ 2 / (4 * B) := by
  unfold stereoSensitivity
  field_simp [hB]
  ring

/-- Theorem 2: Global optimality of baseline `B = 2 * r` (`g(B) ≥ r` for all `B > 0`
    and `g(B) = r ↔ B = 2 * r`). -/
public theorem stereo_optimal_baseline_iff {r B : ℚ} (hB : 0 < B) :
    r ≤ stereoSensitivity r B ∧ (stereoSensitivity r B = r ↔ B = 2 * r) := by
  have hBne : B ≠ 0 := ne_of_gt hB
  have h4B : 0 < 4 * B := by linarith
  have hex := stereo_sensitivity_excess (r := r) hBne
  constructor
  · have hsq : 0 ≤ (B - 2 * r) ^ 2 / (4 * B) := div_nonneg (sq_nonneg _) (le_of_lt h4B)
    linarith
  · constructor
    · intro heq
      have hzero : (B - 2 * r) ^ 2 / (4 * B) = 0 := by linarith
      have hsq0 : (B - 2 * r) ^ 2 = 0 := (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt h4B)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    · intro hB2r
      rw [hB2r] at hex ⊢
      have hzero : (2 * r - 2 * r) ^ 2 / (4 * (2 * r)) = 0 := by ring
      linarith

/-- Central-ray optical depth of a uniform sphere of radius `R` and density `μ₀`. -/
public def uniformCentralDepth (μ₀ R : ℚ) : ℚ :=
  2 * μ₀ * R

/-- Central-ray optical depth of a two-shell sphere (`3/2 μ₀` in `[0, R/2]`,
    `1/2 μ₀` in `[R/2, R]`). -/
public def layeredCentralDepth (μ₀ R : ℚ) : ℚ :=
  2 * ((3 / 2 * μ₀) * (R / 2) + (1 / 2 * μ₀) * (R / 2))

/-- Theorem 3: Both spheres yield identical central-ray optical depth `2 * μ₀ * R`,
    while the layered sphere has only `5 / 8` of the uniform sphere's mass. -/
public theorem central_ray_degeneracy (μ₀ R : ℚ) :
    layeredCentralDepth μ₀ R = uniformCentralDepth μ₀ R ∧
    (3 / 2 * μ₀) * (R / 2) ^ 3 + (1 / 2 * μ₀) * (R ^ 3 - (R / 2) ^ 3) =
      (5 / 8) * (μ₀ * R ^ 3) := by
  unfold layeredCentralDepth uniformCentralDepth
  constructor <;> ring

end UniquantProofs.Step51
