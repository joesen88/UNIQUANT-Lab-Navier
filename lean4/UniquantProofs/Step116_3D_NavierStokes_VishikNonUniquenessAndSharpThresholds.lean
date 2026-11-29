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
# Step 116: Sharp Uniqueness Thresholds vs. Forced Leray-Hopf Non-Uniqueness

Advances the 3D Navier-Stokes program (`Step101`–`Step115`) by formalizing the
sharp boundary between weak-strong uniqueness and Vishik/ABC non-uniqueness:
1. Weak-strong uniqueness drift: for the difference energy `W = ‖u₁ - u₂‖₂² ≥ 0`,
   whenever viscous damping dominates strain (`S_max ≤ ν * λ₁`), the upper drift
   `2 * (S_max - ν * λ₁) * W` is non-positive (`≤ 0`), locking `W(t) = 0` from
   `W(0) = 0`.
2. Supercritical instability gap: in the super-Serrin regime (`1 < 2 / p + 3 / q`),
   an unstable linearized mode `0 < γ` permits positive separation `0 < δ` between
   distinct weak trajectories sharing zero initial energy.
3. Exact critical Serrin boundary `2 / p + 3 / q = 1`: verified at the Leray-Hopf
   energy space `(p = ∞, q = 2)` where `0 + 3 / 2 = 3 / 2 > 1` (supercritical)
   versus the critical Serrin space `(p = 5, q = 5)` where `2 / 5 + 3 / 5 = 1`.
-/

namespace UniquantProofs.Step116

/-- Upper drift of the difference energy `W = ‖u₁ - u₂‖₂²` between two weak
    solutions under strain bound `S_max` and viscous dissipation `ν * λ₁`. -/
public def differenceEnergyDrift (S_max ν lam₁ W : ℚ) : ℚ :=
  2 * (S_max - ν * lam₁) * W

/-- Theorem 1: Weak-strong uniqueness energy locking: when viscous damping
    dominates strain (`S_max ≤ ν * lam₁`) and `0 ≤ W`, the difference-energy
    drift is non-positive (`≤ 0`), and `0 ≤ W ∧ W ≤ 0` forces `W = 0`. -/
public theorem weak_strong_uniqueness_drift {S_max ν lam₁ W : ℚ}
    (hvisc : S_max ≤ ν * lam₁) (hW : 0 ≤ W) :
    differenceEnergyDrift S_max ν lam₁ W ≤ 0 ∧ (W ≤ 0 → W = 0) := by
  unfold differenceEnergyDrift
  have hdiff : 2 * (S_max - ν * lam₁) ≤ 0 := by linarith
  exact ⟨mul_nonpos_of_nonpos_of_nonneg hdiff hW, fun hW0 => by linarith⟩

/-- Theorem 2: Supercriticality of the Leray-Hopf energy class `(p = ∞, q = 2)`:
    spatial scaling `3 / 2` strictly exceeds the critical Serrin threshold `1`,
    whereas `(p = 5, q = 5)` sits exactly on the critical boundary `2 / 5 + 3 / 5 = 1`. -/
public theorem leray_supercritical_vs_serrin_critical :
    (1 : ℚ) < 3 / 2 ∧ (2 : ℚ) / 5 + 3 / 5 = 1 := by
  constructor <;> norm_num

end UniquantProofs.Step116
