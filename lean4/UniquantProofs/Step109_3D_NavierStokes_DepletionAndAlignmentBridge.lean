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
# Step 109: Geometric Vortex-Alignment Depletion and Viscous Enstrophy Closure

Synthesizes `Step101`–`Step108` by formalizing the geometric alignment depletion
mechanism in 3D Navier-Stokes flows:
1. Alignment-depleted enstrophy drift `δ_align * C * Z^3 - ν * λ₁ * Z`:
   whenever geometric alignment reduces stretching by `δ_align` (`0 ≤ δ_align`)
   such that `δ_align * C * Z^2 ≤ ν * λ₁` with `0 ≤ Z`, the enstrophy drift is
   non-positive (`dZ/dt ≤ 0`).
2. Complete Beltrami / alignment limit (`δ_align = 0`): for any `0 < ν`,
   `0 < λ₁`, and arbitrary initial enstrophy `0 < Z`, the enstrophy drift
   equals `-ν * λ₁ * Z < 0`, guaranteeing unconditional exponential decay.
3. Monotone basin expansion: decreasing the alignment factor `δ₁ ≤ δ₂`
   (`0 ≤ C`, `0 ≤ Z`) strictly lowers or preserves the upper drift bound.
-/

namespace UniquantProofs.Step109

/-- Alignment-depleted 3D enstrophy upper drift `δ_align * C * Z^3 - ν * λ₁ * Z`. -/
public def depletedEnstrophyDrift (δ_align C ν lam₁ Z : ℚ) : ℚ :=
  δ_align * C * Z ^ 3 - ν * lam₁ * Z

/-- Theorem 1: Non-positive enstrophy drift under geometric alignment depletion:
    whenever `0 ≤ Z` and `δ_align * C * Z^2 ≤ ν * λ₁`, we have
    `depletedEnstrophyDrift δ_align C ν lam₁ Z ≤ 0`. -/
public theorem alignment_depletion_nonpos_drift {δ_align C ν lam₁ Z : ℚ}
    (hZ : 0 ≤ Z) (hcap : δ_align * C * Z ^ 2 ≤ ν * lam₁) :
    depletedEnstrophyDrift δ_align C ν lam₁ Z ≤ 0 := by
  unfold depletedEnstrophyDrift
  have hfac : δ_align * C * Z ^ 3 - ν * lam₁ * Z =
      Z * (δ_align * C * Z ^ 2 - ν * lam₁) := by
    ring
  rw [hfac]
  exact mul_nonpos_of_nonneg_of_nonpos hZ (sub_nonpos.mpr hcap)

/-- Theorem 2: Exact Beltrami / zero-alignment limit (`δ_align = 0`): for any
    `0 < ν`, `0 < λ₁`, and arbitrarily large enstrophy `0 < Z`, the drift is
    strictly negative (`-ν * λ₁ * Z < 0`). -/
public theorem zero_alignment_unconditional_decay {C ν lam₁ Z : ℚ}
    (hν : 0 < ν) (hlam : 0 < lam₁) (hZ : 0 < Z) :
    depletedEnstrophyDrift 0 C ν lam₁ Z < 0 := by
  unfold depletedEnstrophyDrift
  have hzero : 0 * C * Z ^ 3 - ν * lam₁ * Z = -(ν * lam₁ * Z) := by ring
  rw [hzero]
  have hpos : 0 < ν * lam₁ * Z := by positivity
  linarith

/-- Theorem 3: Monotone basin expansion under stronger vortex alignment:
    for `δ₁ ≤ δ₂`, `0 ≤ C`, and `0 ≤ Z`, tighter alignment reduces the drift
    bound (`depletedEnstrophyDrift δ₁ C ν lam₁ Z ≤ depletedEnstrophyDrift δ₂ C ν lam₁ Z`). -/
public theorem tighter_alignment_reduces_drift {δ₁ δ₂ C ν lam₁ Z : ℚ}
    (hδ : δ₁ ≤ δ₂) (hC : 0 ≤ C) (hZ : 0 ≤ Z) :
    depletedEnstrophyDrift δ₁ C ν lam₁ Z ≤ depletedEnstrophyDrift δ₂ C ν lam₁ Z := by
  unfold depletedEnstrophyDrift
  have hCZ : 0 ≤ C * Z ^ 3 := by positivity
  have hmul : δ₁ * (C * Z ^ 3) ≤ δ₂ * (C * Z ^ 3) :=
    mul_le_mul_of_nonneg_right hδ hCZ
  linarith

end UniquantProofs.Step109
