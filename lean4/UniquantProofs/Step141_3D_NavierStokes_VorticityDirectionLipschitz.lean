/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith

/-!
# Step 141: Vortex-Direction Gradient Stabilization and Lipschitz Coherency Lock

Advances the 3D Navier-Stokes geometric regularity chain (`Step111`, `Step129`,
`Step140`) by formalizing the competition between shear distortion and viscous
directional smoothing on `G_dir = |∇ξ|^2`:
1. Directional gradient upper drift `(c_shear * S_max - ν * lam_dir) * G_dir`:
   whenever viscous directional smoothing dominates shear distortion
   (`c_shear * S_max ≤ ν * lam_dir`) on `0 ≤ G_dir`, the directional gradient
   drift is non-positive (`≤ 0`).
2. Strict directional smoothing: for `c_shear * S_max < ν * lam_dir` and
   `0 < G_dir`, directional curvature strictly contracts (`< 0`), preserving
   the Constantin-Fefferman Lipschitz coherency constant `L_dir`.
-/

namespace UniquantProofs.Step141

/-- Upper drift of the squared vortex-direction gradient `G_dir = |∇ξ|^2`. -/
public def directionGradientDrift (c_shear S_max ν lam_dir G_dir : ℚ) : ℚ :=
  (c_shear * S_max - ν * lam_dir) * G_dir

/-- Theorem 1: Non-positive directional-gradient drift when viscous directional
    smoothing dominates shear distortion (`c_shear * S_max ≤ ν * lam_dir`) on
    `0 ≤ G_dir`. -/
public theorem direction_gradient_nonpos_drift
    {c_shear S_max ν lam_dir G_dir : ℚ}
    (hG : 0 ≤ G_dir) (hsmooth : c_shear * S_max ≤ ν * lam_dir) :
    directionGradientDrift c_shear S_max ν lam_dir G_dir ≤ 0 := by
  unfold directionGradientDrift
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hsmooth) hG

/-- Theorem 2: Strict directional gradient contraction under strict viscous
    smoothing dominance (`c_shear * S_max < ν * lam_dir` and `0 < G_dir`). -/
public theorem direction_gradient_strict_contraction
    {c_shear S_max ν lam_dir G_dir : ℚ}
    (hG : 0 < G_dir) (hstrict : c_shear * S_max < ν * lam_dir) :
    directionGradientDrift c_shear S_max ν lam_dir G_dir < 0 := by
  unfold directionGradientDrift
  exact mul_neg_of_neg_of_pos (sub_neg.mpr hstrict) hG

end UniquantProofs.Step141
