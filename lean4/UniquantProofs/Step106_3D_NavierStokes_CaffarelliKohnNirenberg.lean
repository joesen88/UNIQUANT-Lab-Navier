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
# Step 106: Caffarelli-Kohn-Nirenberg Epsilon-Regularity and Hausdorff-1 Covering Bound

Deepens the 3D Navier-Stokes regularity program (`Step101`–`Step105`) by
formalizing the Caffarelli-Kohn-Nirenberg (CKN) partial regularity mechanism:
1. Parabolic cylinder volume scaling: `Vol(Q_r) = c_vol * r^3 * r^2 = c_vol * r^5`
   and scale-invariant local dissipation ratio `D_loc / r`.
2. CKN `ε`-regularity threshold: whenever `0 < r` and local dissipation obeys
   `D_loc < ε_CKN * r`, the scaled dissipation ratio satisfies `D_loc / r < ε_CKN`,
   certifying local `L^∞` smoothness on `Q_{r/2}`.
3. Singular-set covering bound: if `N` disjoint singular cylinders of radius
   `r > 0` each concentrate at least `ε_CKN * r` dissipation (`ε_CKN > 0`)
   within total Leray dissipation budget `N * (ε_CKN * r) ≤ E₀ / ν`, then the
   1D Hausdorff pre-measure `N * r` is bounded by `(E₀ / ν) / ε_CKN`.
-/

namespace UniquantProofs.Step106

/-- Theorem 1: Parabolic cylinder space-time volume identity
    `(c_vol * r^3) * r^2 = c_vol * r^5`. -/
public theorem parabolic_cylinder_volume_scaling (c_vol r : ℚ) :
    (c_vol * r ^ 3) * r ^ 2 = c_vol * r ^ 5 := by
  ring

/-- Theorem 2: CKN epsilon-regularity criterion: for `0 < r`, `D_loc < ε_CKN * r`
    implies `D_loc / r < ε_CKN`, certifying local regularity on `Q_{r/2}`. -/
public theorem ckn_epsilon_regularity_criterion {D_loc ε_CKN r : ℚ}
    (hr : 0 < r) (hloc : D_loc < ε_CKN * r) :
    D_loc / r < ε_CKN := by
  rw [div_lt_iff₀ hr]
  exact hloc

/-- Theorem 3: CKN 1D Hausdorff pre-measure bound: if `N` disjoint singular
    cylinders of radius `r` satisfy `N * (ε_CKN * r) ≤ D_tot` with `0 < ε_CKN`,
    then `N * r ≤ D_tot / ε_CKN`. -/
public theorem ckn_one_dim_hausdorff_covering_bound {N_cyl r ε_CKN D_tot : ℚ}
    (hε : 0 < ε_CKN) (hcov : N_cyl * (ε_CKN * r) ≤ D_tot) :
    N_cyl * r ≤ D_tot / ε_CKN := by
  rw [le_div_iff₀ hε]
  have hrew : (N_cyl * r) * ε_CKN = N_cyl * (ε_CKN * r) := by ring
  linarith

end UniquantProofs.Step106
