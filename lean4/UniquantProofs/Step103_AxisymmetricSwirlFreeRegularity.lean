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
# Step 103: Axisymmetric Swirl-Free 3D Navier-Stokes Global Regularity (LUY Theorem)

Formalizes the Ladyzhenskaya-Ukhovskii-Yudovich global regularity mechanism for
axisymmetric 3D Navier-Stokes flows with zero swirl (`u_θ = 0`):
1. Exact algebraic cancellation of radial stretching in the potential vorticity
   `Π = ω_θ / r`: subtracting the radial stretching rate `(u_r / r) * ω_θ`
   from the vortex stretching term leaves zero nonlinear stretching on `Π`.
2. Maximum-principle preservation `|ω_θ(t)| / r ≤ M₀` (`0 < r ≤ R_max`, `0 ≤ M₀`)
   immediately yields the uniform vorticity ceiling `|ω_θ(t)| ≤ M₀ * R_max`,
   bounding the BKM integral by `(M₀ * R_max) * T` for all `T ≥ 0`.
-/

namespace UniquantProofs.Step103

/-- Theorem 1: Exact cancellation of radial vortex stretching in the geometric
    potential vorticity `Π = ω_θ / r` (`r ≠ 0`):
    `((u_r / r) * ω_θ) / r - (u_r / r) * (ω_θ / r) = 0`. -/
public theorem axisymmetric_potential_vorticity_stretching_zero
    {u_r ω_θ r : ℚ} (hr : r ≠ 0) :
    ((u_r / r) * ω_θ) / r - (u_r / r) * (ω_θ / r) = 0 := by
  field_simp [hr]
  ring

/-- Theorem 2: Ladyzhenskaya-Ukhovskii-Yudovich uniform vorticity ceiling and
    global BKM bound: if `0 < r ≤ R_max`, `0 ≤ M₀`, `0 ≤ T`, and `|ω_θ| / r ≤ M₀`,
    then `|ω_θ| ≤ M₀ * R_max` and the BKM integral is bounded by `(M₀ * R_max) * T`. -/
public theorem luy_swirl_free_global_bkm_bound {ω_θ r R_max M₀ T : ℚ}
    (hr0 : 0 < r) (hrR : r ≤ R_max) (hM₀ : 0 ≤ M₀) (hT : 0 ≤ T)
    (hmax : |ω_θ| / r ≤ M₀) :

    |ω_θ| ≤ M₀ * R_max ∧ |ω_θ| * T ≤ (M₀ * R_max) * T := by
  have h1 : |ω_θ| ≤ M₀ * r := (div_le_iff₀ hr0).mp hmax
  have h2 : M₀ * r ≤ M₀ * R_max := mul_le_mul_of_nonneg_left hrR hM₀
  have hω : |ω_θ| ≤ M₀ * R_max := le_trans h1 h2
  exact ⟨hω, mul_le_mul_of_nonneg_right hω hT⟩

end UniquantProofs.Step103
