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
# Step 137: Ladyzhenskaya L^4 Interpolation Inequality in 2D vs. 3D

Advances the 3D Navier-Stokes functional-analytic chain (`Step128`, `Step136`)
by formalizing the exact exponent jump in Ladyzhenskaya's `L^4` interpolation:
1. 2D Ladyzhenskaya envelope `C₂ * E * Z`: from `uL4Fourth ≤ C₂ * E * Z` with
   `0 ≤ C₂`, `E ≤ E₀`, and `Z ≤ Z_max`, `uL4Fourth` is linearly controlled in
   both energy and enstrophy (`≤ C₂ * E₀ * Z_max`).
2. 3D Ladyzhenskaya squared envelope `C₃Sq * E * Z^3`: from
   `uL4Fourth ^ 2 ≤ C₃Sq * E * Z^3` with `0 ≤ C₃Sq`, `0 ≤ E ≤ E₀`, and
   `0 ≤ Z ≤ Z_max`, the eighth power `‖u‖₄⁸` is bounded by `C₃Sq * E₀ * Z_max^3`.
-/

namespace UniquantProofs.Step137

/-- Theorem 1: 2D Ladyzhenskaya linear energy-enstrophy `L^4` envelope:
    if `0 ≤ C₂`, `0 ≤ E ≤ E₀`, `0 ≤ Z ≤ Z_max`, and `uL4Fourth ≤ C₂ * E * Z`,
    then `uL4Fourth ≤ C₂ * E₀ * Z_max`. -/
public theorem ladyzhenskaya_2d_linear_envelope
    {uL4Fourth C₂ E E₀ Z Z_max : ℚ}
    (hC : 0 ≤ C₂) (hE0 : 0 ≤ E) (hEE : E ≤ E₀) (hZ0 : 0 ≤ Z) (hZZ : Z ≤ Z_max)
    (hinterp : uL4Fourth ≤ C₂ * E * Z) :
    uL4Fourth ≤ C₂ * E₀ * Z_max := by
  have hE0nonneg : 0 ≤ E₀ := le_trans hE0 hEE
  have h1 : C₂ * E * Z ≤ C₂ * E₀ * Z :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEE hC) hZ0
  have h2 : C₂ * E₀ * Z ≤ C₂ * E₀ * Z_max :=
    mul_le_mul_of_nonneg_left hZZ (mul_nonneg hC hE0nonneg)
  linarith

/-- Theorem 2: 3D Ladyzhenskaya cubic-enstrophy `L^4` envelope:
    if `0 ≤ C₃Sq`, `0 ≤ E ≤ E₀`, `0 ≤ Z ≤ Z_max`, and
    `uL4Eighth ≤ C₃Sq * E * Z^3`, then `uL4Eighth ≤ C₃Sq * E₀ * Z_max^3`. -/
public theorem ladyzhenskaya_3d_cubic_envelope
    {uL4Eighth C₃Sq E E₀ Z Z_max : ℚ}
    (hC : 0 ≤ C₃Sq) (hE0 : 0 ≤ E) (hEE : E ≤ E₀) (hZ0 : 0 ≤ Z) (hZZ : Z ≤ Z_max)
    (hinterp : uL4Eighth ≤ C₃Sq * E * Z ^ 3) :
    uL4Eighth ≤ C₃Sq * E₀ * Z_max ^ 3 := by
  have hE0nonneg : 0 ≤ E₀ := le_trans hE0 hEE
  have hZ3nonneg : 0 ≤ Z ^ 3 := pow_nonneg hZ0 3
  have hZ3le : Z ^ 3 ≤ Z_max ^ 3 := pow_le_pow_left₀ hZ0 hZZ 3
  have h1 : C₃Sq * E * Z ^ 3 ≤ C₃Sq * E₀ * Z ^ 3 :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hEE hC) hZ3nonneg
  have h2 : C₃Sq * E₀ * Z ^ 3 ≤ C₃Sq * E₀ * Z_max ^ 3 :=
    mul_le_mul_of_nonneg_left hZ3le (mul_nonneg hC hE0nonneg)
  linarith

end UniquantProofs.Step137
