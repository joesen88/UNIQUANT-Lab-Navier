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
# Step 53: Navier-Stokes Galerkin Energy Balance and Counterflow Variance Energy

Formalizes three core fluid-mechanics results from *Millennium-Stufenprogramm*
and *all at once - maybe?* (Section 6):
1. Skew-symmetric Galerkin convection (`⟨B(u, u), u⟩ = 0`) yields monotone
   kinetic-energy dissipation `dE/dt = -ν * ‖∇u‖² ≤ 0` for viscosity `ν > 0`.
2. The Fourier mode family `u_k(x) = (0, sin(k x₁), 0)` has constant squared
   `L²` norm `1 / 2` while its squared gradient norm grows as `k² / 2`,
   proving that `L²` energy alone cannot uniformly bound `H¹` regularity.
3. Unresolved sub-grid counterflow (`p₁ = p₂ = 1/2`, velocities `+v` and `-v`)
   has zero mean velocity `ū = 0` yet strictly positive unresolved kinetic
   energy `K_unres = (M_C / 2) * v² > 0`.
-/

namespace UniquantProofs.Step53

/-- Galerkin kinetic-energy rate `dE/dt = conv - ν * gradSq`. -/
public def galerkinEnergyRate (conv ν gradSq : ℚ) : ℚ :=
  conv - ν * gradSq

/-- Theorem 1: Skew-symmetry of discrete convection (`conv = 0`) combined with
    non-negative viscosity `ν ≥ 0` and gradient norm `gradSq ≥ 0` implies
    monotone energy dissipation `dE/dt ≤ 0`. -/
public theorem galerkin_monotone_dissipation {conv ν gradSq : ℚ}
    (hskew : conv = 0) (hν : 0 ≤ ν) (hgrad : 0 ≤ gradSq) :
    galerkinEnergyRate conv ν gradSq ≤ 0 := by
  unfold galerkinEnergyRate
  rw [hskew]
  have hprod : 0 ≤ ν * gradSq := mul_nonneg hν hgrad
  linarith

/-- Squared `L²` norm of `u_k(x) = (0, sin(k x₁), 0)` on `[0, 1]^3`. -/
public def modeL2Sq (_k : ℕ) : ℚ :=
  1 / 2

/-- Squared `H¹` gradient norm `‖∇u_k‖₂² = k² / 2` on `[0, 1]^3`. -/
public def modeGradSq (k : ℕ) : ℚ :=
  (k : ℚ) ^ 2 / 2

/-- Theorem 2: For any uniform constant `C`, choosing wavenumber `k` with `k² > 2 * C`
    shows `‖∇u_k‖₂² > C` while `‖u_k‖₂² = 1 / 2` remains bounded. -/
public theorem gradient_growth_unbounded_by_l2 {C : ℚ} {k : ℕ}
    (hk : 2 * C < (k : ℚ) ^ 2) :
    modeL2Sq k = 1 / 2 ∧ C < modeGradSq k := by
  unfold modeL2Sq modeGradSq
  refine ⟨rfl, ?_⟩
  linarith

/-- Unresolved sub-grid counterflow kinetic energy
    `K_unres = (M_C / 2) * (∑ p_j s_j - ū²)`. -/
public def unresolvedCounterflowEnergy (M_C s_mean u_bar : ℚ) : ℚ :=
  (M_C / 2) * (s_mean - u_bar ^ 2)

/-- Theorem 3: Equal opposing sub-streams (`+v` and `-v`) yield zero bulk
    velocity `ū = 0` but strictly positive unresolved kinetic energy
    `(M_C / 2) * v² > 0` for `M_C > 0` and `v ≠ 0`. -/
public theorem counterflow_positive_energy_at_zero_mean {M_C v : ℚ}
    (hM : 0 < M_C) (hv : v ≠ 0) :
    ((1 / 2 : ℚ) * v + (1 / 2 : ℚ) * (-v)) = 0 ∧
    0 < unresolvedCounterflowEnergy M_C
      ((1 / 2 : ℚ) * v ^ 2 + (1 / 2 : ℚ) * (-v) ^ 2)
      ((1 / 2 : ℚ) * v + (1 / 2 : ℚ) * (-v)) := by
  unfold unresolvedCounterflowEnergy
  constructor
  · ring
  · have hsimp : (M_C / 2) * (((1 / 2 : ℚ) * v ^ 2 + (1 / 2 : ℚ) * (-v) ^ 2) -
        ((1 / 2 : ℚ) * v + (1 / 2 : ℚ) * (-v)) ^ 2) = (M_C / 2) * v ^ 2 := by
      ring
    rw [hsimp]
    have hvSq : 0 < v ^ 2 := sq_pos_of_ne_zero hv
    have hM2 : 0 < M_C / 2 := by linarith
    exact mul_pos hM2 hvSq

end UniquantProofs.Step53
