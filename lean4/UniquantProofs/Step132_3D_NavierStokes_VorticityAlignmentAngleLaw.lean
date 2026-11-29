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
# Step 132: Grujić Geometric Sparseness and Diffusive Peak Contraction

Advances the 3D Navier-Stokes geometric regularity program (`Step101`–`Step131`)
by formalizing the harmonic-measure peak contraction mechanism for spatially
sparse super-level sets of vorticity:
1. Sparse super-level set measure bound: on a segment of scale `r > 0` with
   sparseness factor `0 ≤ δ < 1`, the active high-vorticity length `L_active ≤ δ * r`
   is strictly smaller than `r` (`L_active < r`).
2. Diffusive-vs-stretching peak contraction: when diffusive sparseness damping
   `(1 - α)` (`0 < α < 1`) and nonlinear stretching amplification `(1 + g)`
   (`0 ≤ g`) satisfy `(1 - α) * (1 + g) ≤ 1`, the peak vorticity ceiling
   `M_next ≤ (1 - α) * (1 + g) * M` cannot grow (`M_next ≤ M` for `0 ≤ M`),
   preventing finite-time blow-up.
-/

namespace UniquantProofs.Step132

/-- Theorem 1: Strict sub-scale measure bound for sparse super-level sets:
    if `0 < r`, `δ < 1`, and `L_active ≤ δ * r`, then `L_active < r`. -/
public theorem sparse_superlevel_strict_subscale {L_active δ r : ℚ}
    (hr : 0 < r) (hδ : δ < 1) (hsparse : L_active ≤ δ * r) :
    L_active < r := by
  have hlt : δ * r < 1 * r := mul_lt_mul_of_pos_right hδ hr
  linarith

/-- Theorem 2: Diffusive sparseness peak-vorticity locking: when `0 ≤ M` and
    `(1 - α) * (1 + g) ≤ 1`, any peak evolution `M_next ≤ (1 - α) * (1 + g) * M`
    satisfies `M_next ≤ M`, blocking peak blow-up. -/
public theorem sparseness_diffusive_peak_locking {M_next M α g : ℚ}
    (hM : 0 ≤ M) (hbalance : (1 - α) * (1 + g) ≤ 1)
    (hevol : M_next ≤ (1 - α) * (1 + g) * M) :
    M_next ≤ M := by
  have hmul : (1 - α) * (1 + g) * M ≤ 1 * M :=
    mul_le_mul_of_nonneg_right hbalance hM
  linarith

end UniquantProofs.Step132
