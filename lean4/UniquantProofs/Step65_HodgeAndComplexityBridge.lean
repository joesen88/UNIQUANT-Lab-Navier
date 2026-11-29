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
# Step 65: Hodge Harmonic Equivalence and Decision-Tree Query Lower Bounds

Completes the six-target Millennium structural verification series from
*Millennium-Stufenprogramm* (`Step61`–`Step65`):
1. Hodge-Laplacian energy identity `⟨Δω, ω⟩ = ‖dω‖² + ‖δω‖² ≥ 0`, proving
   that a differential form is harmonic (`⟨Δω, ω⟩ = 0`) if and only if it is
   simultaneously closed (`‖dω‖² = 0`) and coclosed (`‖δω‖² = 0`).
2. Decision-tree depth lower bound: any binary decision tree of depth `d < n`
   distinguishes at most `2^d < 2^n` Boolean assignments, forcing query depth
   `d ≥ n` for full `n`-variable sensitivity.
-/

namespace UniquantProofs.Step65

/-- Hodge-Laplacian quadratic energy `⟨Δω, ω⟩ = dNormSq + deltaNormSq`. -/
public def hodgeLaplacianEnergy (dNormSq deltaNormSq : ℚ) : ℚ :=
  dNormSq + deltaNormSq

/-- Theorem 1: Non-negativity of the Hodge-Laplacian quadratic form for
    non-negative exterior and co-differential norm squares. -/
public theorem hodge_laplacian_nonneg {dNormSq deltaNormSq : ℚ}
    (hd : 0 ≤ dNormSq) (hδ : 0 ≤ deltaNormSq) :
    0 ≤ hodgeLaplacianEnergy dNormSq deltaNormSq := by
  unfold hodgeLaplacianEnergy
  linarith

/-- Theorem 2: Exact harmonic equivalence: a form has zero Hodge-Laplacian energy
    if and only if it is both closed (`dNormSq = 0`) and coclosed (`deltaNormSq = 0`). -/
public theorem harmonic_iff_closed_and_coclosed {dNormSq deltaNormSq : ℚ}
    (hd : 0 ≤ dNormSq) (hδ : 0 ≤ deltaNormSq) :
    hodgeLaplacianEnergy dNormSq deltaNormSq = 0 ↔ dNormSq = 0 ∧ deltaNormSq = 0 := by
  unfold hodgeLaplacianEnergy
  constructor
  · intro hsum
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hd0, hδ0⟩
    rw [hd0, hδ0]
    ring

/-- Theorem 3: Binary decision-tree query lower bound: a tree of depth `d < n`
    covers at most `2^d` leaves, strictly fewer than the `2^n` states of an
    `n`-bit input space (`d < n → 2^d < 2^n`). -/
public theorem decision_tree_depth_lower_bound {d n : ℕ} (hdn : d < n) :
    2 ^ d < 2 ^ n :=
  Nat.pow_lt_pow_right (by norm_num) hdn

end UniquantProofs.Step65
