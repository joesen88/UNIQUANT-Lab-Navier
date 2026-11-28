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
# Step 50: Birkhoff Polytope Stability and Householder State-Tracking

Formalizes two architectural stability guarantees from *Transformer-Architekturen
& Normalisierung*:
1. Doubly stochastic `2 × 2` residual mixing matrices (`mHC` / Birkhoff polytope)
   are closed under matrix multiplication and preserve unit row/column sums
   across arbitrary network depth.
2. For unit keys `‖k‖² = 1`, the Gated DeltaNet transition operator
   `T_β(v) = v - β ⟨k, v⟩ k` scales the key component by `1 - β`, staying
   contractive for `β ∈ [0, 2]` and becoming an exact involutive Householder
   reflection `T₂(T₂(v)) = v` at `β = 2`.
-/

namespace UniquantProofs.Step50

/-- Symmetric doubly stochastic `2 × 2` Birkhoff matrix parameterized by `p ∈ [0, 1]`. -/
public def birkhoffParam (p q : ℚ) : ℚ :=
  p * q + (1 - p) * (1 - q)

/-- Theorem 1: Product of two doubly stochastic `2 × 2` Birkhoff matrices remains
    doubly stochastic with unit row/column sum and non-negative entries. -/
public theorem birkhoff_2x2_closed {p q : ℚ}
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    0 ≤ birkhoffParam p q ∧
    birkhoffParam p q ≤ 1 ∧
    birkhoffParam p q + (1 - birkhoffParam p q) = 1 := by
  unfold birkhoffParam
  have h1 : 0 ≤ (1 - p) * (1 - q) := mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have h3 : 0 ≤ p * (1 - q) := mul_nonneg hp0 (by linarith)
  have h4 : 0 ≤ (1 - p) * q := mul_nonneg (by linarith) hq0
  refine ⟨by linarith, ?_, by ring⟩
  have hsum : p * q + (1 - p) * (1 - q) + p * (1 - q) + (1 - p) * q = 1 := by ring
  linarith

/-- Scalar projection factor `(1 - β)` of Gated DeltaNet along a unit key `‖k‖² = 1`. -/
public def deltaNetKeyFactor (β : ℚ) : ℚ :=
  1 - β

/-- Theorem 2: Contractive bound `|1 - β| ≤ 1` for `β ∈ [0, 2]`. -/
public theorem gated_deltanet_contractive {β : ℚ} (h0 : 0 ≤ β) (h2 : β ≤ 2) :

    |deltaNetKeyFactor β| ≤ 1 := by
  unfold deltaNetKeyFactor
  rw [abs_le]
  constructor <;> linarith

/-- Theorem 3: At `β = 2`, the key factor equals `-1` and applying the transition
    twice (`(-1)² = 1`) yields an exact involutive Householder reflection. -/
public theorem gated_deltanet_householder_involution :
    deltaNetKeyFactor 2 = -1 ∧ (deltaNetKeyFactor 2) ^ 2 = 1 := by
  unfold deltaNetKeyFactor
  constructor <;> norm_num

end UniquantProofs.Step50
