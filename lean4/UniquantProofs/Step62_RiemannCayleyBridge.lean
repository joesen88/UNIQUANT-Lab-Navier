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
# Step 62: Riemann Cayley Unit-Circle Equivalence and Self-Adjoint Spectral Reality

Formalizes two spectral bridges toward the Riemann Hypothesis from
*Millennium-Stufenprogramm* and *Zeit-Raum-Zerlegung*:
1. Under the Cayley map `z = 1 - 1 / ρ` for `ρ = σ + i t ≠ 0`, the squared
   modulus satisfies `|z|² - 1 = (1 - 2 * σ) / (σ² + t²)`, proving the exact
   equivalence `|1 - 1 / ρ|² = 1 ↔ σ = 1 / 2`.
2. Any real symmetric `2 × 2` Hilbert-Pólya operator matrix `[[a, b], [b, d]]`
   has non-negative characteristic discriminant `(a - d)² + 4 * b² ≥ 0`,
   guaranteeing purely real eigenvalues.
-/

namespace UniquantProofs.Step62

/-- Squared modulus `|1 - 1 / (σ + i t)|² = ((σ - 1)² + t²) / (σ² + t²)`. -/
public def cayleyModulusSq (σ t : ℚ) : ℚ :=
  ((σ - 1) ^ 2 + t ^ 2) / (σ ^ 2 + t ^ 2)

/-- Theorem 1: Exact algebraic identity `|1 - 1/ρ|² - 1 = (1 - 2*σ) / (σ² + t²)`
    for any nonzero `ρ = σ + i t` (`σ² + t² ≠ 0`). -/
public theorem cayley_unit_circle_excess {σ t : ℚ} (hρ : σ ^ 2 + t ^ 2 ≠ 0) :
    cayleyModulusSq σ t - 1 = (1 - 2 * σ) / (σ ^ 2 + t ^ 2) := by
  unfold cayleyModulusSq
  field_simp [hρ]
  ring

/-- Theorem 2: Exact equivalence `|1 - 1 / ρ|² = 1 ↔ σ = 1 / 2`: a nontrivial zero
    lies on the critical line if and only if its Cayley image lies on the unit circle. -/
public theorem cayley_unit_circle_iff_critical_line {σ t : ℚ} (hρ : σ ^ 2 + t ^ 2 ≠ 0) :
    cayleyModulusSq σ t = 1 ↔ σ = 1 / 2 := by
  have hex := cayley_unit_circle_excess hρ
  constructor
  · intro h1
    have hzero : (1 - 2 * σ) / (σ ^ 2 + t ^ 2) = 0 := by linarith
    have hnum : 1 - 2 * σ = 0 := (div_eq_zero_iff.mp hzero).resolve_right hρ
    linarith
  · intro hhalf
    rw [hhalf] at hex ⊢
    have hzero : (1 - 2 * (1 / 2 : ℚ)) / ((1 / 2) ^ 2 + t ^ 2) = 0 := by ring
    linarith

/-- Characteristic polynomial discriminant `(a - d)² + 4 * b²` of a symmetric
    `2 × 2` operator `[[a, b], [b, d]]`. -/
public def sym2x2Discriminant (a b d : ℚ) : ℚ :=
  (a - d) ^ 2 + 4 * b ^ 2

/-- Theorem 3: Every symmetric `2 × 2` Hilbert-Pólya matrix has non-negative
    discriminant `Δ ≥ 0`, ensuring exclusively real eigenvalues. -/
public theorem symmetric_operator_real_spectrum (a b d : ℚ) :
    0 ≤ sym2x2Discriminant a b d := by
  unfold sym2x2Discriminant
  have h1 : 0 ≤ (a - d) ^ 2 := sq_nonneg (a - d)
  have h2 : 0 ≤ b ^ 2 := sq_nonneg b
  linarith

end UniquantProofs.Step62
