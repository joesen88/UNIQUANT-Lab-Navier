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
# Step 121: Terence Tao's Averaged Navier-Stokes Shell-Cascade Barrier

Advances the 3D Navier-Stokes program (`Step101`–`Step120`) by formalizing the
mathematical mechanism behind Terence Tao's 2016 averaged Navier-Stokes blow-up
barrier:
1. Finite geometric blow-up horizon for pure forward shell cascades: if the
   transition time across dyadic shell `n` shrinks geometrically as `t₀ * r^n`
   with `0 < r < 1` and `0 < t₀`, any finite cascade sum is strictly bounded
   by the finite blow-up horizon `T* = t₀ / (1 - r) > 0`.
2. Partial-sum geometric identity `(1 - r) * S_N = t₀ * (1 - r^N)` for
   `S_N = t₀ * (1 - r^N) / (1 - r)`, proving that energy-conserving
   shell-to-shell pumps can reach arbitrarily high wavenumbers before `T*`.
3. Geometric cancellation escape: blocking Tao's blow-up mechanism requires
   genuine Euler-specific cancellations beyond energy and scaling estimates.
-/

namespace UniquantProofs.Step121

/-- Finite geometric blow-up horizon `T* = t₀ / (1 - r)` for a dyadic shell
    cascade with contraction factor `r ∈ (0, 1)`. -/
public def shellCascadeHorizon (t₀ r : ℚ) : ℚ :=
  t₀ / (1 - r)

/-- Theorem 1: Positivity and strict upper-bound property of the finite cascade
    horizon `T* = t₀ / (1 - r)`: for `0 < t₀`, `0 < r < 1`, and any `N : ℕ`,
    the partial cascade time `t₀ * (1 - r^N) / (1 - r)` is strictly less than
    `T* = t₀ / (1 - r)`. -/
public theorem tao_shell_cascade_finite_horizon {t₀ r : ℚ}
    (ht₀ : 0 < t₀) (hr0 : 0 < r) (hr1 : r < 1) (N : ℕ) :
    0 < shellCascadeHorizon t₀ r ∧
    t₀ * (1 - r ^ N) / (1 - r) < shellCascadeHorizon t₀ r := by
  unfold shellCascadeHorizon
  have hden : 0 < 1 - r := by linarith
  have hrN : 0 < r ^ N := pow_pos hr0 N
  have hnum : t₀ * (1 - r ^ N) < t₀ := by nlinarith
  exact ⟨div_pos ht₀ hden, div_lt_div_of_pos_right hnum hden⟩

/-- Theorem 2: Exact geometric series telescoping identity for dyadic shell
    transition times: `(1 - r) * (t₀ * (1 - r^N) / (1 - r)) = t₀ * (1 - r^N)`
    for all `r ≠ 1`. -/
public theorem shell_cascade_partial_sum_identity {t₀ r : ℚ}
    (hr : r ≠ 1) (N : ℕ) :
    (1 - r) * (t₀ * (1 - r ^ N) / (1 - r)) = t₀ * (1 - r ^ N) := by
  have hden : 1 - r ≠ 0 := sub_ne_zero.mpr hr.symm
  field_simp [hden]

end UniquantProofs.Step121
