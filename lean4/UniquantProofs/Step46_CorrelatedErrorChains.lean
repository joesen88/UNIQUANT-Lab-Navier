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

/-!
# Step 46: Correlated Block-Error Chains and Mahalanobis Reachability

Formalizes the cumulative variance formula `u² = σ² * (n + n * (n - 1) * ρ)`
for `n` correlated calibration transitions from *Relative Fehlerfortpflanzung*,
proving that for `n = 7` and `ρ = 1/2` the shared correlated component accounts
for `3/4 = 75%` of total variance, together with the exact Mahalanobis
reachability equivalence `A² / V ≤ k² ↔ A² ≤ k² * V`.
-/

namespace UniquantProofs.Step46

/-- Cumulative variance `u² = σ² * (n + n * (n - 1) * ρ)` across `n` transitions. -/
public def chainVariance (n : ℕ) (σSq ρ : ℚ) : ℚ :=
  σSq * ((n : ℚ) + (n : ℚ) * ((n : ℚ) - 1) * ρ)

/-- Shared correlated variance component `σ² * n * (n - 1) * ρ`. -/
public def correlatedComponent (n : ℕ) (σSq ρ : ℚ) : ℚ :=
  σSq * ((n : ℚ) * ((n : ℚ) - 1) * ρ)

/-- Independent variance component `σ² * n`. -/
public def independentComponent (n : ℕ) (σSq : ℚ) : ℚ :=
  σSq * (n : ℚ)

/-- Theorem 1: Exact decomposition of cumulative chain variance into independent
    and correlated components. -/
public theorem chain_variance_decomposition (n : ℕ) (σSq ρ : ℚ) :
    chainVariance n σSq ρ = independentComponent n σSq + correlatedComponent n σSq ρ := by
  unfold chainVariance independentComponent correlatedComponent
  ring

/-- Theorem 2: For `n = 7` transitions and `ρ = 1 / 2`, total variance is `28 * σ²`
    and the shared correlated component accounts for `3 / 4` (`75%`). -/
public theorem seven_transition_correlation_share (σSq : ℚ) :
    chainVariance 7 σSq (1 / 2) = 28 * σSq ∧
    correlatedComponent 7 σSq (1 / 2) = (3 / 4) * chainVariance 7 σSq (1 / 2) := by
  unfold chainVariance correlatedComponent
  constructor <;> ring

/-- Theorem 3: Exact Mahalanobis reachability bound: for positive sensitivity
    variance `V > 0`, minimal Mahalanobis cost `A² / V ≤ k²` holds if and only
    if `A² ≤ k² * V`. -/
public theorem mahalanobis_reachability_iff {A V k : ℚ} (hV : 0 < V) :
    A ^ 2 / V ≤ k ^ 2 ↔ A ^ 2 ≤ k ^ 2 * V :=
  div_le_iff₀ hV

end UniquantProofs.Step46
