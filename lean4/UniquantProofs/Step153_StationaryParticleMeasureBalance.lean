/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step149_ProbabilisticParticleMotionAndForces

/-!
# Step 153: Timeless Stationary Particle Distribution and Detailed Balance

Proves the equilibrium particle-distribution laws induced by the user's
force-weighted transition probabilities `P = forceTransitionProb w` (`Step149`),
without any time-evolution parameter:
1. Detailed balance implies timeless stationarity (`detailed_balance_implies_stationary`):
   whenever a particle distribution `π : ι → ℝ` satisfies local flux symmetry
   `∀ i j, π i * forceTransitionProb w i j = π j * forceTransitionProb w j i`
   with positive local force partition sums `0 < ∑ k, w j k`, `π` is an exact
   stationary equilibrium (`∑ i, π i * forceTransitionProb w i j = π j`).
2. Zero net spatial particle flux (`detailed_balance_zero_net_flux`): under
   detailed balance, net particle exchange `π i * P(i → j) - π j * P(j → i)`
   vanishes identically between every pair of locations `(i, j)`.
3. Non-negativity preservation (`stationary_distribution_nonneg`): if `π ≥ 0`
   and `w ≥ 0` with `0 < ∑ k, w i k`, the induced stationary update
   `∑ i, π i * forceTransitionProb w i j` is everywhere non-negative.
-/

namespace UniquantProofs.Step153

open Finset
open UniquantProofs.Step149

/-- Theorem 1 (Detailed Balance Implies Timeless Stationarity): If `π : ι → ℝ`
    satisfies `∀ i j, π i * P(i → j) = π j * P(j → i)` for `P = forceTransitionProb w`
    and `0 < ∑ k, w j k`, then `∑ i, π i * P(i → j) = π j` at every location `j`. -/
public theorem detailed_balance_implies_stationary {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (π : ι → ℝ)
    (hwnonneg : ∀ j k : ι, 0 ≤ w j k)
    (hwpos : ∀ j : ι, 0 < ∑ k : ι, w j k)
    (hdb : ∀ i j : ι,
      π i * forceTransitionProb w i j = π j * forceTransitionProb w j i)
    (j : ι) :
    ∑ i : ι, π i * forceTransitionProb w i j = π j := by
  have hrow : ∑ i : ι, forceTransitionProb w j i = 1 :=
    (force_transition_prob_axioms w j (hwnonneg j) (hwpos j)).2
  calc
    ∑ i : ι, π i * forceTransitionProb w i j
      = ∑ i : ι, π j * forceTransitionProb w j i :=
          Finset.sum_congr rfl fun i _ => hdb i j
    _ = π j * ∑ i : ι, forceTransitionProb w j i :=
          (Finset.mul_sum univ (fun i => forceTransitionProb w j i) (π j)).symm
    _ = π j * 1 := by rw [hrow]
    _ = π j := mul_one (π j)

/-- Theorem 2 (Zero Net Spatial Particle Flux): Under detailed balance, the
    net particle exchange between any two spatial locations `i` and `j` is zero. -/
public theorem detailed_balance_zero_net_flux {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (π : ι → ℝ)
    (hdb : ∀ i j : ι,
      π i * forceTransitionProb w i j = π j * forceTransitionProb w j i)
    (i j : ι) :
    π i * forceTransitionProb w i j - π j * forceTransitionProb w j i = 0 :=
  sub_eq_zero.mpr (hdb i j)

/-- Theorem 3 (Non-Negativity of Induced Particle Density): For non-negative
    particle density `π ≥ 0` and non-negative force weights `w ≥ 0`, the
    probability-weighted spatial distribution `∑ i, π i * forceTransitionProb w i j`
    is non-negative everywhere. -/
public theorem stationary_distribution_nonneg {ι : Type*} [Fintype ι]
    (w : ι → ι → ℝ) (π : ι → ℝ)
    (hπ : ∀ i : ι, 0 ≤ π i)
    (hwnonneg : ∀ i j : ι, 0 ≤ w i j)
    (hwpos : ∀ i : ι, 0 < ∑ k : ι, w i k)
    (j : ι) :
    0 ≤ ∑ i : ι, π i * forceTransitionProb w i j := by
  refine Finset.sum_nonneg fun i _ => ?_
  have hp : 0 ≤ forceTransitionProb w i j :=
    ((force_transition_prob_axioms w i (hwnonneg i) (hwpos i)).1 j).1
  exact mul_nonneg (hπ i) hp

end UniquantProofs.Step153
