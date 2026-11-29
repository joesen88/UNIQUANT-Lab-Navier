/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step150_TimelessProbabilisticFluidMasterTheorem
public import UniquantProofs.Step151_TimelessForceSuperpositionPrinciple
public import UniquantProofs.Step152_NeumannCauchyConvergenceAndErrorBound
public import UniquantProofs.Step153_StationaryParticleMeasureBalance
public import UniquantProofs.Step154_Laminar3DRedirectionMatrices

/-!
# Step 155: Complete End-to-End Closure of the Timeless Probabilistic 3D System (`Step01`–`Step155`)

Completes the 155-module milestone by uniting every constructive, probabilistic,
superposition, convergence, and stationary-measure theorem of the user's
timeless linear 3D force-particle framework (`Step146`–`Step154`) into a single
kernel-verified closure theorem (`0 sorry`) instantiated with explicit 3D
convex laminar redirection operators `R i j = convexRedirect3D (θ i j) id3D cycle3D`:
1. Constructive 3D laminar redirection verification (`Step154`).
2. Force-induced Kolmogorov transition probabilities `P = forceTransitionProb w` (`Step149`).
3. Exact linear equilibrium superposition `a • M₁ + b • M₂` for `a • F₁ + b • F₂` (`Step151`).
4. Quantitative Neumann Cauchy tail bound `((1 - α)^(N + 1) / α) * F_max` (`Step152`).
5. Stationary particle measure `∑ i, π i * P i j = π j` under detailed balance (`Step153`).
6. Global ceiling `|M₁ i d| ≤ F_max / α` and uniqueness `M₁ = M₂` without turbulence (`Step150`).
-/

namespace UniquantProofs.Step155

open Finset
open UniquantProofs.Step147
open UniquantProofs.Step148
open UniquantProofs.Step149
open UniquantProofs.Step150
open UniquantProofs.Step151
open UniquantProofs.Step152
open UniquantProofs.Step153
open UniquantProofs.Step154

/-- Complete Closure Theorem (`155 / 155` modules): Full end-to-end verification
    of the timeless, purely linear, probabilistically weighted 3D force and
    particle-distribution framework with explicit 3D laminar redirection (`0 sorry`). -/
public theorem complete_timeless_probabilistic_3d_closure
    {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ι → ℝ) (θ : ι → ι → ℝ)
    (F₁ F₂ M₁ M₂ M₁_alt : ι → Fin 3 → ℝ) (π : ι → ℝ)
    (α F_max a b : ℝ) (N m : ℕ)
    (hwnonneg : ∀ i j : ι, 0 ≤ w i j)
    (hwpos : ∀ i : ι, 0 < ∑ k : ι, w i k)
    (hθ : ∀ i j : ι, 0 ≤ θ i j ∧ θ i j ≤ 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hFmax : 0 ≤ F_max)
    (hF1 : ∀ (i : ι) (d : Fin 3), |F₁ i d| ≤ F_max)
    (heq1 : ∀ (i : ι) (d : Fin 3),
      M₁ i d = (1 - α) * probRedirect (forceTransitionProb w)
        (fun u v => convexRedirect3D (θ u v) id3D cycle3D) M₁ i d + F₁ i d)
    (heq1_alt : ∀ (i : ι) (d : Fin 3),
      M₁_alt i d = (1 - α) * probRedirect (forceTransitionProb w)
        (fun u v => convexRedirect3D (θ u v) id3D cycle3D) M₁_alt i d + F₁ i d)
    (heq2 : ∀ (i : ι) (d : Fin 3),
      M₂ i d = (1 - α) * probRedirect (forceTransitionProb w)
        (fun u v => convexRedirect3D (θ u v) id3D cycle3D) M₂ i d + F₂ i d)
    (hdb : ∀ i j : ι,
      π i * forceTransitionProb w i j = π j * forceTransitionProb w j i) :
    let P := forceTransitionProb w
    let R := fun u v => convexRedirect3D (θ u v) id3D cycle3D
    (∀ i : ι, ∑ j : ι, P i j = 1) ∧
    (∀ (i : ι) (d : Fin 3),
      (a * M₁ i d + b * M₂ i d) =
        (1 - α) * probRedirect P R (fun j c => a * M₁ j c + b * M₂ j c) i d +
          (a * F₁ i d + b * F₂ i d)) ∧
    (∀ (i : ι) (d : Fin 3),
      |neumannPartialSum P R α (N + m) F₁ i d -
        neumannPartialSum P R α N F₁ i d| ≤
        ((1 - α) ^ (N + 1) / α) * F_max) ∧
    (∀ j : ι, ∑ i : ι, π i * P i j = π j) ∧
    (∀ (i : ι) (d : Fin 3), |M₁ i d| ≤ F_max / α) ∧
    M₁ = M₁_alt := by
  intro P R
  have hRnorm : ∀ (u v : ι) (d : Fin 3), ∑ c : Fin 3, |R u v d c| ≤ 1 := by
    intro u v d
    exact (convexRedirect3D_laminar_and_conserving (hθ u v).1 (hθ u v).2
      id3D_laminar_and_conserving.1 cycle3D_laminar_and_conserving.1
      id3D_laminar_and_conserving.2 cycle3D_laminar_and_conserving.2).1 d
  have hPaxioms : ∀ i : ι,
      (∀ j : ι, 0 ≤ P i j ∧ P i j ≤ 1) ∧ ∑ j : ι, P i j = 1 :=
    fun i => force_transition_prob_axioms w i (hwnonneg i) (hwpos i)
  have hPnonneg : ∀ i j : ι, 0 ≤ P i j := fun i j => (hPaxioms i).1 j |>.1
  have hProw : ∀ i : ι, ∑ j : ι, P i j = 1 := fun i => (hPaxioms i).2
  refine ⟨hProw, ?_, ?_, ?_, ?_, ?_⟩
  · intro i d
    exact timeless_equilibrium_superposition P R F₁ F₂ M₁ M₂ α a b heq1 heq2 i d
  · intro i d
    exact neumann_tail_geometric_bound P R F₁ α F_max N m
      hα0 hα1 hFmax hPnonneg hProw hRnorm hF1 i d
  · intro j
    exact detailed_balance_implies_stationary w π hwnonneg hwpos hdb j
  · intro i d
    exact timeless_equilibrium_global_ceiling P R F₁ M₁ α F_max
      hα0 hα1 hPnonneg hProw hRnorm hF1 heq1 i d
  · exact probabilistic_3d_equilibrium_unique P R F₁ M₁ M₁_alt α
      hα0 hα1 hPnonneg hProw hRnorm heq1 heq1_alt

end UniquantProofs.Step155
