/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step155_CompleteTimelessProbabilisticClosure
public import UniquantProofs.Step156_NeumannLimitExistenceTheorem
public import UniquantProofs.Step157_Euclidean3DRotationRedirection
public import UniquantProofs.Step158_MomentumToTransitionCoupling

namespace UniquantProofs.Step159

open Finset
open UniquantProofs.Step147 UniquantProofs.Step148 UniquantProofs.Step149
open UniquantProofs.Step154 UniquantProofs.Step156 UniquantProofs.Step157 UniquantProofs.Step158

public theorem grand_timeless_3d_unified_theorem
    {ι : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    (w₀ : ℝ) (hw₀ : 0 < w₀)
    (M_ref : ι → Fin 3 → ℝ) (e : ι → ι → Fin 3 → ℝ)
    (θ : ι → ι → ℝ) (hθ : ∀ i j : ι, 0 ≤ θ i j ∧ θ i j ≤ 1)
    (F_ext : ι → Fin 3 → ℝ) (α F_max φ ψ : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hFmax : 0 ≤ F_max)
    (hF : ∀ (i : ι) (d : Fin 3), |F_ext i d| ≤ F_max) :
    let P := forceTransitionProb (momentumWeight w₀ M_ref e)
    let R := fun u v => convexRedirect3D (θ u v) id3D cycle3D
    let M_star := neumannEquilibriumLimit P R α F_ext
    (∀ i : ι, ∑ j : ι, P i j = 1) ∧
    (∀ (i : ι) (d : Fin 3), M_star i d = (1 - α) * probRedirect P R M_star i d + F_ext i d) ∧
    (∀ (i : ι) (d : Fin 3), |M_star i d| ≤ F_max / α) ∧
    (∀ v : Fin 3 → ℝ, euclidNormSq3 (rotX ψ (rotZ φ v)) = euclidNormSq3 v) := by
  have hw := fun i => momentumWeight_nonneg_and_pos hw₀ M_ref e i
  have hPnonneg : ∀ i j : ι, 0 ≤ forceTransitionProb (momentumWeight w₀ M_ref e) i j :=
    fun i j => ((force_transition_prob_axioms _ i (hw i).1 (hw i).2).1 j).1
  have hProw : ∀ i : ι, ∑ j : ι, forceTransitionProb (momentumWeight w₀ M_ref e) i j = 1 :=
    fun i => (force_transition_prob_axioms _ i (hw i).1 (hw i).2).2
  have hRnorm : ∀ (u v : ι) (d : Fin 3), ∑ c : Fin 3, |convexRedirect3D (θ u v) id3D cycle3D d c| ≤ 1 :=
    fun u v d => (convexRedirect3D_laminar_and_conserving (hθ u v).1 (hθ u v).2
      id3D_laminar_and_conserving.1 cycle3D_laminar_and_conserving.1
      id3D_laminar_and_conserving.2 cycle3D_laminar_and_conserving.2).1 d
  refine ⟨hProw, ?_, ?_, fun v => composite3DRotation_preserves_norm φ ψ v⟩
  · intro i d
    exact neumannEquilibriumLimit_solves_balance _ _ F_ext α F_max
      hα0 hα1 hFmax hPnonneg hProw hRnorm hF i d
  · intro i d
    exact timeless_equilibrium_global_ceiling _ _ F_ext
      (neumannEquilibriumLimit _ _ α F_ext) α F_max
      hα0 hα1 hPnonneg hProw hRnorm hF
      (fun j c => neumannEquilibriumLimit_solves_balance _ _ F_ext α F_max
        hα0 hα1 hFmax hPnonneg hProw hRnorm hF j c) i d

end UniquantProofs.Step159
