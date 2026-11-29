/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step149_ProbabilisticParticleMotionAndForces

namespace UniquantProofs.Step158

open Finset
open UniquantProofs.Step149

@[expose] public def dot3 (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

@[expose] public def momentumWeight {ι : Type*} [DecidableEq ι]
    (w₀ : ℝ) (M : ι → Fin 3 → ℝ) (e : ι → ι → Fin 3 → ℝ) (i j : ι) : ℝ :=
  if j = i then w₀ else max 0 (dot3 (M i) (e i j))

public theorem momentumWeight_nonneg_and_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w₀ : ℝ} (hw₀ : 0 < w₀) (M : ι → Fin 3 → ℝ) (e : ι → ι → Fin 3 → ℝ) (i : ι) :
    (∀ j : ι, 0 ≤ momentumWeight w₀ M e i j) ∧
    0 < ∑ k : ι, momentumWeight w₀ M e i k := by
  have hnonneg : ∀ j : ι, 0 ≤ momentumWeight w₀ M e i j := by
    intro j
    unfold momentumWeight
    split_ifs
    · exact le_of_lt hw₀
    · exact le_max_left 0 _
  refine ⟨hnonneg, ?_⟩
  have hle : momentumWeight w₀ M e i i ≤ ∑ k : ι, momentumWeight w₀ M e i k :=
    Finset.single_le_sum (fun k _ => hnonneg k) (mem_univ i)
  simp only [momentumWeight, ↓reduceIte] at hle
  exact lt_of_lt_of_le hw₀ hle

public theorem momentum_induced_transition_axioms {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w₀ : ℝ} (hw₀ : 0 < w₀) (M : ι → Fin 3 → ℝ) (e : ι → ι → Fin 3 → ℝ) (i : ι) :
    let P := forceTransitionProb (momentumWeight w₀ M e)
    (∀ j : ι, 0 ≤ P i j ∧ P i j ≤ 1) ∧ ∑ j : ι, P i j = 1 := by
  have hw := momentumWeight_nonneg_and_pos hw₀ M e i
  exact force_transition_prob_axioms (momentumWeight w₀ M e) i hw.1 hw.2

public theorem zero_momentum_particle_stays {ι : Type*} [Fintype ι] [DecidableEq ι]
    {w₀ : ℝ} (hw₀ : 0 < w₀) (M : ι → Fin 3 → ℝ) (e : ι → ι → Fin 3 → ℝ) (i : ι)
    (hzero : ∀ d : Fin 3, M i d = 0) :
    forceTransitionProb (momentumWeight w₀ M e) i i = 1 := by
  refine zero_force_particle_rest (momentumWeight w₀ M e) i ?_ ?_
  · intro j hji
    unfold momentumWeight dot3
    simp only [hji, ↓reduceIte, hzero, zero_mul, add_zero, max_self]
  · unfold momentumWeight
    simp only [↓reduceIte]
    exact hw₀

end UniquantProofs.Step158
