/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Step 147: Probabilistic Timeless 3D Vector Force-Redirection Kernel

Unifies the user's paper axioms into a single timeless, purely linear,
probabilistically weighted 3D vector momentum theory over any spatial grid `ι`
(`[Fintype ι]`) and 3D force directions `Fin 3`:
1. Probabilistic 3D redirection kernel:
   `probRedirect P R M i d = ∑ j, P i j * (∑ c : Fin 3, R i j d c * M j c)`,
   combining spatial transition probabilities `0 ≤ P i j`, `∑ j, P i j = 1`
   with linear laminar directional redirection matrices `R i j : Fin 3 → Fin 3 → ℝ`.
2. Global 3D momentum conservation: when `P` is doubly stochastic (`∑ i, P i j = 1`)
   and each directional matrix preserves total directional impulse
   (`∑ d : Fin 3, R i j d c = 1`), the total spatial-directional momentum
   `∑ i, ∑ d, M i d` is conserved identically.
3. Unconditional laminar ceiling and uniqueness: for any non-expansive
   directional matrix (`∑ c, |R i j d c| ≤ 1`) and probability kernel
   (`0 ≤ P i j`, `∑ j, P i j = 1`), `|probRedirect P R M i d| ≤ M_max`,
   and under damping `0 < α ≤ 1` the timeless equilibrium
   `M i d = (1 - α) * probRedirect P R M i d + F_ext i d` is strictly unique.
-/

namespace UniquantProofs.Step147

open Finset

/-- Probabilistically weighted 3D linear momentum redirection operator
    combining transition probabilities `P i j` with 3D directional redirection `R i j`. -/
@[expose] public def probRedirect {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (M : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) : ℝ :=
  ∑ j : ι, P i j * (∑ c : Fin 3, R i j d c * M j c)

/-- Theorem 1 (Global 3D Momentum Conservation): If `∀ j, ∑ i, P i j = 1` and
    each directional matrix preserves total directional force
    (`∀ i j c, ∑ d : Fin 3, R i j d c = 1`), then total 3D momentum across all
    locations and directions is conserved (`∑ i, ∑ d, probRedirect P R M i d = ∑ j, ∑ c, M j c`). -/
public theorem probabilistic_3d_momentum_conserved {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ) (M : ι → Fin 3 → ℝ)
    (hPcol : ∀ j : ι, ∑ i : ι, P i j = 1)
    (hRcol : ∀ (i j : ι) (c : Fin 3), ∑ d : Fin 3, R i j d c = 1) :
    ∑ i : ι, ∑ d : Fin 3, probRedirect P R M i d = ∑ j : ι, ∑ c : Fin 3, M j c := by
  unfold probRedirect
  calc
    ∑ i : ι, ∑ d : Fin 3, ∑ j : ι, P i j * (∑ c : Fin 3, R i j d c * M j c)
      = ∑ i : ι, ∑ j : ι, ∑ d : Fin 3, P i j * (∑ c : Fin 3, R i j d c * M j c) := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ j : ι, ∑ i : ι, ∑ d : Fin 3, P i j * (∑ c : Fin 3, R i j d c * M j c) :=
          Finset.sum_comm
    _ = ∑ j : ι, ∑ i : ι, P i j * (∑ d : Fin 3, ∑ c : Fin 3, R i j d c * M j c) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.mul_sum]
    _ = ∑ j : ι, ∑ i : ι, P i j * (∑ c : Fin 3, M j c) := by
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [← Finset.sum_mul, hRcol i j c, one_mul]
    _ = ∑ j : ι, (∑ i : ι, P i j) * (∑ c : Fin 3, M j c) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [← Finset.sum_mul]
    _ = ∑ j : ι, ∑ c : Fin 3, M j c := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hPcol j, one_mul]

/-- Theorem 2 (Probabilistic Laminar 3D Ceiling): For valid transition
    probabilities `0 ≤ P i j`, `∑ j, P i j = 1` and laminar directional matrices
    `∑ c, |R i j d c| ≤ 1`, any bounded 3D momentum field `|M j c| ≤ M_max`
    (`0 ≤ M_max`) remains strictly bounded by `M_max` in every direction. -/
public theorem probabilistic_3d_laminar_bound {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ) (M : ι → Fin 3 → ℝ)
    (M_max : ℝ) (hMmax : 0 ≤ M_max)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j)
    (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (hM : ∀ (j : ι) (c : Fin 3), |M j c| ≤ M_max)
    (i : ι) (d : Fin 3) :

    |probRedirect P R M i d| ≤ M_max := by
  unfold probRedirect
  have hinner : ∀ j : ι, |∑ c : Fin 3, R i j d c * M j c| ≤ M_max := by
    intro j
    calc

      |∑ c : Fin 3, R i j d c * M j c|
        ≤ ∑ c : Fin 3, |R i j d c * M j c| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ c : Fin 3, |R i j d c| * |M j c| := by
          refine Finset.sum_congr rfl fun c _ => abs_mul (R i j d c) (M j c)
      _ ≤ ∑ c : Fin 3, |R i j d c| * M_max :=
          Finset.sum_le_sum fun c _ =>
            mul_le_mul_of_nonneg_left (hM j c) (abs_nonneg _)
      _ = (∑ c : Fin 3, |R i j d c|) * M_max :=
          (Finset.sum_mul univ (fun c => |R i j d c|) M_max).symm
      _ ≤ 1 * M_max := mul_le_mul_of_nonneg_right (hRnorm i j d) hMmax
      _ = M_max := one_mul M_max
  calc

    |∑ j : ι, P i j * (∑ c : Fin 3, R i j d c * M j c)|
      ≤ ∑ j : ι, |P i j * (∑ c : Fin 3, R i j d c * M j c)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, P i j * |∑ c : Fin 3, R i j d c * M j c| := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_mul, abs_of_nonneg (hPnonneg i j)]
    _ ≤ ∑ j : ι, P i j * M_max :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hinner j) (hPnonneg i j)
    _ = (∑ j : ι, P i j) * M_max :=
        (Finset.sum_mul univ (fun j => P i j) M_max).symm
    _ = M_max := by rw [hProw i, one_mul]

/-- Theorem 3 (Uniqueness of Probabilistic 3D Timeless Force Equilibrium):
    For `0 < α ≤ 1`, valid probability kernel `P`, and laminar directional
    matrices `R`, any two 3D momentum fields `M₁, M₂` satisfying
    `M i d = (1 - α) * probRedirect P R M i d + F_ext i d` are identical (`M₁ = M₂`). -/
public theorem probabilistic_3d_equilibrium_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F_ext M₁ M₂ : ι → Fin 3 → ℝ) (α : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j)
    (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (heq1 : ∀ (i : ι) (d : Fin 3), M₁ i d = (1 - α) * probRedirect P R M₁ i d + F_ext i d)
    (heq2 : ∀ (i : ι) (d : Fin 3), M₂ i d = (1 - α) * probRedirect P R M₂ i d + F_ext i d) :
    M₁ = M₂ := by
  funext i d
  let diff : ι × Fin 3 → ℝ := fun p => M₁ p.1 p.2 - M₂ p.1 p.2
  obtain ⟨pmax, _, hmax⟩ := Finset.exists_max_image univ (fun p => |diff p|) univ_nonempty
  set D := |diff pmax|
  have hDnonneg : 0 ≤ D := abs_nonneg _
  have hdiff_eq : diff pmax = (1 - α) * probRedirect P R (fun j c => M₁ j c - M₂ j c) pmax.1 pmax.2 := by
    dsimp [diff]
    rw [heq1 pmax.1 pmax.2, heq2 pmax.1 pmax.2]
    unfold probRedirect
    rw [add_sub_add_right_eq_sub, ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun c _ => by ring
  have hbound : |probRedirect P R (fun j c => M₁ j c - M₂ j c) pmax.1 pmax.2| ≤ D :=
    probabilistic_3d_laminar_bound P R (fun j c => M₁ j c - M₂ j c) D hDnonneg
      hPnonneg hProw hRnorm (fun j c => hmax (j, c) (mem_univ (j, c))) pmax.1 pmax.2
  have hstep : D ≤ (1 - α) * D := by
    calc
      D = |diff pmax| := rfl
      _ = |(1 - α) * probRedirect P R (fun j c => M₁ j c - M₂ j c) pmax.1 pmax.2| := by
          rw [hdiff_eq]
      _ = (1 - α) * |probRedirect P R (fun j c => M₁ j c - M₂ j c) pmax.1 pmax.2| := by
          rw [abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ (1 - α) * D := mul_le_mul_of_nonneg_left hbound (by linarith)
  have hDzero : D = 0 := by nlinarith
  have hle : |diff (i, d)| ≤ 0 := by
    have hm := hmax (i, d) (mem_univ (i, d))
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hle)

end UniquantProofs.Step147
