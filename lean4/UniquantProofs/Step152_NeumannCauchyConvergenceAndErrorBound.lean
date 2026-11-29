/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step148_TimelessNeumannSeriesExistence

/-!
# Step 152: Geometric Tail Bound and Cauchy Convergence of the Neumann Series

Proves quantitative convergence and error control for the constructive Neumann
series (`neumannPartialSum`) in the timeless 3D force-momentum theory:
1. Iterated laminar bound (`iterRedirect_laminar_bound`): every `k`-fold
   probabilistic 3D force redirection `K^k(F_ext)` preserves a uniform ceiling
   `F_max ≥ 0`.
2. Explicit geometric tail bound (`neumann_tail_geometric_bound`): for all
   `0 < α ≤ 1`, `F_max ≥ 0`, and `m : ℕ`, the partial-sum increment
   `S_{N + m} - S_N` satisfies
   `|S_{N + m} i d - S_N i d| ≤ ((1 - α)^(N + 1) / α) * F_max`,
   establishing uniform Cauchy convergence of the Neumann series.
-/

namespace UniquantProofs.Step152

open Finset
open UniquantProofs.Step147
open UniquantProofs.Step148

/-- Theorem 1 (Iterated Laminar Ceiling): If `|F_ext j c| ≤ F_max` everywhere
    with `0 ≤ F_max`, then `|iterRedirect P R k F_ext i d| ≤ F_max` for every
    iteration count `k : ℕ`, node `i : ι`, and 3D component `d : Fin 3`. -/
public theorem iterRedirect_laminar_bound {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F_ext : ι → Fin 3 → ℝ) (F_max : ℝ)
    (hFmax : 0 ≤ F_max)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j)
    (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (hF : ∀ (i : ι) (d : Fin 3), |F_ext i d| ≤ F_max)
    (k : ℕ) (i : ι) (d : Fin 3) :

    |iterRedirect P R k F_ext i d| ≤ F_max := by
  induction k generalizing i d with
  | zero =>
    unfold iterRedirect
    exact hF i d
  | succ n ih =>
    unfold iterRedirect
    exact probabilistic_3d_laminar_bound P R (iterRedirect P R n F_ext) F_max
      hFmax hPnonneg hProw hRnorm ih i d

/-- Helper lemma: `S_{N + m} - S_N = ∑ j ∈ range m, (1 - α)^(N + 1 + j) * K^(N + 1 + j)(F_ext)`. -/
public theorem neumann_diff_range {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (α : ℝ) (N m : ℕ) (F_ext : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) :
    neumannPartialSum P R α (N + m) F_ext i d -
      neumannPartialSum P R α N F_ext i d =
      ∑ j ∈ Finset.range m,
        (1 - α) ^ (N + 1 + j) * iterRedirect P R (N + 1 + j) F_ext i d := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have heq : N + (m + 1) + 1 = (N + m + 1) + 1 := by omega
    have hidx : N + m + 1 = N + 1 + m := by omega
    unfold neumannPartialSum at ih ⊢
    rw [hidx] at ih
    rw [heq, Finset.sum_range_succ,
      Finset.sum_range_succ (f := fun j =>
        (1 - α) ^ (N + 1 + j) * iterRedirect P R (N + 1 + j) F_ext i d),
      hidx]
    linarith

/-- Helper lemma: finite geometric tail bound by induction on `m`. -/
public theorem geom_range_tail_bound {α : ℝ} (hα0 : 0 < α) (_hα1 : α ≤ 1) (N m : ℕ) :
    ∑ j ∈ Finset.range m, (1 - α) ^ (N + 1 + j) ≤
      ((1 - α) ^ (N + 1) - (1 - α) ^ (N + 1 + m)) / α := by
  rw [le_div_iff₀ hα0]
  induction m with
  | zero =>
    simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hpow : (1 - α) ^ (N + 1 + (m + 1)) = (1 - α) ^ (N + 1 + m) * (1 - α) := by
      have heq : N + 1 + (m + 1) = (N + 1 + m) + 1 := by omega
      rw [heq, pow_succ]
    rw [hpow]
    nlinarith

/-- Theorem 2 (Geometric Tail & Cauchy Bound for Neumann Partial Sums):
    For `0 < α ≤ 1`, `0 ≤ F_max`, and `|F_ext j c| ≤ F_max`, the increment
    between partial sums `N + m` and `N` satisfies
    `|neumannPartialSum P R α (N + m) F_ext i d - neumannPartialSum P R α N F_ext i d| ≤
      ((1 - α) ^ (N + 1) / α) * F_max`. -/
public theorem neumann_tail_geometric_bound {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F_ext : ι → Fin 3 → ℝ) (α F_max : ℝ) (N m : ℕ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hFmax : 0 ≤ F_max)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j)
    (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (hF : ∀ (i : ι) (d : Fin 3), |F_ext i d| ≤ F_max)
    (i : ι) (d : Fin 3) :
    |neumannPartialSum P R α (N + m) F_ext i d -
      neumannPartialSum P R α N F_ext i d| ≤
      ((1 - α) ^ (N + 1) / α) * F_max := by
  have h1α_nonneg : 0 ≤ 1 - α := by linarith
  rw [neumann_diff_range]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ j ∈ Finset.range m,

      |(1 - α) ^ (N + 1 + j) * iterRedirect P R (N + 1 + j) F_ext i d| ≤
        (1 - α) ^ (N + 1 + j) * F_max := by
    intro j _
    rw [abs_mul, abs_of_nonneg (pow_nonneg h1α_nonneg _)]
    exact mul_le_mul_of_nonneg_left
      (iterRedirect_laminar_bound P R F_ext F_max hFmax hPnonneg hProw hRnorm hF (N + 1 + j) i d)
      (pow_nonneg h1α_nonneg _)
  refine le_trans (Finset.sum_le_sum hterm) ?_
  rw [← Finset.sum_mul]
  have hgeom : ∑ j ∈ Finset.range m, (1 - α) ^ (N + 1 + j) ≤
      (1 - α) ^ (N + 1) / α := by
    refine le_trans (geom_range_tail_bound hα0 hα1 N m) ?_
    have hpow_nn : 0 ≤ (1 - α) ^ (N + 1 + m) := pow_nonneg h1α_nonneg _
    exact div_le_div_of_nonneg_right (by linarith) (le_of_lt hα0)
  exact mul_le_mul_of_nonneg_right hgeom hFmax

end UniquantProofs.Step152
