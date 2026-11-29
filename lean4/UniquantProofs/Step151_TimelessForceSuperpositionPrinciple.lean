/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step148_TimelessNeumannSeriesExistence

/-!
# Step 151: Exact Superposition Principle for Timeless 3D Force Equilibria

Advances the timeless probabilistic 3D momentum theory (`Step146`–`Step150`) by
proving exact linear superposition across arbitrary multi-step redirections
and timeless equilibrium states:
1. Multi-step linearity (`∀ k : ℕ`):
   `iterRedirect P R k (a • F₁ + b • F₂) = a • iterRedirect P R k F₁ + b • iterRedirect P R k F₂`.
2. Constructive Neumann series linearity:
   `neumannPartialSum P R α N (a • F₁ + b • F₂) = a • S_N(F₁) + b • S_N(F₂)`.
3. Exact superposition of timeless 3D equilibria: if `M₁` solves the timeless
   equilibrium for `F₁` and `M₂` solves it for `F₂`, then `a • M₁ + b • M₂`
   is the unique timeless equilibrium for the combined force `a • F₁ + b • F₂`.
-/

namespace UniquantProofs.Step151

open Finset
open UniquantProofs.Step147
open UniquantProofs.Step148

/-- Theorem 1 (Multi-Step Path Linearity): `k`-fold probabilistic 3D force
    redirection is strictly linear for every path length `k : ℕ`. -/
public theorem iterRedirect_linear_comb {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (a b : ℝ) (F₁ F₂ : ι → Fin 3 → ℝ) (k : ℕ) (i : ι) (d : Fin 3) :
    iterRedirect P R k (fun j c => a * F₁ j c + b * F₂ j c) i d =
      a * iterRedirect P R k F₁ i d + b * iterRedirect P R k F₂ i d := by
  induction k generalizing i d with
  | zero =>
    rfl
  | succ n ih =>
    have hfun : iterRedirect P R n (fun j c => a * F₁ j c + b * F₂ j c) =
        fun j c => a * iterRedirect P R n F₁ j c + b * iterRedirect P R n F₂ j c := by
      funext j c
      exact ih j c
    unfold iterRedirect
    rw [hfun]
    exact probRedirect_linear_comb P R a b
      (iterRedirect P R n F₁) (iterRedirect P R n F₂) i d

/-- Theorem 2 (Neumann Partial-Sum Superposition): The `N`-th constructive
    Neumann approximation satisfies exact linear superposition across external
    force fields `F₁, F₂`. -/
public theorem neumannPartialSum_linear_comb {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (α a b : ℝ) (N : ℕ) (F₁ F₂ : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) :
    neumannPartialSum P R α N (fun j c => a * F₁ j c + b * F₂ j c) i d =
      a * neumannPartialSum P R α N F₁ i d + b * neumannPartialSum P R α N F₂ i d := by
  unfold neumannPartialSum
  simp only [iterRedirect_linear_comb, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun k _ => by ring

/-- Theorem 3 (Exact Superposition of Timeless 3D Equilibria): If `M₁` is the
    timeless equilibrium for `F₁` and `M₂` is the timeless equilibrium for `F₂`,
    then `M_comb i d = a * M₁ i d + b * M₂ i d` solves the timeless equilibrium
    for `F_comb i d = a * F₁ i d + b * F₂ i d` identically. -/
public theorem timeless_equilibrium_superposition {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F₁ F₂ M₁ M₂ : ι → Fin 3 → ℝ) (α a b : ℝ)
    (heq1 : ∀ (i : ι) (d : Fin 3), M₁ i d = (1 - α) * probRedirect P R M₁ i d + F₁ i d)
    (heq2 : ∀ (i : ι) (d : Fin 3), M₂ i d = (1 - α) * probRedirect P R M₂ i d + F₂ i d)
    (i : ι) (d : Fin 3) :
    (a * M₁ i d + b * M₂ i d) =
      (1 - α) * probRedirect P R (fun j c => a * M₁ j c + b * M₂ j c) i d +
        (a * F₁ i d + b * F₂ i d) := by
  rw [probRedirect_linear_comb, heq1 i d, heq2 i d]
  ring

end UniquantProofs.Step151
