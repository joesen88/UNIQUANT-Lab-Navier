/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step147_ProbabilisticTimelessForceKernel
public import Mathlib.Tactic.FieldSimp

/-!
# Step 148: Constructive Neumann-Series Identity and Global Equilibrium Ceiling

Completes the constructive foundation of the user's timeless probabilistic 3D
momentum system (`Step146`–`Step147`):
1. Iterated probabilistic force-redirection `iterRedirect P R k F` and
   truncated Neumann series `neumannPartialSum P R α N F_ext`.
2. Exact algebraic telescoping identity:
   `S_N - (1 - α) * probRedirect P R S_N = F_ext - (1 - α)^(N + 1) * K^(N + 1)(F_ext)`,
   showing that the residual decays geometrically as `(1 - α)^(N + 1)`.
3. Unconditional global equilibrium ceiling `|M i d| ≤ F_max / α` for any
   timeless equilibrium `M = (1 - α) * probRedirect P R M + F_ext` with
   `0 < α ≤ 1` and `|F_ext i d| ≤ F_max`.
-/

namespace UniquantProofs.Step148

open Finset
open UniquantProofs.Step147

/-- `k`-fold probabilistic 3D force redirection `K^k(F)`. -/
@[expose] public def iterRedirect {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ) :
    ℕ → (ι → Fin 3 → ℝ) → (ι → Fin 3 → ℝ)
  | 0, F => F
  | k + 1, F => probRedirect P R (iterRedirect P R k F)

/-- Linearity of single-step `probRedirect` under scalar multiplication and addition. -/
public theorem probRedirect_linear_comb {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (a b : ℝ) (F₁ F₂ : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) :
    probRedirect P R (fun j c => a * F₁ j c + b * F₂ j c) i d =
      a * probRedirect P R F₁ i d + b * probRedirect P R F₂ i d := by
  unfold probRedirect
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun j _ => ?_ <;>
    refine Finset.sum_congr rfl fun c _ => by ring

/-- Truncated Neumann series `S_N = ∑ k ∈ range (N + 1), (1 - α)^k * K^k(F_ext)`. -/
@[expose] public def neumannPartialSum {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (α : ℝ) (N : ℕ) (F_ext : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) : ℝ :=
  ∑ k ∈ Finset.range (N + 1), (1 - α) ^ k * iterRedirect P R k F_ext i d

/-- Theorem 1 (Telescoping Neumann Residual Identity):
    `S_N - (1 - α) * K(S_N) = F_ext - (1 - α)^(N + 1) * K^(N + 1)(F_ext)`. -/
public theorem neumann_partial_sum_telescoping {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (α : ℝ) (N : ℕ) (F_ext : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) :
    neumannPartialSum P R α N F_ext i d -
      (1 - α) * probRedirect P R (neumannPartialSum P R α N F_ext) i d =
    F_ext i d - (1 - α) ^ (N + 1) * iterRedirect P R (N + 1) F_ext i d := by
  induction N with
  | zero =>
    unfold neumannPartialSum
    simp only [Nat.zero_add, Finset.sum_range_one, pow_zero, one_mul, iterRedirect, pow_one]
  | succ n ih =>
    have hsplit : neumannPartialSum P R α (n + 1) F_ext =
        fun j c => neumannPartialSum P R α n F_ext j c +
          (1 - α) ^ (n + 1) * iterRedirect P R (n + 1) F_ext j c := by
      funext j c
      unfold neumannPartialSum
      rw [Finset.sum_range_succ]
    have hlin : probRedirect P R (neumannPartialSum P R α (n + 1) F_ext) i d =
        probRedirect P R (neumannPartialSum P R α n F_ext) i d +
          (1 - α) ^ (n + 1) * probRedirect P R (iterRedirect P R (n + 1) F_ext) i d := by
      rw [hsplit]
      have htmp := probRedirect_linear_comb P R 1 ((1 - α) ^ (n + 1))
        (neumannPartialSum P R α n F_ext) (iterRedirect P R (n + 1) F_ext) i d
      simpa only [one_mul] using htmp
    have hval : neumannPartialSum P R α (n + 1) F_ext i d =
        neumannPartialSum P R α n F_ext i d +
          (1 - α) ^ (n + 1) * iterRedirect P R (n + 1) F_ext i d := by
      rw [hsplit]
    rw [hval, hlin]
    have hnext : iterRedirect P R (n + 2) F_ext i d =
        probRedirect P R (iterRedirect P R (n + 1) F_ext) i d := rfl
    rw [hnext]
    have hpow : (1 - α) ^ (n + 2) = (1 - α) * (1 - α) ^ (n + 1) := by ring
    rw [hpow]
    linarith

/-- Theorem 2 (Global A-Priori Equilibrium Ceiling): Any timeless equilibrium `M`
    satisfying `M i d = (1 - α) * probRedirect P R M i d + F_ext i d` with `0 < α ≤ 1`
    and `|F_ext i d| ≤ F_max` obeys `|M i d| ≤ F_max / α` everywhere, ruling out
    singularities unconditionally. -/
public theorem timeless_equilibrium_global_ceiling {ι : Type*} [Fintype ι] [Nonempty ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F_ext M : ι → Fin 3 → ℝ) (α F_max : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j)
    (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (hF : ∀ (i : ι) (d : Fin 3), |F_ext i d| ≤ F_max)
    (heq : ∀ (i : ι) (d : Fin 3), M i d = (1 - α) * probRedirect P R M i d + F_ext i d)
    (i : ι) (d : Fin 3) :

    |M i d| ≤ F_max / α := by
  obtain ⟨pmax, _, hmax⟩ := Finset.exists_max_image univ (fun p : ι × Fin 3 => |M p.1 p.2|) univ_nonempty
  set M_peak := |M pmax.1 pmax.2|
  have hMnonneg : 0 ≤ M_peak := abs_nonneg _
  have hbound : |probRedirect P R M pmax.1 pmax.2| ≤ M_peak :=
    probabilistic_3d_laminar_bound P R M M_peak hMnonneg
      hPnonneg hProw hRnorm (fun j c => hmax (j, c) (mem_univ (j, c))) pmax.1 pmax.2
  have hstep : M_peak ≤ (1 - α) * M_peak + F_max := by
    calc
      M_peak = |(1 - α) * probRedirect P R M pmax.1 pmax.2 + F_ext pmax.1 pmax.2| := by
        dsimp [M_peak]
        rw [heq pmax.1 pmax.2]
      _ ≤ |(1 - α) * probRedirect P R M pmax.1 pmax.2| + |F_ext pmax.1 pmax.2| :=
        abs_add_le _ _
      _ = (1 - α) * |probRedirect P R M pmax.1 pmax.2| + |F_ext pmax.1 pmax.2| := by
        rw [abs_mul, abs_of_nonneg (by linarith)]
      _ ≤ (1 - α) * M_peak + F_max :=
        add_le_add (mul_le_mul_of_nonneg_left hbound (by linarith)) (hF pmax.1 pmax.2)
  have hpeak_le : M_peak ≤ F_max / α := by
    rw [le_div_iff₀ hα0]
    nlinarith
  exact le_trans (hmax (i, d) (mem_univ (i, d))) hpeak_le

end UniquantProofs.Step148
