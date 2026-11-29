/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Step 146: Timeless Linear Momentum & Laminar Force-Redirection Axiom System

Formalizes a strictly timeless, purely linear, laminar force-and-momentum
field theory over any finite spatial domain `ι` (`[Fintype ι]`) without any
time-evolution variable:
1. Pure linearity of force redirection: `redirect W (a • F₁ + b • F₂) i =
   a * redirect W F₁ i + b * redirect W F₂ i` for all scalars `a, b : ℝ` and
   force fields `F₁, F₂ : ι → ℝ`.
2. Laminar non-amplification ceiling: if every spatial node satisfies
   `∑ j, |W i j| ≤ 1` and `∀ j, |F j| ≤ F_max` (`0 ≤ F_max`), then the
   redirected momentum obeys `|redirect W F i| ≤ F_max` at every node `i`,
   ruling out turbulent amplification or blow-up.
3. Uniqueness of the timeless force balance `M = redirect W M + F_ext`:
   under strict laminar contraction `∑ j, |W i j| ≤ q < 1`, any two timeless
   equilibrium fields `M₁, M₂` satisfying the same external force balance are
   identical (`M₁ = M₂`).
-/

namespace UniquantProofs.Step146

open Finset

/-- Timeless linear momentum redirection operator `(redirect W F)(i) = ∑ j, W i j * F j`. -/
public def redirect {ι : Type*} [Fintype ι] (W : ι → ι → ℝ) (F : ι → ℝ) (i : ι) : ℝ :=
  ∑ j : ι, W i j * F j

/-- Axiom 1 (Linearity): Force redirection is strictly linear with respect to
    superposition and scalar scaling of force fields. -/
public theorem redirect_linear {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (a b : ℝ) (F₁ F₂ : ι → ℝ) (i : ι) :
    redirect W (fun j => a * F₁ j + b * F₂ j) i =
      a * redirect W F₁ i + b * redirect W F₂ i := by
  unfold redirect
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  refine congrArg₂ (· + ·) ?_ ?_ <;>
    refine Finset.sum_congr rfl fun j _ => by ring

/-- Axiom 2 (Laminar Non-Amplification): If the total redirection weight at
    node `i` obeys `∑ j, |W i j| ≤ 1` and every force satisfies `|F j| ≤ F_max`
    (`0 ≤ F_max`), then `|redirect W F i| ≤ F_max`. -/
public theorem laminar_redirect_bounded {ι : Type*} [Fintype ι]
    (W : ι → ι → ℝ) (F : ι → ℝ) (F_max : ℝ)
    (hFmax : 0 ≤ F_max)
    (hF : ∀ j : ι, |F j| ≤ F_max)
    (i : ι) (hW : ∑ j : ι, |W i j| ≤ 1) :

    |redirect W F i| ≤ F_max := by
  unfold redirect
  calc

    |∑ j : ι, W i j * F j| ≤ ∑ j : ι, |W i j * F j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : ι, |W i j| * |F j| := by
      refine Finset.sum_congr rfl fun j _ => abs_mul (W i j) (F j)
    _ ≤ ∑ j : ι, |W i j| * F_max :=
      Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (hF j) (abs_nonneg (W i j))
    _ = (∑ j : ι, |W i j|) * F_max := (Finset.sum_mul univ (fun j => |W i j|) F_max).symm
    _ ≤ 1 * F_max := mul_le_mul_of_nonneg_right hW hFmax
    _ = F_max := one_mul F_max

/-- Axiom 3 (Uniqueness of Timeless Force Balance): Under laminar contraction
    `∀ i, ∑ j, |W i j| ≤ q` with `q < 1`, any two timeless momentum fields
    `M₁, M₂` satisfying `M = redirect W M + F_ext` are identical (`M₁ = M₂`). -/
public theorem timeless_equilibrium_unique {ι : Type*} [Fintype ι] [Nonempty ι]
    (W : ι → ι → ℝ) (F_ext M₁ M₂ : ι → ℝ) (q : ℝ)
    (hq1 : q < 1)
    (hW : ∀ i : ι, ∑ j : ι, |W i j| ≤ q)
    (heq1 : ∀ i : ι, M₁ i = redirect W M₁ i + F_ext i)
    (heq2 : ∀ i : ι, M₂ i = redirect W M₂ i + F_ext i) :
    M₁ = M₂ := by
  funext i
  obtain ⟨imax, _, hmax⟩ := Finset.exists_max_image univ (fun k => |M₁ k - M₂ k|) univ_nonempty
  set D := |M₁ imax - M₂ imax|
  have hDnonneg : 0 ≤ D := abs_nonneg _
  have hstep : D ≤ q * D := by
    have hdiff : M₁ imax - M₂ imax = redirect W (fun j => M₁ j - M₂ j) imax := by
      rw [heq1 imax, heq2 imax]
      unfold redirect
      rw [add_sub_add_right_eq_sub, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => by ring
    calc
      D = |redirect W (fun j => M₁ j - M₂ j) imax| := by rw [← hdiff]
      _ ≤ ∑ j : ι, |W imax j * (M₁ j - M₂ j)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : ι, |W imax j| * |M₁ j - M₂ j| := by
        refine Finset.sum_congr rfl fun j _ => abs_mul (W imax j) (M₁ j - M₂ j)
      _ ≤ ∑ j : ι, |W imax j| * D :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (hmax j (mem_univ j)) (abs_nonneg _)
      _ = (∑ j : ι, |W imax j|) * D := (Finset.sum_mul univ (fun j => |W imax j|) D).symm
      _ ≤ q * D := mul_le_mul_of_nonneg_right (hW imax) hDnonneg
  have hDzero : D = 0 := by nlinarith
  have hi : |M₁ i - M₂ i| ≤ 0 := by
    have hle := hmax i (mem_univ i)
    linarith
  exact sub_eq_zero.mp (abs_nonpos_iff.mp hi)

end UniquantProofs.Step146
