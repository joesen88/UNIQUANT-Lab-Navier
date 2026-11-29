/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step152_NeumannCauchyConvergenceAndErrorBound
public import Mathlib.Analysis.SpecificLimits.Basic

namespace UniquantProofs.Step156
open Filter Topology Finset
open UniquantProofs.Step147 UniquantProofs.Step148 UniquantProofs.Step152

public theorem neumannPartialSum_cauchySeq {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F_ext : ι → Fin 3 → ℝ) (α F_max : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hFmax : 0 ≤ F_max)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j) (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (hF : ∀ (i : ι) (d : Fin 3), |F_ext i d| ≤ F_max) (i : ι) (d : Fin 3) :
    CauchySeq (fun N => neumannPartialSum P R α N F_ext i d) := by
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α < 1 := by linarith
  have htend0 : Tendsto (fun N : ℕ => ((1 - α) ^ (N + 1) / α) * F_max) atTop (nhds 0) := by
    have hpow : Tendsto (fun N : ℕ => (1 - α) ^ (N + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1).comp (tendsto_add_atTop_nat 1)
    simpa using (hpow.div_const α).mul_const F_max
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp htend0 ε hε
  refine ⟨N₀, fun m hm n hn => ?_⟩
  wlog hmn : n ≤ m
  · rw [dist_comm]; exact this P R F_ext α F_max hα0 hα1 hFmax hPnonneg hProw hRnorm hF i d h1α0 h1α1 htend0 ε hε N₀ hN₀ n hn m hm (le_of_not_ge hmn)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn; rw [Real.dist_eq]
  have htail := neumann_tail_geometric_bound P R F_ext α F_max n k hα0 hα1 hFmax hPnonneg hProw hRnorm hF i d
  have hbound_eps : ((1 - α) ^ (n + 1) / α) * F_max < ε := by
    have hdist := hN₀ n hn; rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hdist; exact hdist
  exact lt_of_le_of_lt htail hbound_eps

@[expose] public noncomputable def neumannEquilibriumLimit {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (α : ℝ) (F_ext : ι → Fin 3 → ℝ) (i : ι) (d : Fin 3) : ℝ :=
  limUnder atTop (fun N => neumannPartialSum P R α N F_ext i d)

public theorem tendsto_neumannEquilibriumLimit {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F_ext : ι → Fin 3 → ℝ) (α F_max : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hFmax : 0 ≤ F_max)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j) (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (hF : ∀ (i : ι) (d : Fin 3), |F_ext i d| ≤ F_max) (i : ι) (d : Fin 3) :
    Tendsto (fun N => neumannPartialSum P R α N F_ext i d) atTop
      (nhds (neumannEquilibriumLimit P R α F_ext i d)) :=
  (neumannPartialSum_cauchySeq P R F_ext α F_max hα0 hα1 hFmax hPnonneg hProw hRnorm hF i d).tendsto_limUnder
private theorem sum_tendsto {κ : Type*} (s : Finset κ) (f : ℕ → κ → ℝ) (g : κ → ℝ)
    (hfg : ∀ x ∈ s, Tendsto (fun N => f N x) atTop (nhds (g x))) :
    Tendsto (fun N => ∑ x ∈ s, f N x) atTop (nhds (∑ x ∈ s, g x)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hfg a (Finset.mem_insert_self a s)).add (ih fun x hx => hfg x (Finset.mem_insert_of_mem hx))

public theorem neumannEquilibriumLimit_solves_balance {ι : Type*} [Fintype ι]
    (P : ι → ι → ℝ) (R : ι → ι → Fin 3 → Fin 3 → ℝ)
    (F_ext : ι → Fin 3 → ℝ) (α F_max : ℝ)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hFmax : 0 ≤ F_max)
    (hPnonneg : ∀ i j : ι, 0 ≤ P i j) (hProw : ∀ i : ι, ∑ j : ι, P i j = 1)
    (hRnorm : ∀ (i j : ι) (d : Fin 3), ∑ c : Fin 3, |R i j d c| ≤ 1)
    (hF : ∀ (i : ι) (d : Fin 3), |F_ext i d| ≤ F_max) (i : ι) (d : Fin 3) :
    let M_star := neumannEquilibriumLimit P R α F_ext
    M_star i d = (1 - α) * probRedirect P R M_star i d + F_ext i d := by
  have h1α0 : 0 ≤ 1 - α := by linarith
  have h1α1 : 1 - α < 1 := by linarith
  have hconv : ∀ (j : ι) (c : Fin 3),
      Tendsto (fun N => neumannPartialSum P R α N F_ext j c) atTop (nhds (neumannEquilibriumLimit P R α F_ext j c)) :=
    fun j c => tendsto_neumannEquilibriumLimit P R F_ext α F_max hα0 hα1 hFmax hPnonneg hProw hRnorm hF j c
  have hKconv : Tendsto (fun N => probRedirect P R (neumannPartialSum P R α N F_ext) i d) atTop
      (nhds (probRedirect P R (neumannEquilibriumLimit P R α F_ext) i d)) := by
    unfold probRedirect
    refine sum_tendsto univ (fun N j => P i j * ∑ c : Fin 3, R i j d c * neumannPartialSum P R α N F_ext j c)
      (fun j => P i j * ∑ c : Fin 3, R i j d c * neumannEquilibriumLimit P R α F_ext j c) fun j _ => ?_
    refine Tendsto.const_mul (P i j) ?_
    refine sum_tendsto univ (fun N c => R i j d c * neumannPartialSum P R α N F_ext j c)
      (fun c => R i j d c * neumannEquilibriumLimit P R α F_ext j c) fun c _ => ?_
    exact Tendsto.const_mul (R i j d c) (hconv j c)
  have hlhs := (hconv i d).sub (hKconv.const_mul (1 - α))
  have hpow : Tendsto (fun N : ℕ => (1 - α) ^ (N + 1) * F_max) atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one h1α0 h1α1).comp (tendsto_add_atTop_nat 1)).mul_const F_max
  have habs : ∀ N : ℕ, |(1 - α) ^ (N + 1) * iterRedirect P R (N + 1) F_ext i d| ≤ (1 - α) ^ (N + 1) * F_max := by
    intro N; rw [abs_mul, abs_of_nonneg (pow_nonneg h1α0 _)]
    exact mul_le_mul_of_nonneg_left (iterRedirect_laminar_bound P R F_ext F_max hFmax hPnonneg hProw hRnorm hF (N + 1) i d) (pow_nonneg h1α0 _)
  have hres0 : Tendsto (fun N : ℕ => (1 - α) ^ (N + 1) * iterRedirect P R (N + 1) F_ext i d) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le (by simpa using hpow.neg) hpow (fun N => (abs_le.mp (habs N)).1) (fun N => (abs_le.mp (habs N)).2)
  have hrhs := (tendsto_const_nhds (x := F_ext i d)).sub hres0
  have heq_seq : (fun N => neumannPartialSum P R α N F_ext i d - (1 - α) * probRedirect P R (neumannPartialSum P R α N F_ext) i d) =
      (fun N => F_ext i d - (1 - α) ^ (N + 1) * iterRedirect P R (N + 1) F_ext i d) := funext fun N => neumann_partial_sum_telescoping P R α N F_ext i d
  rw [heq_seq] at hlhs; have hlim_eq := tendsto_nhds_unique hlhs hrhs; dsimp only; linarith
end UniquantProofs.Step156
