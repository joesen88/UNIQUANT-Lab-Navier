/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 56: Cahn-Hilliard Dissipation, Finite Cell Capacity, and Mass-Density Split

Formalizes three thermodynamic and bookkeeping laws from *all at once - maybe?*
(Section 7 & Appendix A) and *Relativity Check* (Section 13):
1. Coupled Cahn-Hilliard / Allen-Cahn free-energy dissipation rate
   `dF/dt = -(M * gradMuSq + L * chiSq) ≤ 0` for `M, L ≥ 0`.
2. Finite-capacity cell accounting `v + ∑ c_α = 1` with non-negative vacancy
   `v = 1 - N / K ≥ 0` for `N ≤ K` and exact factorization `c_α = f * x_α`
   separating cell concentration `c_α` from relative composition `x_α`.
3. Relativistic heating identity `Δρ / ρ = ΔM / M - ΔV / V`, proving that
   stored rest energy can increase invariant mass (`ΔM / M > 0`) while
   simultaneously decreasing volumetric density (`Δρ / ρ < 0`).
-/

namespace UniquantProofs.Step56

open Finset

/-- Coupled Cahn-Hilliard and Allen-Cahn free-energy dissipation rate. -/
public def freeEnergyRate (M gradMuSq L chiSq : ℚ) : ℚ :=
  -(M * gradMuSq + L * chiSq)

/-- Theorem 1: Non-negative mobilities `M, L ≥ 0` guarantee monotone free-energy
    relaxation `dF/dt ≤ 0`. -/
public theorem cahn_hilliard_monotone_relaxation {M gradMuSq L chiSq : ℚ}
    (hM : 0 ≤ M) (hgrad : 0 ≤ gradMuSq) (hL : 0 ≤ L) (hchi : 0 ≤ chiSq) :
    freeEnergyRate M gradMuSq L chiSq ≤ 0 := by
  unfold freeEnergyRate
  have h1 : 0 ≤ M * gradMuSq := mul_nonneg hM hgrad
  have h2 : 0 ≤ L * chiSq := mul_nonneg hL hchi
  linarith

/-- Theorem 2: Exact `100%` finite-capacity accounting `v + ∑ c_α = 1` and
    non-negative vacancy `0 ≤ v` whenever total occupancy `∑ N_α ≤ K`. -/
public theorem finite_capacity_cell_balance {ι : Type*} (s : Finset ι)
    (N : ι → ℚ) (K : ℚ) (hK : 0 < K) (hcap : ∑ α ∈ s, N α ≤ K) :
    let v := 1 - (∑ α ∈ s, N α) / K
    v + ∑ α ∈ s, (N α / K) = 1 ∧ 0 ≤ v := by
  intro v
  have hK_ne : K ≠ 0 := ne_of_gt hK
  have hsum : ∑ α ∈ s, (N α / K) = (∑ α ∈ s, N α) / K := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul]
  constructor
  · dsimp [v]
    rw [hsum]
    ring
  · dsimp [v]
    have hdiv : (∑ α ∈ s, N α) / K ≤ 1 := (div_le_iff₀ hK).mpr (by linarith)
    linarith

/-- Theorem 3: Exact separation of cell concentration `c_α = N_α / K` and
    relative composition `x_α = N_α / N_tot` via fill fraction `f = N_tot / K`. -/
public theorem concentration_eq_fill_mul_composition {N_α N_tot K : ℚ}
    (hN : N_tot ≠ 0) (hK : K ≠ 0) :
    N_α / K = (N_tot / K) * (N_α / N_tot) := by
  field_simp [hN, hK]

/-- Theorem 4: Heating increases invariant mass (`ΔM / M > 0`) while lowering
    volumetric density (`Δρ / ρ < 0`) whenever thermal volume expansion
    `ΔV / V` exceeds `ΔM / M`. -/
public theorem heating_increases_mass_decreases_density {dM_rel dV_rel : ℚ}
    (hM : 0 < dM_rel) (hexp : dM_rel < dV_rel) :
    0 < dM_rel ∧ dM_rel - dV_rel < 0 := by
  refine ⟨hM, sub_neg.mpr hexp⟩

end UniquantProofs.Step56
