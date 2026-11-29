/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step160

open Finset

private theorem fin_telescope : ∀ (m : ℕ) (f : Fin (m + 1) → ℤ),
    ∑ i : Fin m, (f i.castSucc - f i.succ) = f 0 - f (Fin.last m)
  | 0, _ => by simp
  | k + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hsub := fin_telescope k (fun j => f j.castSucc)
    simp only [Fin.succ_castSucc, Fin.succ_last] at hsub ⊢
    have h0 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := rfl
    rw [h0] at hsub
    linarith

@[expose] public def ledgerNextVolume {n : ℕ} (V_old : Fin n → ℤ)
    (accepted : Fin (n + 1) → ℤ) (i : Fin n) : ℤ :=
  V_old i + accepted i.castSucc - accepted i.succ

public theorem elbe_ledger_exact_conservation {n : ℕ}
    (V_old : Fin n → ℤ) (accepted : Fin (n + 1) → ℤ) :
    (∑ i : Fin n, ledgerNextVolume V_old accepted i) - (∑ i : Fin n, V_old i) =
      accepted 0 - accepted (Fin.last n) := by
  unfold ledgerNextVolume
  have hsplit : ∑ i : Fin n, (V_old i + accepted i.castSucc - accepted i.succ) =
      (∑ i : Fin n, V_old i) + ∑ i : Fin n, (accepted i.castSucc - accepted i.succ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsplit, fin_telescope]
  ring

public theorem elbe_storage_m_matrix_dominance
    {C w_left w_right : ℝ} (hC : 0 < C) (hwl : 0 ≤ w_left) (hwr : 0 ≤ w_right) :
    0 < C + w_left + w_right ∧ -w_left ≤ 0 ∧ -w_right ≤ 0 ∧
    (C + w_left + w_right) + (-w_left) + (-w_right) = C := by
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

public theorem elbe_storage_neumann_equivalence
    {C w_left w_right η_left η_self η_right b : ℝ}
    (_hC : 0 < C) (hw_pos : 0 < w_left + w_right)
    (heq : (C + w_left + w_right) * η_self - w_left * η_left - w_right * η_right = b) :
    let α := C / (C + w_left + w_right)
    let p_left := w_left / (w_left + w_right)
    let p_right := w_right / (w_left + w_right)
    let F_ext := b / (C + w_left + w_right)
    η_self = (1 - α) * (p_left * η_left + p_right * η_right) + F_ext := by
  dsimp only
  have hD : C + w_left + w_right ≠ 0 := by linarith
  have hW : w_left + w_right ≠ 0 := ne_of_gt hw_pos
  field_simp [hD, hW]
  nlinarith

end UniquantProofs.Step160
