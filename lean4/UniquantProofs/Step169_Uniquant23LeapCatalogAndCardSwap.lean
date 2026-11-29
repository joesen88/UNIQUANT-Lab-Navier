/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step168_PipeNetworkKirchhoffAndSurge1512
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step169

@[expose] public def fourNumberPos (sigma0 v a t : ℤ) : ℤ :=
  2 * sigma0 + 2 * v * t + a * t * (t - 1)

public theorem four_number_law_exact_accel (sigma0 v a t : ℤ) :
    fourNumberPos sigma0 v a (t + 2) - 2 * fourNumberPos sigma0 v a (t + 1) +
      fourNumberPos sigma0 v a t = 2 * a := by
  unfold fourNumberPos
  ring

@[expose] public def cardSwapReset (total P : ℤ) : ℤ × ℤ :=
  let half := P / 2
  let cycles := (total + half) / P
  (cycles, total - cycles * P)

public theorem card_swap_23yr_bounded (total P : ℤ) (hP : 0 < P) :
    let res := cardSwapReset total P
    res.1 * P + res.2 = total ∧ -(P / 2) ≤ res.2 ∧ res.2 < P - P / 2 := by
  unfold cardSwapReset
  dsimp only
  have hdiv := Int.mul_ediv_add_emod (total + P / 2) P
  have hge := Int.emod_nonneg (total + P / 2) (ne_of_gt hP)
  have hlt := Int.emod_lt_of_pos (total + P / 2) hP
  have hcomm : P * ((total + P / 2) / P) = ((total + P / 2) / P) * P := Int.mul_comm _ _
  omega

end UniquantProofs.Step169
