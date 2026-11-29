/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step172_TsunamiReciprocityAndWaveSpeedFactor

namespace UniquantProofs.Step173

@[expose] public def bergerPointerPos (t null_q N Z : ℤ) : ℤ × ℤ :=
  (((t - null_q) * N) / Z, ((t - null_q) * N) % Z)

public theorem berger_pointer_position_exact (t null_q N Z : ℤ) (hZ : 0 < Z) :
    let pos := bergerPointerPos t null_q N Z
    pos.1 * Z + pos.2 = (t - null_q) * N ∧ 0 ≤ pos.2 ∧ pos.2 < Z := by
  unfold bergerPointerPos; dsimp only
  have hdiv := Int.mul_ediv_add_emod ((t - null_q) * N) Z
  have hcomm := Int.mul_comm Z (((t - null_q) * N) / Z)
  have hge := Int.emod_nonneg ((t - null_q) * N) (ne_of_gt hZ)
  have hlt := Int.emod_lt_of_pos ((t - null_q) * N) hZ
  omega

@[expose] public def bergerZeroCrossing (null_q n Z N : ℤ) : ℤ :=
  null_q + (2 * n * Z + N) / (2 * N)

public theorem berger_zero_crossing_half_q_exact (null_q n Z N : ℤ) (hN : 0 < N) :
    let t0 := bergerZeroCrossing null_q n Z N
    let err := 2 * N * (t0 - null_q) - 2 * n * Z;
    -N < err ∧ err ≤ N := by
  unfold bergerZeroCrossing; dsimp only; rw [add_sub_cancel_left]
  have h2N : 0 < 2 * N := by omega
  have hdiv := Int.mul_ediv_add_emod (2 * n * Z + N) (2 * N)
  have hge := Int.emod_nonneg (2 * n * Z + N) (ne_of_gt h2N)
  have hlt := Int.emod_lt_of_pos (2 * n * Z + N) h2N
  omega

end UniquantProofs.Step173
