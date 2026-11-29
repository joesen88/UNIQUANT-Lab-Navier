/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step216_PolyTimeSatAndHittingSetVerifier
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step217

public theorem exp_exceeds_square_from_five (k : Nat) :
    (k + 5) ^ 2 < 2 ^ (k + 5) := by
  induction k with
  | zero => decide
  | succ m ih =>
    have hpos : 0 < m ^ 2 + 8 * m + 14 := by positivity
    have hstep : (m + 6) ^ 2 < 2 * (m + 5) ^ 2 := by nlinarith
    have hpow : 2 ^ (m + 6) = 2 * 2 ^ (m + 5) := by rw [pow_succ]; ring
    linarith

end UniquantProofs.Step217
