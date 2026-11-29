/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step218_KarpReductionClosure
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step219

public theorem monotone_and_gate_preservation
    {a1 a2 b1 b2 : Int} (ha : a1 <= a2) (hb : b1 <= b2)
    (ha0 : 0 <= a1) (hb0 : 0 <= b1) :
    a1 * b1 <= a2 * b2 := by
  nlinarith

public theorem oracle_worst_case_query_bound (n : Nat) :
    2 ^ (n + 1) - 1 = 2 * 2 ^ n - 1 := by
  rw [pow_succ]; ring

end UniquantProofs.Step219
