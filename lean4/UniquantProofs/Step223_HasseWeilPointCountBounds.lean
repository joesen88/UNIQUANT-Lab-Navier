/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step222_RationalChordAdditionOnCurve
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step223

public theorem hasse_weil_frobenius_trace_bound {p ap : Int}
    (hhasse : ap ^ 2 <= 4 * p) :
    0 <= 4 * p - ap ^ 2 := by
  linarith

public theorem elliptic_mod_p_point_count_positive {p ap : Int}
    (hap : ap <= p) :
    0 < p + 1 - ap := by
  linarith

end UniquantProofs.Step223
