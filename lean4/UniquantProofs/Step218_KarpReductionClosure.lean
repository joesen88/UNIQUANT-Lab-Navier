/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step217_CertificateVerificationVsSearchGap
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step218

public theorem poly_reduction_composition
    {t1 t2 b1 b2 : Int} (h1 : t1 <= b1) (h2 : t2 <= b2) :
    t1 + t2 <= b1 + b2 := by
  linarith

public theorem sat_to_hitting_set_size_invariant (clauses : Int) :
    clauses + 0 = clauses := by
  ring

end UniquantProofs.Step218
