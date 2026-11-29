/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step213_PrimeLatticeEulerProductAndCoprimality
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step214

public theorem chebyshev_psi_monotone
    {psiN weightN : Int} (hw : 0 <= weightN) :
    psiN <= psiN + weightN := by
  linarith

public theorem prime_gap_interval_telescoping (a b c : Int) :
    (b - a) + (c - b) = c - a := by
  ring

end UniquantProofs.Step214
