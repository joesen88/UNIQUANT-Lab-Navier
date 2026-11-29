/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step190_UniversalMultiPhysicsSynthesis
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step191

public theorem hydrostatic_head_difference_exact (rho h1 h2 : Int) :
    rho * (h1 - h2) = rho * h1 - rho * h2 := by
  ring

public theorem boussinesq_buoyancy_linearity (W d1 d2 : Int) :
    W * (d1 + d2) = W * d1 + W * d2 := by
  ring

end UniquantProofs.Step191
