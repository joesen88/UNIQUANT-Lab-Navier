/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step191_BoussinesqGravityAndHydrostaticHead
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step192

public theorem coriolis_2d_zero_work (f ux uy : Int) :
    ux * (f * uy) + uy * (-f * ux) = 0 := by
  ring

public theorem coriolis_3d_zero_work (wx wy wz ux uy uz : Int) :
    ux * (wy * uz - wz * uy) +
    uy * (wz * ux - wx * uz) +
    uz * (wx * uy - wy * ux) = 0 := by
  ring

end UniquantProofs.Step192
