/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step180_CompleteUniquantCapstone
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step181

@[expose] public def aeroOpposite1512 (W N cm : Int) : Int :=
  7 * W * N - 24 * W * cm

public theorem subsonic_mach_positivity_bound {W N cm : Int}
    (hW : 0 < W) (hsub : 24 * cm <= 7 * N) :
    0 <= aeroOpposite1512 W N cm := by
  unfold aeroOpposite1512
  nlinarith

public theorem supersonic_mach_breakdown {W N cm : Int}
    (hW : 0 < W) (hsup : 7 * N < 24 * cm) :
    aeroOpposite1512 W N cm < 0 := by
  unfold aeroOpposite1512
  nlinarith

public theorem unbounded_integer_conservation_all_magnitudes (W c N m : Int) :
    W * (7 * N + 24 * (c * m)) + W * (7 * N - 24 * (c * m)) = 14 * (W * N) /\
    W * (7 * N + 24 * (c * m)) - W * (7 * N - 24 * (c * m)) = 48 * W * (c * m) := by
  constructor <;> ring

end UniquantProofs.Step181
