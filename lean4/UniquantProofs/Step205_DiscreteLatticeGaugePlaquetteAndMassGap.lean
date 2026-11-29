/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step204_ChezyManningSlopeAndBedShear
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step205

public def plaquetteCurl (U12 U23 U43 U14 : Int) : Int :=
  U12 + U23 - U43 - U14

public theorem plaquette_gauge_invariance
    (U12 U23 U43 U14 phi1 phi2 phi3 phi4 : Int) :
    plaquetteCurl (U12 + (phi2 - phi1)) (U23 + (phi3 - phi2))
      (U43 + (phi3 - phi4)) (U14 + (phi4 - phi1)) =
    plaquetteCurl U12 U23 U43 U14 := by
  unfold plaquetteCurl
  ring

public theorem discrete_gauge_mass_gap_positive
    {beta gradSq mSq ampSq : Int}
    (hbeta : 0 < beta) (hgrad : 0 <= gradSq)
    (hm : 0 < mSq) (hamp : 0 < ampSq) :
    0 < beta * gradSq + mSq * ampSq := by
  nlinarith

end UniquantProofs.Step205
