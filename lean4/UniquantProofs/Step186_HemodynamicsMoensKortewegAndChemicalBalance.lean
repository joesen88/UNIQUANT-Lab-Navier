/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step185_WaveImpedanceScatteringAndMaxwellEnergy
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step186

public theorem moens_korteweg_pulse_positive
    {rho R c E h : Int}
    (h_law : 2 * rho * R * (c ^ 2) = E * h)
    (hE : 0 < E) (hh : 0 < h) :
    0 < 2 * rho * R * (c ^ 2) := by
  rw [h_law]
  positivity

public theorem stoichiometric_mass_conservation (A B C alpha beta r : Int) :
    (A - alpha * r) + (B - beta * r) + (C + (alpha + beta) * r) =
      A + B + C := by
  ring

end UniquantProofs.Step186
