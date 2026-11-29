/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step202_TideFunnelingAndSurgeBarrierReflection
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step203

public theorem estuary_salt_wedge_stable_stratification
    {rho_top rho_bottom g h : Int}
    (hstrat : rho_top <= rho_bottom) (hg : 0 <= g) (hh : 0 <= h) :
    0 <= (rho_bottom - rho_top) * g * h := by
  have hdiff : 0 <= rho_bottom - rho_top := by linarith
  positivity

public theorem salt_wedge_mixing_potential_gain
    {rho_top rho_bottom rho_mix : Int}
    (hstrat : rho_top <= rho_bottom)
    (hmix : 2 * rho_mix = rho_top + rho_bottom) :
    0 <= 2 * (rho_mix - rho_top) := by
  linarith

end UniquantProofs.Step203
