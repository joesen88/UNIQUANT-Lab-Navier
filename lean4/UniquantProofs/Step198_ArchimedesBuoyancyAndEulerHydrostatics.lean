/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step197_BernoulliVenturiAndTorricelliExact
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step198

public theorem archimedes_buoyancy_net_force (rho_fluid rho_body g V : Int) :
    rho_fluid * g * V - rho_body * g * V =
      (rho_fluid - rho_body) * g * V := by
  ring

public theorem pascal_hydraulic_work_exact (F1 F2 A1 A2 d1 d2 : Int)
    (hpress : F1 * A2 = F2 * A1)
    (hvol : A1 * d1 = A2 * d2) :
    A2 * (F1 * d1) = A2 * (F2 * d2) := by
  calc A2 * (F1 * d1)
      = (F1 * A2) * d1 := by ring
    _ = (F2 * A1) * d1 := by rw [hpress]
    _ = F2 * (A1 * d1) := by ring
    _ = F2 * (A2 * d2) := by rw [hvol]
    _ = A2 * (F2 * d2) := by ring

end UniquantProofs.Step198
