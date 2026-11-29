/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step184_LinearAcousticsAndSpeedOfSound1512
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step185

public theorem impedance_scattering_energy_exact (Z1 Z2 : Int) :
    let R_num := Z2 - Z1
    let T_num := 2 * Z2
    let Den := Z1 + Z2
    Z2 * (R_num ^ 2) + Z1 * (T_num ^ 2) = Z2 * (Den ^ 2) := by
  dsimp only
  ring

public theorem maxwell_riemann_energy_identity (E H : Int) :
    let F_plus := E + H
    let F_minus := E - H
    (F_plus ^ 2) + (F_minus ^ 2) = 2 * (E ^ 2 + H ^ 2) := by
  dsimp only
  ring

end UniquantProofs.Step185
