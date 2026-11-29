/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step188_TellegenNetworkPowerExact
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step189

public theorem mhd_elsasser_energy_exact (u b : Int) :
    let z_plus := u + b
    let z_minus := u - b
    (z_plus ^ 2) + (z_minus ^ 2) = 2 * (u ^ 2 + b ^ 2) := by
  dsimp only
  ring

public theorem alfven_wave_speed_positive {rho vA B0 : Int}
    (h_law : rho * (vA ^ 2) = B0 ^ 2) (hB : B0 != 0) :
    0 < rho * (vA ^ 2) := by
  rw [h_law]
  exact sq_pos_of_ne_zero (bne_iff_ne.mp hB)

end UniquantProofs.Step189
