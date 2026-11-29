/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step183_ConvectiveHeatExchangerAndPecletBound
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step184

public theorem lattice_speed_of_sound_exact :
    let w_sum : Int := 64 + 2 * (3 * 16 + 6 * 4 + 4 * 1)
    let c2_moment : Int := 2 * (16 + 4 * 4 + 4 * 1)
    w_sum = 216 /\ c2_moment = 72 /\ 3 * c2_moment = w_sum := by
  decide

public theorem acoustic_wave_energy_exact (p_plus p_minus : Int) :
    let p_plus_next := p_minus
    let p_minus_next := p_plus
    p_plus_next ^ 2 + p_minus_next ^ 2 = p_plus ^ 2 + p_minus ^ 2 := by
  dsimp only
  ring

end UniquantProofs.Step184
