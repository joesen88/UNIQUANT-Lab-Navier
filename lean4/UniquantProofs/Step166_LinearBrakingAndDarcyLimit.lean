/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step165_Global3DStreamingAndRemainderConservation
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step166

open Finset

@[expose] public def dampedFlip1512 (b_num b_den f_self f_opp W N cm cF R : ℤ) : ℤ :=
  b_den * (108 * (f_opp - f_self) + 7 * W * N + R) + b_num * (24 * W * cm + 21 * W * cF)

public theorem damped_axis_pair_conserves_mass
    (b_num b_den f_pos f_neg W N cm cF R_pos R_neg : ℤ) :
    dampedFlip1512 b_num b_den f_pos f_neg W N cm cF R_pos +
      dampedFlip1512 b_num b_den f_neg f_pos W N (-cm) (-cF) R_neg =
    b_den * (14 * W * N + R_pos + R_neg) := by
  unfold dampedFlip1512
  ring

public theorem darcy_seepage_limit (b_den f_self f_opp W N cm cF R : ℤ) :
    dampedFlip1512 0 b_den f_self f_opp W N cm cF R =
      b_den * (108 * (f_opp - f_self) + 7 * W * N + R) := by
  unfold dampedFlip1512
  ring

end UniquantProofs.Step166
