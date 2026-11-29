/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step201_StormSurgeWindSetupAndEstuarySetup
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step202

public theorem tide_funnel_amplitude_exact (a_mouth a_head k : Int)
    (hfunnel : a_head = k * a_mouth) :
    a_head - k * a_mouth = 0 := by
  rw [hfunnel]
  ring

public theorem surge_barrier_reflection_net_flux (q_inc q_ref : Int)
    (hrefl : q_ref = -q_inc) :
    q_inc + q_ref = 0 := by
  rw [hrefl]
  ring

end UniquantProofs.Step202
