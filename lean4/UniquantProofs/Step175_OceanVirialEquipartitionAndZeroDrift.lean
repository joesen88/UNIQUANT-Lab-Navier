/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step174_TsunamiPowerLawAndWaveguideFocus
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step175

public theorem ocean_energy_equipartition_exact (E_pot E_kin E_tot : Int)
    (hsum : E_tot = E_pot + E_kin) (heq : E_pot = E_kin) :
    2 * E_pot = E_tot /\ 2 * E_kin = E_tot := by
  exact And.intro (by linarith) (by linarith)

public theorem integer_zero_volume_drift (dV eps : Int)
    (hzero : dV = 0) (hne : eps != 0) :
    dV ^ 2 = 0 /\ 0 < eps ^ 2 := by
  have hpos : 0 < eps ^ 2 := sq_pos_of_ne_zero (bne_iff_ne.mp hne)
  exact And.intro (by rw [hzero]; norm_num) hpos

end UniquantProofs.Step175
