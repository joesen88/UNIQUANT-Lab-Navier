/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step176_LorentzHarmonicFrictionAndScaleLadder
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step177

public theorem wave_cfl_quant_bound {a dt q dx : Int}
    (ha : 0 <= a) (hdt : dt <= q) (hgrid : a * q <= dx) :
    a * dt <= dx := by
  nlinarith

public theorem viscosity_quant_bound {nu dt q dx : Int}
    (hnu : 0 <= nu) (hdt : dt <= q) (hvisc : 6 * nu * q <= dx ^ 2) :
    6 * nu * dt <= dx ^ 2 := by
  nlinarith

end UniquantProofs.Step177
