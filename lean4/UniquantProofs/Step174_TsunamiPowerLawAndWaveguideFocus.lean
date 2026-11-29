/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step173_Berger19PointerRationalResonance
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

namespace UniquantProofs.Step174

public theorem power_law_three_quarter_scaling (A1 A2 : Int)
    (h : A1 = 8 * A2) :
    A1 ^ 4 = 4096 * (A2 ^ 4) := by
  rw [h]
  ring

public theorem waveguide_sector_dominance (E_sector E_total : Int)
    (hdom : E_total <= 2 * E_sector) :
    E_total - E_sector <= E_sector := by
  linarith

end UniquantProofs.Step174
