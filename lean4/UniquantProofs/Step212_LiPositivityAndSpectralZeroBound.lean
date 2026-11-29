/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step211_RiemannCriticalLineSymmetry
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step212

public theorem critical_line_modulus_symmetry {re im : Rat} (hre : re = 1 / 2) :
    re ^ 2 + im ^ 2 = (1 - re) ^ 2 + im ^ 2 := by
  rw [hre]; ring

public theorem li_spectral_weight_nonnegative (re im : Rat) :
    0 <= 2 * (re - 1 / 2) ^ 2 + 2 * im ^ 2 := by
  positivity

end UniquantProofs.Step212
