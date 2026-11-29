/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step198_ArchimedesBuoyancyAndEulerHydrostatics
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step199

public theorem froude_quadruple_length_double_speed (vm vp g Lm Lp : Int)
    (hfr : (vm ^ 2) * (g * Lp) = (vp ^ 2) * (g * Lm))
    (hL : Lp = 4 * Lm)
    (hgL : g * Lm != 0) :
    vp ^ 2 = (2 * vm) ^ 2 := by
  rw [hL] at hfr
  have hmul : (g * Lm) * (vp ^ 2 - (2 * vm) ^ 2) = 0 := by
    calc (g * Lm) * (vp ^ 2 - (2 * vm) ^ 2)
        = (vp ^ 2) * (g * Lm) - 4 * ((vm ^ 2) * (g * Lm)) := by ring
      _ = (vm ^ 2) * (g * (4 * Lm)) - 4 * ((vm ^ 2) * (g * Lm)) := by rw [← hfr]
      _ = 0 := by ring
  have hsub := (mul_eq_zero.mp hmul).resolve_left (bne_iff_ne.mp hgL)
  linarith

public theorem reynolds_similarity_scale_exact (vm vp Lm Lp nu : Int)
    (hL : Lp = 4 * Lm)
    (hv : vm = 4 * vp) :
    vm * Lm * nu = vp * Lp * nu := by
  rw [hL, hv]
  ring

end UniquantProofs.Step199
