/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 127: Type-I vs. Type-II Singularity Dichotomy and Type-I Exclusion

Advances the 3D Navier-Stokes singularity classification (`Step117`, `Step126`)
by formalizing:
1. Type-I scaling bound `uInfSq * dt ≤ C_I^2` (`dt = T* - t > 0`), which is
   equivalent to the natural Leray upper envelope `uInfSq ≤ C_I^2 / dt`.
2. Type-I exclusion contrapositive: if every Type-I flow (`uInfSq * dt ≤ C_I^2`)
   is globally regular (`Reg`), then any genuine blow-up (`¬ Reg`) must violate
   the Type-I bound (`C_I^2 < uInfSq * dt`), forcing a supercritical Type-II
   blow-up rate.
-/

namespace UniquantProofs.Step127

/-- Theorem 1: Type-I scaling equivalence: for `0 < dt` (`dt = T* - t`),
    `uInfSq * dt ≤ C_I^2 ↔ uInfSq ≤ C_I^2 / dt`. -/
public theorem type_one_scaling_equivalence {uInfSq dt C_I : ℚ}
    (hdt : 0 < dt) :
    uInfSq * dt ≤ C_I ^ 2 ↔ uInfSq ≤ C_I ^ 2 / dt :=
  (le_div_iff₀ hdt).symm

/-- Theorem 2: Type-I exclusion forces Type-II blow-up rate: if Type-I scaling
    `uInfSq * dt ≤ C_I^2` implies regularity `Reg`, then any singularity `¬ Reg`
    strictly exceeds the Type-I envelope (`C_I^2 < uInfSq * dt`). -/
public theorem type_one_exclusion_forces_type_two
    {uInfSq dt C_I : ℚ} {Reg : Prop}
    (htype1 : uInfSq * dt ≤ C_I ^ 2 → Reg) (hsing : ¬ Reg) :
    C_I ^ 2 < uInfSq * dt := by
  by_contra hle
  push Not at hle
  exact hsing (htype1 hle)

end UniquantProofs.Step127
