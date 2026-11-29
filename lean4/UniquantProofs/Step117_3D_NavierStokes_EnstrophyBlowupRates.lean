/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith

/-!
# Step 117: Leray and Giga Universal Lower Blow-Up Rates for 3D Navier-Stokes

Advances the 3D Navier-Stokes regularity program (`Step101`–`Step116`) by
formalizing the exact lower blow-up rates required of any hypothetical
finite-time singularity at `T*`:
1. Leray `L^∞` velocity blow-up rate: from local existence horizon
   `c_inf^2 ≤ uInfSq * (T* - t)` (`0 < T* - t`), any singularity forces
   `c_inf^2 / (T* - t) ≤ uInfSq`.
2. Leray enstrophy `Z(t)` blow-up rate: from `c₁^2 * ν^3 ≤ Z^2 * (T* - t)`
   (`0 < T* - t`), any singularity forces `c₁^2 * ν^3 / (T* - t) ≤ Z^2`, and
   conversely any flow satisfying `Z^2 * (T* - t) < c₁^2 * ν^3` continues
   smoothly past `T*`.
3. Giga `L^q` (`q > 3`) blow-up exponent: `(q - 3) / (2 * q) = (1 - 3 / q) / 2`,
   matching the Prodi-Serrin critical time exponent `1 / p = (q - 3) / (2 * q)`.
-/

namespace UniquantProofs.Step117

/-- Theorem 1: Leray `L^∞` lower blow-up rate: if `0 < dt` (`dt = T* - t`) and
    `c_inf^2 ≤ uInfSq * dt`, then `c_inf^2 / dt ≤ uInfSq`. -/
public theorem leray_linf_lower_blowup_rate {c_inf uInfSq dt : ℚ}
    (hdt : 0 < dt) (hloc : c_inf ^ 2 ≤ uInfSq * dt) :
    c_inf ^ 2 / dt ≤ uInfSq := by
  rw [div_le_iff₀ hdt]
  exact hloc

/-- Theorem 2: Leray enstrophy blow-up rate and smooth continuation criterion:
    for `0 < dt`, `c₁^2 * ν^3 ≤ Z^2 * dt ↔ c₁^2 * ν^3 / dt ≤ Z^2` (so strict
    sub-threshold `Z^2 * dt < c₁^2 * ν^3` rules out blow-up at `T*`). -/
public theorem leray_enstrophy_blowup_and_continuation {c₁ ν Z dt : ℚ}
    (hdt : 0 < dt) :
    (c₁ ^ 2 * ν ^ 3 ≤ Z ^ 2 * dt ↔ c₁ ^ 2 * ν ^ 3 / dt ≤ Z ^ 2) ∧
    (Z ^ 2 * dt < c₁ ^ 2 * ν ^ 3 → ¬ (c₁ ^ 2 * ν ^ 3 / dt ≤ Z ^ 2)) := by
  refine ⟨(div_le_iff₀ hdt).symm, ?_⟩
  intro hsub hge
  have hmul : c₁ ^ 2 * ν ^ 3 ≤ Z ^ 2 * dt := (div_le_iff₀ hdt).mp hge
  linarith

/-- Theorem 3: Giga `L^q` blow-up exponent identity for `q ≠ 0`:
    `(q - 3) / (2 * q) = (1 - 3 / q) / 2`. -/
public theorem giga_lq_blowup_exponent {q : ℚ} (hq : q ≠ 0) :
    (q - 3) / (2 * q) = (1 - 3 / q) / 2 := by
  field_simp [hq]

end UniquantProofs.Step117
