/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step171_LaminarEnergyDissipationAndStability
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step172

open Finset

public theorem wave_path_reciprocity_exact {n : ℕ} (dt : Fin n → ℝ) :
    (∑ i : Fin n, dt i) - (∑ i : Fin n, dt (Fin.rev i)) = 0 := by
  have hrev : ∑ i : Fin n, dt (Fin.rev i) = ∑ i : Fin n, dt i :=
    Equiv.sum_comp (Equiv.ofBijective Fin.rev Fin.rev_involutive.bijective) dt
  rw [hrev, sub_self]

public theorem dart_travel_time_ratio_invariant (c T1 T2 : ℝ) :
    (c * T1) * T2 = (c * T2) * T1 := by
  ring

end UniquantProofs.Step172
