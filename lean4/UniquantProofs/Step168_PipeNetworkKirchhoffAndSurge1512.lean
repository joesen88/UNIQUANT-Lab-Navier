/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step167_Damped1512PositivityAndNoBlowup
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step168

open Finset

@[expose] public def netNodeFlux {n m : ℕ} (src dst : Fin m → Fin n)
    (Q : Fin m → ℤ) (v : Fin n) : ℤ :=
  ∑ e : Fin m, ((if dst e = v then Q e else 0) - (if src e = v then Q e else 0))

public theorem pipe_network_exact_conservation {n m : ℕ}
    (src dst : Fin m → Fin n) (Q : Fin m → ℤ) :
    ∑ v : Fin n, netNodeFlux src dst Q v = 0 := by
  unfold netNodeFlux
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun e _ => ?_
  simp [Finset.sum_sub_distrib]

public theorem linear_joukowsky_surge_symmetry (a g du : ℤ) :
    let g_dH := a * du
    let g_dH_refl := a * (-du)
    g_dH + g_dH_refl = 0 ∧ (g ≠ 0 → g * (g_dH + g_dH_refl) = 0) := by
  dsimp only
  refine ⟨by ring, fun _ => by ring⟩

end UniquantProofs.Step168
