/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step186_HemodynamicsMoensKortewegAndChemicalBalance
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step187

@[expose] public def hadamardCoin (psiL psiR : Int) : Int × Int :=
  (psiL + psiR, psiL - psiR)

public theorem hadamard_coin_exact_unitarity (psiL psiR : Int) :
    let c := hadamardCoin psiL psiR
    c.1 ^ 2 + c.2 ^ 2 = 2 * (psiL ^ 2 + psiR ^ 2) := by
  unfold hadamardCoin
  dsimp only
  ring

public theorem quantum_walk_two_step_exact_norm (psiL psiR : Int) :
    let c1 := hadamardCoin psiL psiR
    let c2 := hadamardCoin c1.2 c1.1
    c2.1 ^ 2 + c2.2 ^ 2 = 4 * (psiL ^ 2 + psiR ^ 2) := by
  unfold hadamardCoin
  dsimp only
  ring

end UniquantProofs.Step187
