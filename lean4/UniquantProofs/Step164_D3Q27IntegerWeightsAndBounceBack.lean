/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step163_Lattice1512ConservationAndPassiveSpecies

namespace UniquantProofs.Step164

open Finset

@[expose] public def d3q27AxisWeight (a : Fin 13) : ℤ :=
  if a.val < 3 then 16 else if a.val < 9 then 4 else 1

public theorem d3q27_weights_sum_1512 :
    7 * (64 : ℤ) + ∑ a : Fin 13, 14 * d3q27AxisWeight a = 1512 := by
  decide

@[expose] public def bounceBackPair (f_pos f_neg : ℤ) : ℤ × ℤ :=
  (f_neg, f_pos)

public theorem bounceBack_mass_and_momentum (f_pos f_neg : ℤ) :
    let bb := bounceBackPair f_pos f_neg
    bb.1 + bb.2 = f_pos + f_neg ∧ bb.1 - bb.2 = -(f_pos - f_neg) := by
  unfold bounceBackPair
  dsimp only
  refine ⟨by ring, by ring⟩

end UniquantProofs.Step164
