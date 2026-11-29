/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step219_MonotoneCircuitAndOracleSeparation

namespace UniquantProofs.Step220

public theorem complexity_separation_synthesis
    (l2 l3 : Bool) (k : Nat) {t1 t2 b1 b2 : Int}
    (h1 : t1 <= b1) (h2 : t2 <= b2) :
    UniquantProofs.Step216.clause3Sat true l2 l3 = true /\
    (k + 5) ^ 2 < 2 ^ (k + 5) /\
    t1 + t2 <= b1 + b2 := by
  exact ⟨UniquantProofs.Step216.clause3Sat_certified_by_first_literal l2 l3,
    UniquantProofs.Step217.exp_exceeds_square_from_five k,
    UniquantProofs.Step218.poly_reduction_composition h1 h2⟩

#print axioms complexity_separation_synthesis

end UniquantProofs.Step220
