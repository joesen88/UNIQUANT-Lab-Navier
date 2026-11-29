/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step199_ReynoldsFroudeSimilarityScaling

namespace UniquantProofs.Step200

open UniquantProofs.Step191 UniquantProofs.Step192 UniquantProofs.Step194
open UniquantProofs.Step195 UniquantProofs.Step196 UniquantProofs.Step197
open UniquantProofs.Step198 UniquantProofs.Step199

public theorem bicentennial_uniquant_grand_theorem
    (rho h1 h2 f ux uy Q_hot Q_cold W T_hot T_cold T1 T2 a1 a2 k
     p1 p2 v1 v2 vm vp Lm Lp nu : Int)
    (henergy : Q_hot = W + Q_cold)
    (hclausius : Q_hot * T_cold <= Q_cold * T_hot)
    (hkep1 : (T1 ^ 2) * k = a1 ^ 3) (hkep2 : (T2 ^ 2) * k = a2 ^ 3)
    (hbern : 2 * p1 + rho * (v1 ^ 2) = 2 * p2 + rho * (v2 ^ 2))
    (hL : Lp = 4 * Lm) (hv : vm = 4 * vp) :
    rho * (h1 - h2) = rho * h1 - rho * h2 /\
    ux * (f * uy) + uy * (-f * ux) = 0 /\
    W * T_hot <= Q_hot * (T_hot - T_cold) /\
    (T1 ^ 2) * (a2 ^ 3) = (T2 ^ 2) * (a1 ^ 3) /\
    2 * (p1 - p2) = rho * (v2 ^ 2 - v1 ^ 2) /\
    vm * Lm * nu = vp * Lp * nu := by
  refine And.intro (hydrostatic_head_difference_exact rho h1 h2) ?_
  refine And.intro (coriolis_2d_zero_work f ux uy) ?_
  refine And.intro (carnot_work_efficiency_bound henergy hclausius) ?_
  refine And.intro (kepler_third_law_exact T1 T2 a1 a2 k hkep1 hkep2) ?_
  exact And.intro (bernoulli_venturi_pressure_drop p1 p2 rho v1 v2 hbern)
    (reynolds_similarity_scale_exact vm vp Lm Lp nu hL hv)

#print axioms bicentennial_uniquant_grand_theorem

end UniquantProofs.Step200
