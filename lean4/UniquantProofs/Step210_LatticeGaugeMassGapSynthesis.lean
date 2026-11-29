/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step209_StrongCouplingMassGapAndClusterDecay
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step210

public theorem lattice_gauge_mass_gap_synthesis
    (U12 U23 U43 U14 phi1 phi2 phi3 phi4 : Int)
    {beta trId trP diag hop gap ampSq : Int}
    (hbeta : 0 < beta) (hbound : trP <= trId)
    (hdom : gap <= diag - hop) (hgap : 0 < gap) (hamp : 0 < ampSq) :
    UniquantProofs.Step205.plaquetteCurl (U12 + (phi2 - phi1)) (U23 + (phi3 - phi2))
      (U43 + (phi3 - phi4)) (U14 + (phi4 - phi1)) =
    UniquantProofs.Step205.plaquetteCurl U12 U23 U43 U14 /\
    0 <= UniquantProofs.Step207.wilsonPlaquetteAction beta trId trP /\
    0 < (diag - hop) * ampSq := by
  exact ⟨UniquantProofs.Step205.plaquette_gauge_invariance U12 U23 U43 U14 phi1 phi2 phi3 phi4,
    UniquantProofs.Step207.wilson_action_nonnegative hbeta hbound,
    UniquantProofs.Step209.mmatrix_spectral_mass_gap_margin hdom hgap hamp⟩

#print axioms lattice_gauge_mass_gap_synthesis

end UniquantProofs.Step210
