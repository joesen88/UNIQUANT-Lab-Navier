/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step214_ChebyshevPrimeCountingBounds

namespace UniquantProofs.Step215

public theorem riemann_spectral_lattice_synthesis
    (s re im : Rat) {p1 p2 psiN weightN : Int}
    (hp1 : 1 < p1) (hp2 : 1 < p2) (hw : 0 <= weightN) :
    UniquantProofs.Step211.riemannReflect (UniquantProofs.Step211.riemannReflect s) = s /\
    0 <= 2 * (re - 1 / 2) ^ 2 + 2 * im ^ 2 /\
    0 < (p1 - 1) * (p2 - 1) /\
    psiN <= psiN + weightN := by
  exact ⟨UniquantProofs.Step211.riemann_reflection_involution s,
    UniquantProofs.Step212.li_spectral_weight_nonnegative re im,
    UniquantProofs.Step213.euler_totient_two_prime_positivity hp1 hp2,
    UniquantProofs.Step214.chebyshev_psi_monotone hw⟩

#print axioms riemann_spectral_lattice_synthesis

end UniquantProofs.Step215
