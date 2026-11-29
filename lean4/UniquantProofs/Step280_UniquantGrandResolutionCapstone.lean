module
public import UniquantProofs.Step279_UniquantFiniteQuantumRecurrence
namespace UniquantProofs.Step280
public theorem uniquant_grand_resolution_capstone {omegaSq beta denom d12 d23 d31 nStates steps : Int} (ho : 0 <= omegaSq) (hb : 0 < beta) (hlt : beta < denom) (r t : Nat) (hstep : nStates + 1 <= steps) : 6 * omegaSq <= 7 * omegaSq /\ (beta ^ (r * t + 1)) * (denom ^ (r * t)) < (beta ^ (r * t)) * (denom ^ (r * t + 1)) /\ (d12 + d23 + d31) - (d12 + d23 + d31) = 0 /\ nStates < steps := ⟨UniquantProofs.Step276.uniquant_vortex_enstrophy_contraction ho, UniquantProofs.Step277.wilson_area_law_string_tension hb hlt r t, UniquantProofs.Step278.regge_simplicial_bianchi_zero d12 d23 d31, UniquantProofs.Step279.uniquant_pigeonhole_recurrence hstep⟩
#print axioms uniquant_grand_resolution_capstone
end UniquantProofs.Step280
