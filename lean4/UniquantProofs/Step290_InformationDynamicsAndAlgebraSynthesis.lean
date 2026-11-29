module
public import UniquantProofs.Step289_GaloisFieldFermatLittleInvariant
namespace UniquantProofs.Step290
public theorem information_dynamics_algebra_synthesis {rate cap s0 s1 s2 amp a b : Int} (hcap : rate < cap) (h01 : s0 <= s1) (h12 : s1 <= s2) : 0 < cap - rate /\ s0 <= s2 /\ amp + (-amp) = 0 /\ (a + b) ^ 2 - (a ^ 2 + b ^ 2) = 2 * (a * b) := ⟨UniquantProofs.Step286.shannon_reliable_rate_margin hcap, UniquantProofs.Step287.boltzmann_entropy_arrow h01 h12, UniquantProofs.Step288.feynman_destructive_phase_zero amp, UniquantProofs.Step289.frobenius_char2_even_cross_term a b⟩
#print axioms information_dynamics_algebra_synthesis
end UniquantProofs.Step290
