module
public import UniquantProofs.Step364_BcsSuperconductorEnergyGap
namespace UniquantProofs.Step365
public theorem solid_state_quantum_optics_capstone {d1 d2 cCas x n a nOcc xi deltaGap : Int} (hd1 : 0 < d1) (hd12 : d1 < d2) (hc : 0 < cCas) (h0 : 0 <= nOcc) (h1 : nOcc <= 1) : cCas * d1 ^ 4 < cCas * d2 ^ 4 /\ (x + n * a) - n * a = x /\ 0 <= nOcc * (1 - nOcc) /\ deltaGap ^ 2 <= xi ^ 2 + deltaGap ^ 2 := ⟨UniquantProofs.Step361.casimir_closer_plates_stronger hd1 hd12 hc, UniquantProofs.Step362.bloch_crystal_lattice_shift x n a, UniquantProofs.Step363.pauli_fermi_occupancy_bound h0 h1, UniquantProofs.Step364.bcs_quasiparticle_energy_gap xi deltaGap⟩
#print axioms solid_state_quantum_optics_capstone
end UniquantProofs.Step365
