module
public import UniquantProofs.Step264_FriedmannEinsteinCosmologicalExpansion
namespace UniquantProofs.Step265
public theorem einstein_quantum_cosmology_synthesis {p1 p2 g q1 q2 nTot nExc bCoeff n1 n2 eightPiG rho aSq : Int} (h1 : p1 = 32 * g * q1 ^ 2) (h2 : p2 = 32 * g * q2 ^ 2) (hq : q2 = 2 * q1) (hbec : nExc < nTot) (hb : 0 < bCoeff) (hinv : n1 < n2) (hg : 0 < eightPiG) (hr : 0 < rho) (ha : 0 < aSq) : p2 = 4 * p1 /\ 0 < nTot - nExc /\ bCoeff * n1 < bCoeff * n2 /\ 0 < eightPiG * rho * aSq := ⟨UniquantProofs.Step261.gw_double_quadrupole_fourfold_power h1 h2 hq, UniquantProofs.Step262.bec_macroscopic_condensate_positive hbec, UniquantProofs.Step263.einstein_laser_population_inversion hb hinv, UniquantProofs.Step264.friedmann_flat_expansion_positive hg hr ha⟩
#print axioms einstein_quantum_cosmology_synthesis
end UniquantProofs.Step265
