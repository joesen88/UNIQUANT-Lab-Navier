module
public import UniquantProofs.Step259_EinsteinPerihelionPrecessionShift
namespace UniquantProofs.Step260
public theorem einstein_general_relativity_synthesis {mi mg a g cSq r gm rs1 rs2 gm1 gm2 sixPi : Int} (heq : mi = mg) (hf : mi * a = mg * g) (hgm : 0 < gm) (h1 : rs1 * cSq = 2 * gm1) (h2 : rs2 * cSq = 2 * gm2) (hm : gm2 = 2 * gm1) (hpi : 0 < sixPi) : mg * (a - g) = 0 /\ cSq * r - gm < cSq * r /\ rs2 * cSq = 2 * (rs1 * cSq) /\ 0 < sixPi * gm := ⟨UniquantProofs.Step256.equivalence_principle_universal_free_fall heq hf, UniquantProofs.Step257.gravitational_redshift_clock_slowing hgm, UniquantProofs.Step258.schwarzschild_double_mass_horizon h1 h2 hm, UniquantProofs.Step259.einstein_perihelion_advance_positive hpi hgm⟩
#print axioms einstein_general_relativity_synthesis
end UniquantProofs.Step260
