module
public import UniquantProofs.Step249_InformationGeometryFisherRaoBound
namespace UniquantProofs.Step250
public theorem quarter_millennium_grand_capstone {a0 a1 b0 b1 b_1 b_2 b_3 t12 t23 t31 x0 x1 x2 h fisher variance : Int} (ha0 : a0 ^ 2 = 1) (ha1 : a1 ^ 2 = 1) (hb0 : b0 ^ 2 = 1) (hb1 : b1 ^ 2 = 1) (hgeod : 2 * x1 = x0 + x2) (hcr : 1 <= fisher * variance) (hf : 0 < fisher) : (a0 * (b0 + b1) + a1 * (b0 - b1)) ^ 2 = 4 /\ (b_1 - t12 + t31) + (b_2 + t12 - t23) + (b_3 + t23 - t31) = b_1 + b_2 + b_3 /\ (x1 - x0) ^ 2 + (x2 - x1) ^ 2 <= ((x1 + h) - x0) ^ 2 + (x2 - (x1 + h)) ^ 2 /\ 0 < variance := ⟨UniquantProofs.Step246.bell_chsh_classical_square_four ha0 ha1 hb0 hb1, UniquantProofs.Step247.clearing_house_zero_drift b_1 b_2 b_3 t12 t23 t31, UniquantProofs.Step248.hamilton_least_action_free_particle hgeod, UniquantProofs.Step249.cramer_rao_variance_positive hcr hf⟩
#print axioms quarter_millennium_grand_capstone
end UniquantProofs.Step250
