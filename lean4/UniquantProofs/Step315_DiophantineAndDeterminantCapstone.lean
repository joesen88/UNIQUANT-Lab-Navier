module
public import UniquantProofs.Step314_LagrangeThreeDimCrossDeterminant
namespace UniquantProofs.Step315
public theorem diophantine_determinant_capstone (d x1 y1 x2 y2 f0 f1 a1 a2 a3 b1 b2 b3 : Int) : (x1 ^ 2 - d * y1 ^ 2) * (x2 ^ 2 - d * y2 ^ 2) = (x1 * x2 + d * y1 * y2) ^ 2 - d * (x1 * y2 + y1 * x2) ^ 2 /\ (1766319049 : Int) ^ 2 - 61 * (226153980 : Int) ^ 2 = 1 /\ f1 * (f0 + 2 * f1) - (f0 + f1) ^ 2 = -(f0 * (f0 + f1) - f1 ^ 2) /\ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2) - (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 = (a2 * b3 - a3 * b2) ^ 2 + (a3 * b1 - a1 * b3) ^ 2 + (a1 * b2 - a2 * b1) ^ 2 := ⟨UniquantProofs.Step311.pell_brahmagupta_composition d x1 y1 x2 y2, UniquantProofs.Step312.pell_d61_minimal_solution, UniquantProofs.Step313.fibonacci_cassini_matrix_det f0 f1, UniquantProofs.Step314.lagrange_3d_cross_norm_identity a1 a2 a3 b1 b2 b3⟩
#print axioms diophantine_determinant_capstone
end UniquantProofs.Step315
