module
public import UniquantProofs.Step394_SylvesterPositiveDefiniteCriterion
namespace UniquantProofs.Step395
public theorem spectral_graph_density_capstone {a b c d x1 x2 x3 p00 p11 cRe cIm sa sb sc sx sy : Int} (hpos : cRe ^ 2 + cIm ^ 2 <= p00 * p11) (hsa : 0 < sa) (hdet : 0 < sa * sc - sb ^ 2) : ((a * c - b * d) ^ 2 + (a * d + b * c) ^ 2) = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) /\ 0 <= x1 * (2 * x1 - x2 - x3) + x2 * (2 * x2 - x1 - x3) + x3 * (2 * x3 - x1 - x2) /\ p00 ^ 2 + 2 * (cRe ^ 2 + cIm ^ 2) + p11 ^ 2 <= (p00 + p11) ^ 2 /\ 0 <= sa * (sa * sx ^ 2 + 2 * sb * sx * sy + sc * sy ^ 2) := ⟨UniquantProofs.Step391.gaussian_integer_norm_mul a b c d, UniquantProofs.Step392.graph_laplacian_3node_nonneg x1 x2 x3, UniquantProofs.Step393.density_matrix_purity_ceiling hpos, UniquantProofs.Step394.sylvester_2x2_positive_definite hsa hdet⟩
#print axioms spectral_graph_density_capstone
end UniquantProofs.Step395
