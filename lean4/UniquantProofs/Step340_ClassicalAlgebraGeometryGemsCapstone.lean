module
public import UniquantProofs.Step339_CatalanVandermondeDeterminant3x3
namespace UniquantProofs.Step340
public theorem classical_algebra_geometry_capstone (x r1 r2 a b c m n y z : Int) : (x - r1) * (x - r2) = x ^ 2 - (r1 + r2) * x + r1 * r2 /\ (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4) /\ (m ^ 2 - n ^ 2) ^ 2 + (2 * m * n) ^ 2 = (m ^ 2 + n ^ 2) ^ 2 /\ (y - x) * (z - x) * (z - y) = (x * y ^ 2 + y * z ^ 2 + z * x ^ 2) - (x ^ 2 * y + y ^ 2 * z + z ^ 2 * x) := ⟨UniquantProofs.Step336.vieta_quadratic_roots x r1 r2, UniquantProofs.Step337.heron_16_area_squared a b c, UniquantProofs.Step338.euclid_pythagorean_triple m n, UniquantProofs.Step339.vandermonde_3x3_determinant x y z⟩
#print axioms classical_algebra_geometry_capstone
end UniquantProofs.Step340
