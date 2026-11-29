module
public import UniquantProofs.Step309_GaussCubicTriangularSumIdentity
namespace UniquantProofs.Step310
public theorem pure_number_theory_gems_capstone (a b c d a1 a2 a3 a4 b1 b2 b3 b4 n : Int) : (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) = (a * c - b * d) ^ 2 + (a * d + b * c) ^ 2 /\ a ^ 4 + 4 * b ^ 4 = (a ^ 2 + 2 * b ^ 2 + 2 * a * b) * (a ^ 2 + 2 * b ^ 2 - 2 * a * b) /\ (n * (n + 1)) ^ 2 + 4 * (n + 1) ^ 3 = ((n + 1) * (n + 2)) ^ 2 /\ (a1 ^ 2 + a2 ^ 2 + a3 ^ 2 + a4 ^ 2) * (b1 ^ 2 + b2 ^ 2 + b3 ^ 2 + b4 ^ 2) = (a1 * b1 - a2 * b2 - a3 * b3 - a4 * b4) ^ 2 + (a1 * b2 + a2 * b1 + a3 * b4 - a4 * b3) ^ 2 + (a1 * b3 - a2 * b4 + a3 * b1 + a4 * b2) ^ 2 + (a1 * b4 + a2 * b3 - a3 * b2 + a4 * b1) ^ 2 := ⟨UniquantProofs.Step306.brahmagupta_fibonacci_two_squares a b c d, UniquantProofs.Step308.sophie_germain_factorization a b, UniquantProofs.Step309.nicomachus_cube_triangular_step n, UniquantProofs.Step307.euler_four_square_identity a1 a2 a3 a4 b1 b2 b3 b4⟩
#print axioms pure_number_theory_gems_capstone
end UniquantProofs.Step310
