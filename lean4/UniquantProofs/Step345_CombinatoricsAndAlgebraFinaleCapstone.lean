module
public import UniquantProofs.Step344_BezoutConsecutiveCoprimality
namespace UniquantProofs.Step345
public theorem combinatorics_algebra_finale (n a b : Int) : (n + 1) ^ 2 - n ^ 2 = 2 * n + 1 /\ (a + b) ^ 3 = a ^ 3 + 3 * a ^ 2 * b + 3 * a * b ^ 2 + b ^ 3 /\ n * (n + 1) + 2 * (n + 1) = (n + 1) * (n + 2) /\ 1 * (n + 1) - 1 * n = 1 := ⟨UniquantProofs.Step341.pascal_square_step n, UniquantProofs.Step342.binomial_cube_expansion a b, UniquantProofs.Step343.gauss_sum_induction_step n, UniquantProofs.Step344.bezout_consecutive_coprime n⟩
#print axioms combinatorics_algebra_finale
end UniquantProofs.Step345
