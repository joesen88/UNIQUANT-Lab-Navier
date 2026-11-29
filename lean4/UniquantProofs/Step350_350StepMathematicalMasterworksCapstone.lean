module
public import UniquantProofs.Step349_PickLatticePolygonAreaDoubled
namespace UniquantProofs.Step350
public theorem milestone_350_math_masterworks (fP fC a b c d e f x i1 b1 i2 b2 k : Int) : (fC + fP) ^ 2 - (fC + fP) * fC - fC ^ 2 = -(fC ^ 2 - fC * fP - fP ^ 2) /\ a * (e * d - b * f) + b * (a * f - e * c) = e * (a * d - b * c) /\ 2 * (2 * x ^ 2 - 1) ^ 2 - 1 = 8 * x ^ 4 - 8 * x ^ 2 + 1 /\ (2 * i1 + b1 - 2) + (2 * i2 + b2 - 2) = 2 * (i1 + i2 + k) + (b1 + b2 - 2 * k - 2) - 2 := ⟨UniquantProofs.Step346.fibonacci_golden_norm_alternation fP fC, UniquantProofs.Step347.cramer_2x2_exact_identity a b c d e f, UniquantProofs.Step348.chebyshev_t4_exact_expansion x, UniquantProofs.Step349.pick_lattice_polygon_gluing i1 b1 i2 b2 k⟩
#print axioms milestone_350_math_masterworks
end UniquantProofs.Step350
