module
public import UniquantProofs.Step229_BettiNumbersAndPoincareDuality
namespace UniquantProofs.Step230
public theorem hodge_poincare_grand_synthesis (V E F f0 f1 f2 du deltau : Int) {b0 b1 b2 b3 : Int} (hd0 : b0 = b3) (hd1 : b1 = b2) : UniquantProofs.Step226.eulerChar (V + 1) (E + 1) F = UniquantProofs.Step226.eulerChar V E F /\ (f1 - f0) + (f2 - f1) - (f2 - f0) = 0 /\ (du ^ 2 + deltau ^ 2 = 0 <-> (du = 0 /\ deltau = 0)) /\ b0 - b1 + b2 - b3 = 0 := ⟨UniquantProofs.Step226.euler_edge_subdivision_invariance V E F, UniquantProofs.Step227.simplicial_coboundary_squared_zero f0 f1 f2, UniquantProofs.Step228.hodge_harmonic_iff_closed_and_coclosed du deltau, UniquantProofs.Step229.poincare_duality_3d_euler_zero hd0 hd1⟩
#print axioms hodge_poincare_grand_synthesis
end UniquantProofs.Step230
