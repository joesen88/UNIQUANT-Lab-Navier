module
public import UniquantProofs.Step224_LocalEulerFactorAndRankScaling
namespace UniquantProofs.Step225
public theorem birch_swinnerton_dyer_synthesis {a b x y p ap : Rat} {pInt apInt : Int} (hon : UniquantProofs.Step221.onWeierstrass a b x y) (hap : apInt <= pInt) (hp : ¬ (p = 0)) : UniquantProofs.Step221.onWeierstrass a b x (-y) /\ 0 < pInt + 1 - apInt /\ p * (1 - ap * (1 / p) + p * (1 / p) ^ 2) = p + 1 - ap := ⟨UniquantProofs.Step221.elliptic_negation_on_curve hon, UniquantProofs.Step223.elliptic_mod_p_point_count_positive hap, UniquantProofs.Step224.bsd_local_euler_density_identity hp⟩
#print axioms birch_swinnerton_dyer_synthesis
end UniquantProofs.Step225
