module
public import UniquantProofs.Step379_PnJunctionSpaceChargeNeutrality
namespace UniquantProofs.Step380
public theorem condensed_matter_grand_capstone {vF kx ky jEx s1 s2 piC sC tAbs nA xP nD xN : Int} (hj : 0 < jEx) (hs : s1 * s2 <= s1 ^ 2) (hk : piC = sC * tAbs) (hn : nA * xP = nD * xN) : (vF * kx) ^ 2 + (vF * ky) ^ 2 = vF ^ 2 * (kx ^ 2 + ky ^ 2) /\ -jEx * s1 ^ 2 <= -jEx * (s1 * s2) /\ piC * 2 = sC * (2 * tAbs) /\ nA * xP - nD * xN = 0 := ⟨UniquantProofs.Step376.graphene_dirac_cone_energy_sq vF kx ky, UniquantProofs.Step377.heisenberg_ferromagnet_aligned_min hj hs, UniquantProofs.Step378.kelvin_peltier_seebeck_relation hk, UniquantProofs.Step379.pn_junction_depletion_balance hn⟩
#print axioms condensed_matter_grand_capstone
end UniquantProofs.Step380
