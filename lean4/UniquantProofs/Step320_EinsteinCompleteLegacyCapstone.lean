module
public import UniquantProofs.Step319_EinsteinFieldEquationTraceTerm
namespace UniquantProofs.Step320
public theorem einstein_complete_legacy_capstone {aN aGR gm cSqB mu kbT lM lS rSc : Int} (hn : aN * cSqB = 2 * gm) (hgr : aGR * cSqB = 4 * gm) (hm : 0 < mu) (ht : 0 < kbT) (hc : lM + lS = 0) : aGR * cSqB = 2 * (aN * cSqB) /\ 0 < mu * kbT /\ lM = -lS /\ 2 * rSc - 4 * rSc = -2 * rSc := ⟨UniquantProofs.Step316.einstein_gr_double_light_deflection hn hgr, UniquantProofs.Step317.einstein_smoluchowski_positive_diffusion hm ht, UniquantProofs.Step318.einstein_de_haas_angular_momentum hc, UniquantProofs.Step319.einstein_4d_ricci_trace_identity rSc⟩
#print axioms einstein_complete_legacy_capstone
end UniquantProofs.Step320
