module
public import UniquantProofs.Step294_EulerPolyhedronTopologyInvariance
namespace UniquantProofs.Step295
public theorem spinor_unitary_thermo_synthesis {psi c s re im tCold tHot v e f : Int} (hunit : c ^ 2 + s ^ 2 = 1) (hc : 0 < tCold) : (-1) * ((-1) * psi) = psi /\ (c * re - s * im) ^ 2 + (s * re + c * im) ^ 2 = re ^ 2 + im ^ 2 /\ tHot - tCold < tHot /\ v - (e + 1) + (f + 1) = v - e + f := ⟨UniquantProofs.Step291.dirac_spinor_double_rotation psi, UniquantProofs.Step292.schrodinger_unitary_norm_conservation hunit re im, UniquantProofs.Step293.carnot_efficiency_below_unity hc, UniquantProofs.Step294.euler_face_triangulation_invariant v e f⟩
end UniquantProofs.Step295
