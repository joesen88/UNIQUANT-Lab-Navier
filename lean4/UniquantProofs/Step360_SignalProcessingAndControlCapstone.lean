module
public import UniquantProofs.Step359_SavitzkyGolaySymmetricSmoothing
namespace UniquantProofs.Step360
public theorem signal_processing_control_capstone {kp ki kd pPrior rNoise a d : Int} (hp : 0 < pPrior) (hr : 0 < rNoise) : ((1 : Int) * 1 + 1 * (-1) + 1 * 1 + 1 * (-1) = 0 /\ (1 : Int) * 1 + 0 * (-1) + (-1) * 1 + 0 * (-1) = 0) /\ kp * 0 + ki * 0 + kd * (0 - 0) = 0 /\ pPrior * rNoise < pPrior * (pPrior + rNoise) /\ -3 * (a - 2 * d) + 12 * (a - d) + 17 * a + 12 * (a + d) - 3 * (a + 2 * d) = 35 * a := ⟨UniquantProofs.Step356.dft_4point_orthogonality, UniquantProofs.Step357.pid_equilibrium_zero_output kp ki kd, UniquantProofs.Step358.kalman_posterior_variance_decay hp hr, UniquantProofs.Step359.savitzky_golay_5pt_linear_exact a d⟩
#print axioms signal_processing_control_capstone
end UniquantProofs.Step360
