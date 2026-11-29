module
public import UniquantProofs.Step284_NashEquilibriumBestResponseStability
namespace UniquantProofs.Step285
public theorem superconductivity_game_theory_synthesis {n phi0 hf1 hf2 twoE v1 v2 uRow vSaddle uCol uDev uEq : Int} (h1 : hf1 = twoE * v1) (h2 : hf2 = twoE * v2) (hv : v2 = 2 * v1) (hm1 : uRow <= vSaddle) (hm2 : vSaddle <= uCol) (hn : uDev <= uEq) : (n + 1) * phi0 - n * phi0 = phi0 /\ hf2 = 2 * hf1 /\ uRow <= uCol /\ uDev - uEq <= 0 := ⟨UniquantProofs.Step281.flux_quantization_step n phi0, UniquantProofs.Step282.josephson_double_voltage_freq h1 h2 hv, UniquantProofs.Step283.zero_sum_maximin_le_minimax hm1 hm2, UniquantProofs.Step284.nash_no_profitable_deviation hn⟩
end UniquantProofs.Step285
