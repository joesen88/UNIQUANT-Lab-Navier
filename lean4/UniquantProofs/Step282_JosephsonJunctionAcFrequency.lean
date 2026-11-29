module
public import UniquantProofs.Step281_SuperconductingFluxQuantization
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step282
public theorem josephson_double_voltage_freq {hf1 hf2 twoE v1 v2 : Int} (h1 : hf1 = twoE * v1) (h2 : hf2 = twoE * v2) (hv : v2 = 2 * v1) : hf2 = 2 * hf1 := by rw [h2, hv, h1]; ring
end UniquantProofs.Step282
