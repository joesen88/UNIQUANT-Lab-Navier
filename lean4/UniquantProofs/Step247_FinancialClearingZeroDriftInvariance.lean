module
public import UniquantProofs.Step246_BellChshQuantumCorrelationBound
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step247
public theorem clearing_house_zero_drift (b1 b2 b3 t12 t23 t31 : Int) : (b1 - t12 + t31) + (b2 + t12 - t23) + (b3 + t23 - t31) = b1 + b2 + b3 := by ring
end UniquantProofs.Step247
