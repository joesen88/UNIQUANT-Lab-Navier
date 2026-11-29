module
public import UniquantProofs.Step295_SpinorUnitaryThermodynamicSynthesis
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step296
public theorem gauss_bonnet_curvature_transfer (k1 k2 delta : Int) : (k1 + delta) + (k2 - delta) = k1 + k2 := by ring
end UniquantProofs.Step296
