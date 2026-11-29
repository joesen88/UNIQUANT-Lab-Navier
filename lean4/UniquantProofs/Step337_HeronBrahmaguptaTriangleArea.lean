module
public import UniquantProofs.Step336_VietaQuadraticRootCoefficients
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step337
public theorem heron_16_area_squared (a b c : Int) : (a + b + c) * (-a + b + c) * (a - b + c) * (a + b - c) = 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2) - (a ^ 4 + b ^ 4 + c ^ 4) := by ring
end UniquantProofs.Step337
