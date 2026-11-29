module
public import UniquantProofs.Step226_EulerPoincarePolyhedralCharacteristic
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step227
public theorem simplicial_coboundary_squared_zero (f0 f1 f2 : Int) : (f1 - f0) + (f2 - f1) - (f2 - f0) = 0 := by ring
public theorem simplicial_tetrahedron_boundary_zero (f01 f02 f03 f12 f13 f23 : Int) : (f12 - f02 + f01) - (f13 - f03 + f01) + (f23 - f03 + f02) - (f23 - f13 + f12) = 0 := by ring
end UniquantProofs.Step227
