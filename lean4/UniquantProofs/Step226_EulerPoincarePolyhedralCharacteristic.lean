module
public import UniquantProofs.Step225_BirchSwinnertonDyerSynthesis
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step226
public def eulerChar (V E F : Int) : Int := V - E + F
public theorem euler_edge_subdivision_invariance (V E F : Int) : eulerChar (V + 1) (E + 1) F = eulerChar V E F := by unfold eulerChar; ring
public theorem euler_face_subdivision_invariance (V E F : Int) : eulerChar V (E + 1) (F + 1) = eulerChar V E F := by unfold eulerChar; ring
end UniquantProofs.Step226
