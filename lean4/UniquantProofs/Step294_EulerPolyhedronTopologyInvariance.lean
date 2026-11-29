module
public import UniquantProofs.Step293_CarnotThermodynamicEfficiencyCeiling
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step294
public theorem euler_face_triangulation_invariant (v e f : Int) : v - (e + 1) + (f + 1) = v - e + f := by ring
end UniquantProofs.Step294
