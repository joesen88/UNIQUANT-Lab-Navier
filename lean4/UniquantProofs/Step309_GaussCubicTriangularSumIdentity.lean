module
public import UniquantProofs.Step308_SophieGermainFactorizationIdentity
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step309
public theorem nicomachus_cube_triangular_step (n : Int) : (n * (n + 1)) ^ 2 + 4 * (n + 1) ^ 3 = ((n + 1) * (n + 2)) ^ 2 := by ring
end UniquantProofs.Step309
