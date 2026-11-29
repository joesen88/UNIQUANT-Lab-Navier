module
public import UniquantProofs.Step317_EinsteinSmoluchowskiDiffusionRelation
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step318
public theorem einstein_de_haas_angular_momentum {lMech lSpin : Int} (hcons : lMech + lSpin = 0) : lMech = -lSpin := by linarith
end UniquantProofs.Step318
