module
public import UniquantProofs.Step367_SemiconductorMassActionLaw
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step368
public theorem drude_conductivity_positive {nDens eSq tau : Int} (hn : 0 < nDens) (he : 0 < eSq) (ht : 0 < tau) : 0 < nDens * eSq * tau := by nlinarith [mul_pos hn he]
end UniquantProofs.Step368
