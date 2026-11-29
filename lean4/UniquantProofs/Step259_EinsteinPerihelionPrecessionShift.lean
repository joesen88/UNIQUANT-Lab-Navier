module
public import UniquantProofs.Step258_SchwarzschildHorizonEscapeBound
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step259
public theorem einstein_perihelion_advance_positive {sixPi gm : Int} (hpi : 0 < sixPi) (hgm : 0 < gm) : 0 < sixPi * gm := by nlinarith
end UniquantProofs.Step259
