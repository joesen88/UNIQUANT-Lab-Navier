module
public import UniquantProofs.Step262_BoseEinsteinCondensationThreshold
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step263
public theorem einstein_laser_population_inversion {bCoeff n1 n2 : Int} (hb : 0 < bCoeff) (hinv : n1 < n2) : bCoeff * n1 < bCoeff * n2 := by nlinarith
end UniquantProofs.Step263
