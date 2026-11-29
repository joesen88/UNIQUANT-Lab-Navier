module
public import UniquantProofs.Step237_BekensteinHawkingAreaEntropyBound
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step238
public theorem landauer_erasure_heat_positive {bits temp ln2Num : Int} (hb : 1 <= bits) (ht : 0 < temp) (hl : 0 < ln2Num) : 0 < bits * temp * ln2Num := by
  have hbt : 0 < bits * temp := by nlinarith
  nlinarith
end UniquantProofs.Step238
