module
public import UniquantProofs.Step242_ControlLyapunovDiscreteStability
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step243
public theorem sir_total_population_invariant (s i r inf rec : Int) : (s - inf) + (i + inf - rec) + (r + rec) = s + i + r := by ring
end UniquantProofs.Step243
