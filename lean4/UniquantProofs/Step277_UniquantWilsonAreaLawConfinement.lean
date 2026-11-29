module
public import UniquantProofs.Step276_UniquantVortexStretchingCap
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step277
public theorem wilson_area_law_string_tension {beta denom : Int} (hb : 0 < beta) (hlt : beta < denom) (r t : Nat) : (beta ^ (r * t + 1)) * (denom ^ (r * t)) < (beta ^ (r * t)) * (denom ^ (r * t + 1)) := by
  have hd : 0 < denom := by linarith
  have hp : 0 < (beta ^ (r * t)) * (denom ^ (r * t)) := by positivity
  have h1 : (beta ^ (r * t + 1)) * (denom ^ (r * t)) = beta * ((beta ^ (r * t)) * (denom ^ (r * t))) := by rw [pow_succ]; ring
  have h2 : (beta ^ (r * t)) * (denom ^ (r * t + 1)) = denom * ((beta ^ (r * t)) * (denom ^ (r * t))) := by rw [pow_succ]; ring
  rw [h1, h2]; nlinarith
end UniquantProofs.Step277
