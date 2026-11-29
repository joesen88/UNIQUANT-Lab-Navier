module
public import UniquantProofs.Step252_EinsteinRelativisticVelocityAddition
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step253
public theorem photoelectric_emission_threshold {hNu workFn : Int} (hw : workFn < hNu) : 0 < hNu - workFn := by linarith
end UniquantProofs.Step253
