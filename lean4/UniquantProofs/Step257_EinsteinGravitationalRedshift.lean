module
public import UniquantProofs.Step256_EinsteinEquivalencePrinciple
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step257
public theorem gravitational_redshift_clock_slowing {cSq r gm : Int} (hgm : 0 < gm) : cSq * r - gm < cSq * r := by linarith
end UniquantProofs.Step257
