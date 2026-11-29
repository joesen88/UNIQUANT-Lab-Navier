module
public import UniquantProofs.Step251_EinsteinEnergyMomentumInvariant
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step252
public theorem einstein_subluminal_velocity_addition {c u v : Int} (hc : 0 < c) (hu : u ^ 2 < c ^ 2) (hv : v ^ 2 < c ^ 2) : (c ^ 2 * (u + v)) ^ 2 < (c * (c ^ 2 + u * v)) ^ 2 := by
  have h1 : 0 < c ^ 2 := by positivity
  have h2 : 0 < (c ^ 2 - u ^ 2) * (c ^ 2 - v ^ 2) := by nlinarith
  have hid : (c * (c ^ 2 + u * v)) ^ 2 - (c ^ 2 * (u + v)) ^ 2 = c ^ 2 * ((c ^ 2 - u ^ 2) * (c ^ 2 - v ^ 2)) := by ring
  nlinarith
end UniquantProofs.Step252
