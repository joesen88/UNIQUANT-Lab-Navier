module
public import UniquantProofs.Step327_LiouvillePhaseSpaceVolumePreservation
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step328
public theorem kepler_areal_velocity_invariant (x y vx vy dt : Int) : (x + vx * dt) * vy - (y + vy * dt) * vx = x * vy - y * vx := by ring
end UniquantProofs.Step328
