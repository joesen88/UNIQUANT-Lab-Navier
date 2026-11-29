module
public import UniquantProofs.Step328_KeplerEqualAreasAngularMomentum
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step329
public theorem kolmogorov_five_thirds_octave_ratio {eCubed k1 k2 : Int} (hk : k2 = 2 * k1) : eCubed * k2 ^ 5 = 32 * (eCubed * k1 ^ 5) := by rw [hk]; ring
end UniquantProofs.Step329
