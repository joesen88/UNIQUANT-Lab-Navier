module
public import UniquantProofs.Step253_EinsteinPhotoelectricQuantumThreshold
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step254
public theorem brownian_double_time_variance {x1 x2 d t1 t2 : Int} (h1 : x1 = 2 * d * t1) (h2 : x2 = 2 * d * t2) (ht : t2 = 2 * t1) : x2 = 2 * x1 := by rw [h2, ht, h1]; ring
end UniquantProofs.Step254
