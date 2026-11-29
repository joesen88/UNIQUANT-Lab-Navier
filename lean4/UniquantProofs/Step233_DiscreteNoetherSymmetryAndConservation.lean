module
public import UniquantProofs.Step232_ToricCodePlaquetteVertexStabilizers
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step233
public theorem noether_shift_invariance_momentum {v1 v2 : Int} (hshift : v2 = v1) (p : Int) : p - (v2 - v1) = p := by rw [hshift]; ring
end UniquantProofs.Step233
