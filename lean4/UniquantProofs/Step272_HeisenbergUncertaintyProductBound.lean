module
public import UniquantProofs.Step271_QuantumNoCloningLinearity
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step272
public theorem heisenberg_uncertainty_product_positive {dx dp hbarHalf : Int} (hu : hbarHalf <= dx * dp) (hh : 0 < hbarHalf) : 0 < dx * dp := by linarith
end UniquantProofs.Step272
