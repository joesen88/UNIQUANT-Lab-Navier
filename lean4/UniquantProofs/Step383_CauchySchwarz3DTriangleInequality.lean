module
public import UniquantProofs.Step382_Matrix2x2CayleyHamiltonTheorem
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step383
public theorem minkowski_3d_triangle_bound {x1 x2 x3 y1 y2 y3 nx ny : Int} (hnx0 : 0 <= nx) (hny0 : 0 <= ny) (hnx : nx ^ 2 = x1 ^ 2 + x2 ^ 2 + x3 ^ 2) (hny : ny ^ 2 = y1 ^ 2 + y2 ^ 2 + y3 ^ 2) : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 <= nx ^ 2 * ny ^ 2 /\ (x1 + y1) ^ 2 + (x2 + y2) ^ 2 + (x3 + y3) ^ 2 <= (nx + ny) ^ 2 := by
  have hlag : (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) * (y1 ^ 2 + y2 ^ 2 + y3 ^ 2) - (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 = (x2 * y3 - x3 * y2) ^ 2 + (x3 * y1 - x1 * y3) ^ 2 + (x1 * y2 - x2 * y1) ^ 2 := by ring
  have hcs : (x1 * y1 + x2 * y2 + x3 * y3) ^ 2 <= nx ^ 2 * ny ^ 2 := by nlinarith [sq_nonneg (x2 * y3 - x3 * y2), sq_nonneg (x3 * y1 - x1 * y3), sq_nonneg (x1 * y2 - x2 * y1)]
  have hdot : x1 * y1 + x2 * y2 + x3 * y3 <= nx * ny := by nlinarith [mul_nonneg hnx0 hny0]
  refine ⟨hcs, ?_⟩
  nlinarith
end UniquantProofs.Step383
