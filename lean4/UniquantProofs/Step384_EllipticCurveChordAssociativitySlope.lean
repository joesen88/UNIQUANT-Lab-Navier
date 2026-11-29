module
public import UniquantProofs.Step383_CauchySchwarz3DTriangleInequality
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step384
public theorem elliptic_curve_chord_point_on_curve {x1 y1 x2 y2 A B : Int} (h1 : y1 ^ 2 = x1 ^ 3 + A * x1 + B) (h2 : y2 ^ 2 = x2 ^ 3 + A * x2 + B) : let dx := x2 - x1; let dy := y2 - y1; let x3n := dy ^ 2 - (x1 + x2) * dx ^ 2; let y3n := dy * (x1 * dx ^ 2 - x3n) - y1 * dx ^ 3; y3n ^ 2 = x3n ^ 3 + A * x3n * dx ^ 4 + B * dx ^ 6 := by
  dsimp only
  have a2 : y1 ^ 2 = x1 ^ 3 + A * x1 + B := h1
  have a3 : y1 ^ 3 = y1 * (x1 ^ 3 + A * x1 + B) := by calc y1 ^ 3 = y1 * y1 ^ 2 := by ring
    _ = _ := by rw [h1]
  have a4 : y1 ^ 4 = (x1 ^ 3 + A * x1 + B) ^ 2 := by calc y1 ^ 4 = (y1 ^ 2) ^ 2 := by ring
    _ = _ := by rw [h1]
  have a5 : y1 ^ 5 = y1 * (x1 ^ 3 + A * x1 + B) ^ 2 := by calc y1 ^ 5 = y1 * (y1 ^ 2) ^ 2 := by ring
    _ = _ := by rw [h1]
  have a6 : y1 ^ 6 = (x1 ^ 3 + A * x1 + B) ^ 3 := by calc y1 ^ 6 = (y1 ^ 2) ^ 3 := by ring
    _ = _ := by rw [h1]
  have b2 : y2 ^ 2 = x2 ^ 3 + A * x2 + B := h2
  have b3 : y2 ^ 3 = y2 * (x2 ^ 3 + A * x2 + B) := by calc y2 ^ 3 = y2 * y2 ^ 2 := by ring
    _ = _ := by rw [h2]
  have b4 : y2 ^ 4 = (x2 ^ 3 + A * x2 + B) ^ 2 := by calc y2 ^ 4 = (y2 ^ 2) ^ 2 := by ring
    _ = _ := by rw [h2]
  have b5 : y2 ^ 5 = y2 * (x2 ^ 3 + A * x2 + B) ^ 2 := by calc y2 ^ 5 = y2 * (y2 ^ 2) ^ 2 := by ring
    _ = _ := by rw [h2]
  have b6 : y2 ^ 6 = (x2 ^ 3 + A * x2 + B) ^ 3 := by calc y2 ^ 6 = (y2 ^ 2) ^ 3 := by ring
    _ = _ := by rw [h2]
  ring_nf
  rw [a6, a5, a4, a3, a2, b6, b5, b4, b3, b2]
  ring
end UniquantProofs.Step384
