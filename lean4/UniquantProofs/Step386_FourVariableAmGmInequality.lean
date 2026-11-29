module
public import UniquantProofs.Step385_DeepMathematicalProofsCapstone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step386
public theorem am_gm_four_variables {a b c d : Int} (ha : 0 <= a) (hb : 0 <= b) (hc : 0 <= c) (hd : 0 <= d) : 256 * (a * b * c * d) <= (a + b + c + d) ^ 4 := by
  have h1 : 4 * (a * b) <= (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
  have h2 : 4 * (c * d) <= (c + d) ^ 2 := by nlinarith [sq_nonneg (c - d)]
  have h3 : 4 * ((a + b) * (c + d)) <= (a + b + c + d) ^ 2 := by nlinarith [sq_nonneg ((a + b) - (c + d))]
  have h12 : 16 * (a * b * c * d) <= ((a + b) * (c + d)) ^ 2 := by nlinarith [mul_nonneg ha hb, mul_nonneg hc hd]
  nlinarith [mul_nonneg (add_nonneg ha hb) (add_nonneg hc hd)]
end UniquantProofs.Step386
