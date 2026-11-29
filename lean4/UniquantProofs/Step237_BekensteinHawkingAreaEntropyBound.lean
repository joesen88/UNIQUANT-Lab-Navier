module
public import UniquantProofs.Step236_SolitonDispersionSteepeningBalance
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step237
public theorem hawking_area_merger_monotonicity {m1 m2 : Int} (hm1 : 0 <= m1) (hm2 : 0 <= m2) : m1 ^ 2 + m2 ^ 2 <= (m1 + m2) ^ 2 := by nlinarith
end UniquantProofs.Step237
