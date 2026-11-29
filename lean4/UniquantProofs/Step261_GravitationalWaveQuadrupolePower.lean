module
public import UniquantProofs.Step260_EinsteinGeneralRelativitySynthesis
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step261
public theorem gw_double_quadrupole_fourfold_power {p1 p2 g q1 q2 : Int} (h1 : p1 = 32 * g * q1 ^ 2) (h2 : p2 = 32 * g * q2 ^ 2) (hq : q2 = 2 * q1) : p2 = 4 * p1 := by rw [h2, hq, h1]; ring
end UniquantProofs.Step261
