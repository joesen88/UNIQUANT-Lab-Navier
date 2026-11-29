module
public import UniquantProofs.Step378_PeltierSeebeckThermoelectricity
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step379
public theorem pn_junction_depletion_balance {nA xP nD xN : Int} (hneut : nA * xP = nD * xN) : nA * xP - nD * xN = 0 := by rw [hneut]; ring
end UniquantProofs.Step379
