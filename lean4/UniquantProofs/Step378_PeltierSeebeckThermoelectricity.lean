module
public import UniquantProofs.Step377_HeisenbergMagnonSpinWave
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step378
public theorem kelvin_peltier_seebeck_relation {piCoeff sCoeff tAbs : Int} (hkelvin : piCoeff = sCoeff * tAbs) : piCoeff * 2 = sCoeff * (2 * tAbs) := by rw [hkelvin]; ring
end UniquantProofs.Step378
