module
public import UniquantProofs.Step373_SpintronicsSpinHallCurrent
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step374
public theorem mott_insulator_gap_positive {uHubbard wBand : Int} (hmott : wBand < uHubbard) : 0 < uHubbard - wBand := by linarith
end UniquantProofs.Step374
