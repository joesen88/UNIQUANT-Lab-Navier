module
public import UniquantProofs.Step363_FermiDiracPauliOccupancyBound
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step364
public theorem bcs_quasiparticle_energy_gap (xi deltaGap : Int) : deltaGap ^ 2 <= xi ^ 2 + deltaGap ^ 2 := by nlinarith
end UniquantProofs.Step364
