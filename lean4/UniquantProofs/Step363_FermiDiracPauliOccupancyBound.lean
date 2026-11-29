module
public import UniquantProofs.Step362_BlochCrystalLatticePeriodicity
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step363
public theorem pauli_fermi_occupancy_bound {nOcc : Int} (h0 : 0 <= nOcc) (h1 : nOcc <= 1) : 0 <= nOcc * (1 - nOcc) := by nlinarith
end UniquantProofs.Step363
