module
public import UniquantProofs.Step235_RenormalizationAndQuantumTopologySynthesis
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step236
public theorem kdv_soliton_double_wavenumber_scaling {ca1 ca2 k1 k2 : Int} (h1 : ca1 = 4 * k1 ^ 2) (h2 : ca2 = 4 * k2 ^ 2) (hk : k2 = 2 * k1) : ca2 = 4 * ca1 := by rw [h2, hk, h1]; ring
end UniquantProofs.Step236
