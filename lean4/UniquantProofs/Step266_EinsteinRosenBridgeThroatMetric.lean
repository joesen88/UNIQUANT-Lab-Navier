module
public import UniquantProofs.Step265_EinsteinQuantumCosmologySynthesis
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step266
public theorem einstein_rosen_throat_bound {r rs u : Int} (hbridge : u ^ 2 = r - rs) : rs <= r := by
  have hsq : 0 <= u ^ 2 := sq_nonneg u
  linarith
end UniquantProofs.Step266
