module
public import UniquantProofs.Step387_Matrix3x3TransposeDeterminant
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step388
public theorem rayleigh_ritz_spectral_floor {lam0 lam1 c0 c1 : Int} (hgap : lam0 <= lam1) : lam0 * (c0 ^ 2 + c1 ^ 2) <= lam0 * c0 ^ 2 + lam1 * c1 ^ 2 := by nlinarith [sq_nonneg c1]
end UniquantProofs.Step388
