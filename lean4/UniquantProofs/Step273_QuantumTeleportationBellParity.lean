module
public import UniquantProofs.Step272_HeisenbergUncertaintyProductBound
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step273
public theorem teleportation_pauli_xz_involution (psi xSign zSign : Int) (hx : xSign ^ 2 = 1) (hz : zSign ^ 2 = 1) : xSign * (zSign * (zSign * (xSign * psi))) = psi := by calc xSign * (zSign * (zSign * (xSign * psi))) = (xSign ^ 2) * (zSign ^ 2) * psi := by ring
  _ = 1 * 1 * psi := by rw [hx, hz]
  _ = psi := by ring
end UniquantProofs.Step273
