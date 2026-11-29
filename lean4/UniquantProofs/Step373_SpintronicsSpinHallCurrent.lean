module
public import UniquantProofs.Step372_SuperconductorMeissnerExpulsion
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step373
public theorem spintronics_pure_spin_current (jUp jDown : Int) (hbal : jUp + jDown = 0) : jUp - jDown = 2 * jUp := by linarith
end UniquantProofs.Step373
