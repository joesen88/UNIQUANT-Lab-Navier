module
public import UniquantProofs.Step230_HodgePoincareGrandSynthesis
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step231
public theorem block_spin_2x2_mass_conservation (m11 m12 m21 m22 : Int) : (m11 + m12) + (m21 + m22) = m11 + m12 + m21 + m22 := by ring
end UniquantProofs.Step231
