module
public import UniquantProofs.Step230_HodgePoincareGrandSynthesis
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step231
public theorem block_spin_2x2_mass_conservation (m11 m12 m21 m22 : Int) : (m11 + m12) + (m21 + m22) = m11 + m12 + m21 + m22 := by ring
<<<<<<< HEAD
public theorem plaquette_2x2_stokes_renormalization (p11 p12 p21 p22 : Int) : p11 + p12 + p21 + p22 = (p11 + p21) + (p12 + p22) := by ring
=======
>>>>>>> dev
end UniquantProofs.Step231
