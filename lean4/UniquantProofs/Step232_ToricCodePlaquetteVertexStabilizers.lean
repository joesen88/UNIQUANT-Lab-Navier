module
public import UniquantProofs.Step231_KadanoffWilsonBlockSpinRenormalization
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step232
<<<<<<< HEAD
public theorem toric_code_vertex_plaquette_commutation (s1 s2 p1 p2 : Int) : (s1 * s2) * (p1 * p2) = (p1 * p2) * (s1 * s2) := by ring
=======
>>>>>>> dev
public theorem toric_code_double_bitflip_trivial (e : Int) : (-1) * ((-1) * e) = e := by ring
end UniquantProofs.Step232
