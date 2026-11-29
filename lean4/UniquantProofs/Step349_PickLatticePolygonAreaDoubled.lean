module
public import UniquantProofs.Step348_ChebyshevDoubleAnglePolynomial
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step349
public theorem pick_lattice_polygon_gluing (i1 b1 i2 b2 c : Int) : (2 * i1 + b1 - 2) + (2 * i2 + b2 - 2) = 2 * (i1 + i2 + c) + (b1 + b2 - 2 * c - 2) - 2 := by ring
end UniquantProofs.Step349
