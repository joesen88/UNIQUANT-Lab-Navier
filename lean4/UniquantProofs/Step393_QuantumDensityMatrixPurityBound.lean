module
public import UniquantProofs.Step392_GraphLaplacianSpectralPositivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step393
public theorem density_matrix_purity_ceiling {p00 p11 cRe cIm : Int} (hpos : cRe ^ 2 + cIm ^ 2 <= p00 * p11) : p00 ^ 2 + 2 * (cRe ^ 2 + cIm ^ 2) + p11 ^ 2 <= (p00 + p11) ^ 2 := by nlinarith
end UniquantProofs.Step393
