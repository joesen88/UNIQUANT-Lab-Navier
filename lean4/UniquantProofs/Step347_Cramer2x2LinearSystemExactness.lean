module
public import UniquantProofs.Step346_FibonacciGoldenRatioCassiniIdentity
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step347
public theorem cramer_2x2_exact_identity (a b c d e f : Int) : a * (e * d - b * f) + b * (a * f - e * c) = e * (a * d - b * c) := by ring
end UniquantProofs.Step347
