module
public import UniquantProofs.Step353_WilsonPrimeFactorialCongruence
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step354
public theorem rolling_hash_base_difference (a1 a0 c1 c0 b : Int) : (a1 * b + a0) - (c1 * b + c0) = (a1 - c1) * b + (a0 - c0) := by ring
end UniquantProofs.Step354
