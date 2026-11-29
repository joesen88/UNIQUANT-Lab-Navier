module
public import UniquantProofs.Step396_JensenQuadraticConvexityGap
import Mathlib.Tactic.Linarith
namespace UniquantProofs.Step397
public theorem chebyshev_tail_deviation_bound {kSq sigmaSq devSq : Int} (hk : 0 < kSq) (hs : 0 < sigmaSq) (htail : kSq * sigmaSq <= devSq) : 0 < devSq := by nlinarith
end UniquantProofs.Step397
