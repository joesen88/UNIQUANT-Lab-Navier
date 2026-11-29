module
public import UniquantProofs.Step399_Uniquant400StepGrandSynthesis
namespace UniquantProofs.Step400
public theorem quadricentennial_uniquant_grand_capstone {ja jb jc kSq sigmaSq devSq a b c d x1 x2 x3 x4 : Int} (hk : 0 < kSq) (hs : 0 < sigmaSq) (htail : kSq * sigmaSq <= devSq) : 0 <= 3 * (ja ^ 2 + jb ^ 2 + jc ^ 2) - (ja + jb + jc) ^ 2 /\ 0 < devSq /\ (a * x1 - b * x2 - c * x3 - d * x4) ^ 2 + (a * x2 + b * x1 + c * x4 - d * x3) ^ 2 + (a * x3 - b * x4 + c * x1 + d * x2) ^ 2 + (a * x4 + b * x3 - c * x2 + d * x1) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2) * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2 + x4 ^ 2) := ⟨UniquantProofs.Step396.jensen_3pt_quadratic_gap ja jb jc, UniquantProofs.Step397.chebyshev_tail_deviation_bound hk hs htail, UniquantProofs.Step398.so4_quaternion_rotation_norm a b c d x1 x2 x3 x4⟩
#print axioms quadricentennial_uniquant_grand_capstone
end UniquantProofs.Step400
