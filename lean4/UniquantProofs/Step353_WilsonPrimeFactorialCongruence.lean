module
public import UniquantProofs.Step352_ShamirSecretSharingLagrangeLinear
namespace UniquantProofs.Step353
public theorem wilson_prime_7_and_11_cert : ((Nat.factorial 6 : Int) + 1) % 7 = 0 /\ ((Nat.factorial 10 : Int) + 1) % 11 = 0 := by norm_num
end UniquantProofs.Step353
