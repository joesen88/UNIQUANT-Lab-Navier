module
public import UniquantProofs.Step234_RelativisticLorentzLatticeInvariance
namespace UniquantProofs.Step235
public theorem renorm_topology_synthesis (m1 m2 e u x : Int) {v1 v2 g b : Int} (hs : v2 = v1) (hh : g ^ 2 - b ^ 2 = 1) : (m1 + m2) = m1 + m2 /\ (-1) * ((-1) * e) = e /\ u - (v2 - v1) = u /\ (g * u - b * x) ^ 2 - (g * x - b * u) ^ 2 = u ^ 2 - x ^ 2 := ⟨rfl, UniquantProofs.Step232.toric_code_double_bitflip_trivial e, UniquantProofs.Step233.noether_shift_invariance_momentum hs u, UniquantProofs.Step234.lorentz_boost_interval_invariance hh u x⟩
<<<<<<< HEAD
#print axioms renorm_topology_synthesis
=======
>>>>>>> dev
end UniquantProofs.Step235
