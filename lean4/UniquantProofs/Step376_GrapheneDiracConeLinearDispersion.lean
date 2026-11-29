module
public import UniquantProofs.Step375_PhononsMeissnerSpintronicsCapstone
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step376
public theorem graphene_dirac_cone_energy_sq (vF kx ky : Int) : (vF * kx) ^ 2 + (vF * ky) ^ 2 = vF ^ 2 * (kx ^ 2 + ky ^ 2) := by ring
end UniquantProofs.Step376
