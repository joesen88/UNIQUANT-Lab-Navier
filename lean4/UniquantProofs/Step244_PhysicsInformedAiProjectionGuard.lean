module
public import UniquantProofs.Step243_EpidemicSirCompartmentConservation
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step244
public theorem pinn_exact_mass_projection (z1 z2 mExact : Int) : z1 + (z2 + (mExact - (z1 + z2))) = mExact := by ring
end UniquantProofs.Step244
