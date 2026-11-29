module
public import UniquantProofs.Step380_CondensedMatterGrandCapstone
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace UniquantProofs.Step381
public theorem ns_3d_viscous_energy_dissipation {ux uy uz cx cy cz lx ly lz nu diss : Int} (hconv : ux * cx + uy * cy + uz * cz = 0) (hvisc : ux * lx + uy * ly + uz * lz = -diss) (hnu : 0 < nu) (hdiss : 0 <= diss) : 2 * (ux * (nu * lx - cx) + uy * (nu * ly - cy) + uz * (nu * lz - cz)) <= 0 := by
  have hid : 2 * (ux * (nu * lx - cx) + uy * (nu * ly - cy) + uz * (nu * lz - cz)) = 2 * nu * (ux * lx + uy * ly + uz * lz) - 2 * (ux * cx + uy * cy + uz * cz) := by ring
  rw [hid, hvisc, hconv]
  nlinarith
end UniquantProofs.Step381
