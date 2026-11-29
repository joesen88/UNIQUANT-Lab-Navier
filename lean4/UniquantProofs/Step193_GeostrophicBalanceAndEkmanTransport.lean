/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step192_CoriolisGeophysicalOrthogonality
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step193

public theorem geostrophic_isobar_parallel_flow
    {f u v g_dH_dx g_dH_dy : Int}
    (hf : f != 0)
    (hu : f * u = -g_dH_dy) (hv : f * v = g_dH_dx) :
    u * g_dH_dx + v * g_dH_dy = 0 := by
  have hmul : f * (u * g_dH_dx + v * g_dH_dy) = 0 := by
    calc f * (u * g_dH_dx + v * g_dH_dy)
        = (f * u) * g_dH_dx + (f * v) * g_dH_dy := by ring
      _ = (-g_dH_dy) * g_dH_dx + g_dH_dx * g_dH_dy := by rw [hu, hv]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left (bne_iff_ne.mp hf)

public theorem ekman_transport_orthogonal_to_wind
    {f U_ek V_ek tau_x tau_y : Int}
    (hf : f != 0)
    (hU : f * U_ek = tau_y) (hV : f * V_ek = -tau_x) :
    tau_x * U_ek + tau_y * V_ek = 0 := by
  have hmul : f * (tau_x * U_ek + tau_y * V_ek) = 0 := by
    calc f * (tau_x * U_ek + tau_y * V_ek)
        = tau_x * (f * U_ek) + tau_y * (f * V_ek) := by ring
      _ = tau_x * tau_y + tau_y * (-tau_x) := by rw [hU, hV]
      _ = 0 := by ring
  exact (mul_eq_zero.mp hmul).resolve_left (bne_iff_ne.mp hf)

end UniquantProofs.Step193
