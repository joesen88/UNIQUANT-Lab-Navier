module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.HydroBudgetsAndCFL

theorem hydrostatic_moment_deriv (b m h : ℝ) :
    HasDerivAt (fun s => b * s ^ 2 / 2 + m * s ^ 3 / 3) (b * h + m * h ^ 2) h := by
  have hid : HasDerivAt (fun s : ℝ => s) 1 h := hasDerivAt_id h
  have h2 : HasDerivAt (fun s : ℝ => s ^ 2) (2 * h) h := by
    convert hid.pow 2 using 1; norm_num
  have h3 : HasDerivAt (fun s : ℝ => s ^ 3) (3 * h ^ 2) h := by
    convert hid.pow 3 using 1; norm_num
  convert ((h2.const_mul b).div_const 2).add ((h3.const_mul m).div_const 3) using 1
  ring

theorem trapezoid_hydraulic_depth_bounds (b m h : ℝ) (hb : 0 < b) (hm : 0 ≤ m) (hh : 0 < h) :
    0 < (b * h + m * h ^ 2) / (b + 2 * m * h) ∧
    (b * h + m * h ^ 2) / (b + 2 * m * h) ≤ h := by
  have hden : 0 < b + 2 * m * h := by positivity
  refine ⟨div_pos (by positivity) hden, ?_⟩
  rw [div_le_iff₀ hden]
  nlinarith

theorem cfl_step_positive (dt_cap dx c u : ℝ)
    (hcap : 0 < dt_cap) (hdx : 0 < dx) (hc : 0 < c) :
    0 < min dt_cap (0.3 * dx / (c + 2 * |u|)) := by
  have hden : 0 < c + 2 * |u| := by positivity
  exact lt_min hcap (div_pos (by positivity) hden)

end Uniquant.HydroBudgetsAndCFL
