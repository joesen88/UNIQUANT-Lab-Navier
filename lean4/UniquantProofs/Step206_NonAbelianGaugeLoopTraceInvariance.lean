/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import UniquantProofs.Step205_DiscreteLatticeGaugePlaquetteAndMassGap
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step206

public def matTrace2 (a11 _a12 _a21 a22 : Int) : Int := a11 + a22

public theorem nonabelian_trace_cyclic_invariance
    (a11 a12 a21 a22 b11 b12 b21 b22 : Int) :
    matTrace2 (a11 * b11 + a12 * b21) (a11 * b12 + a12 * b22)
      (a21 * b11 + a22 * b21) (a21 * b12 + a22 * b22) =
    matTrace2 (b11 * a11 + b12 * a21) (b11 * a12 + b12 * a22)
      (b21 * a11 + b22 * a21) (b21 * a12 + b22 * a22) := by
  unfold matTrace2; ring

public theorem nonabelian_gauge_similarity_trace_invariance
    (g11 g12 g21 g22 h11 h12 h21 h22 u11 u12 u21 u22 : Int)
    (hinv11 : h11 * g11 + h12 * g21 = 1) (hinv12 : h11 * g12 + h12 * g22 = 0)
    (hinv21 : h21 * g11 + h22 * g21 = 0) (hinv22 : h21 * g12 + h22 * g22 = 1) :
    matTrace2
      ((g11 * u11 + g12 * u21) * h11 + (g11 * u12 + g12 * u22) * h21) 0 0
      ((g21 * u11 + g22 * u21) * h12 + (g21 * u12 + g22 * u22) * h22) =
    matTrace2 u11 u12 u21 u22 := by
  unfold matTrace2
  calc (g11 * u11 + g12 * u21) * h11 + (g11 * u12 + g12 * u22) * h21 +
       ((g21 * u11 + g22 * u21) * h12 + (g21 * u12 + g22 * u22) * h22)
      = u11 * (h11 * g11 + h12 * g21) + u12 * (h21 * g11 + h22 * g21) +
        u21 * (h11 * g12 + h12 * g22) + u22 * (h21 * g12 + h22 * g22) := by ring
    _ = u11 * 1 + u12 * 0 + u21 * 0 + u22 * 1 := by rw [hinv11, hinv21, hinv12, hinv22]
    _ = u11 + u22 := by ring

end UniquantProofs.Step206
