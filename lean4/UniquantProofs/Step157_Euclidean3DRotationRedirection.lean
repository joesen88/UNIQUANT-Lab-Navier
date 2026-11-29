/-
Copyright (c) 2026 J. C. Anders. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: J. C. Anders
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

namespace UniquantProofs.Step157

@[expose] public def euclidNormSq3 (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

@[expose] public noncomputable def rotZ (φ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => Real.cos φ * v 0 - Real.sin φ * v 1
  | 1 => Real.sin φ * v 0 + Real.cos φ * v 1
  | 2 => v 2

@[expose] public noncomputable def rotX (ψ : ℝ) (v : Fin 3 → ℝ) : Fin 3 → ℝ
  | 0 => v 0
  | 1 => Real.cos ψ * v 1 - Real.sin ψ * v 2
  | 2 => Real.sin ψ * v 1 + Real.cos ψ * v 2

public theorem rotZ_linear (φ a b : ℝ) (v₁ v₂ : Fin 3 → ℝ) (d : Fin 3) :
    rotZ φ (fun c => a * v₁ c + b * v₂ c) d = a * rotZ φ v₁ d + b * rotZ φ v₂ d := by
  fin_cases d <;> simp only [rotZ] <;> ring

public theorem rotZ_preserves_euclidNormSq (φ : ℝ) (v : Fin 3 → ℝ) :
    euclidNormSq3 (rotZ φ v) = euclidNormSq3 v := by
  unfold euclidNormSq3 rotZ
  have htrig := Real.sin_sq_add_cos_sq φ
  calc
    (Real.cos φ * v 0 - Real.sin φ * v 1) ^ 2 +
        (Real.sin φ * v 0 + Real.cos φ * v 1) ^ 2 + v 2 ^ 2
      = (Real.sin φ ^ 2 + Real.cos φ ^ 2) * (v 0 ^ 2 + v 1 ^ 2) + v 2 ^ 2 := by ring
    _ = 1 * (v 0 ^ 2 + v 1 ^ 2) + v 2 ^ 2 := by rw [htrig]
    _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by ring

public theorem rotX_preserves_euclidNormSq (ψ : ℝ) (v : Fin 3 → ℝ) :
    euclidNormSq3 (rotX ψ v) = euclidNormSq3 v := by
  unfold euclidNormSq3 rotX
  have htrig := Real.sin_sq_add_cos_sq ψ
  calc
    v 0 ^ 2 + (Real.cos ψ * v 1 - Real.sin ψ * v 2) ^ 2 +
        (Real.sin ψ * v 1 + Real.cos ψ * v 2) ^ 2
      = v 0 ^ 2 + (Real.sin ψ ^ 2 + Real.cos ψ ^ 2) * (v 1 ^ 2 + v 2 ^ 2) := by ring
    _ = v 0 ^ 2 + 1 * (v 1 ^ 2 + v 2 ^ 2) := by rw [htrig]
    _ = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by ring

public theorem composite3DRotation_preserves_norm (φ ψ : ℝ) (v : Fin 3 → ℝ) :
    euclidNormSq3 (rotX ψ (rotZ φ v)) = euclidNormSq3 v := by
  rw [rotX_preserves_euclidNormSq, rotZ_preserves_euclidNormSq]

end UniquantProofs.Step157
