module

public import Mathlib.Tactic

@[expose] public section

set_option linter.style.header false
namespace Uniquant.SO3Geometry

/-- 3D-Vektor-Struktur für orthogonale Transformationen -/
structure Vec3 where
  x : ℝ
  y : ℝ
  z : ℝ

def dot3 (u v : Vec3) : ℝ := u.x * v.x + u.y * v.y + u.z * v.z

/-- **3D-Rotation um die z-Achse um beliebigen Winkel θ** -/
noncomputable def rotZ (θ : ℝ) (v : Vec3) : Vec3 :=
  ⟨Real.cos θ * v.x - Real.sin θ * v.y,
   Real.sin θ * v.x + Real.cos θ * v.y,
   v.z⟩

/-- **Skalarprodukt-Invarianz unter 3D-Rotationen (`⟨R u, R v⟩ = ⟨u, v⟩`)** -/
theorem rotZ_preserves_dot (θ : ℝ) (u v : Vec3) :
    dot3 (rotZ θ u) (rotZ θ v) = dot3 u v := by
  unfold dot3 rotZ
  have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  calc
    (Real.cos θ * u.x - Real.sin θ * u.y) * (Real.cos θ * v.x - Real.sin θ * v.y) +
      (Real.sin θ * u.x + Real.cos θ * u.y) * (Real.sin θ * v.x + Real.cos θ * v.y) + u.z * v.z
      = (Real.sin θ ^ 2 + Real.cos θ ^ 2) * (u.x * v.x + u.y * v.y) + u.z * v.z := by ring
    _ = 1 * (u.x * v.x + u.y * v.y) + u.z * v.z := by rw [hsc]
    _ = u.x * v.x + u.y * v.y + u.z * v.z := by ring

/-- **3D-Normerhaltung unter Rotation (`‖R v‖² = ‖v‖²`)** -/
theorem rotZ_preserves_norm_sq (θ : ℝ) (v : Vec3) :
    dot3 (rotZ θ v) (rotZ θ v) = dot3 v v :=
  rotZ_preserves_dot θ v v

/-- **Gruppen-Additivität der 3D-Rotationen (`R(θ₁) (R(θ₂) v) = R(θ₁ + θ₂) v`)** -/
theorem rotZ_add (θ₁ θ₂ : ℝ) (v : Vec3) :
    rotZ θ₁ (rotZ θ₂ v) = rotZ (θ₁ + θ₂) v := by
  unfold rotZ
  rw [Real.cos_add, Real.sin_add]
  congr 1 <;> ring

end Uniquant.SO3Geometry
