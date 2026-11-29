import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Module.Prod
import Mathlib.Tactic

namespace Erdos101DoubleLift

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Two height functions that interpolate on each marked line can be added
to the same homogeneous coordinates. -/
theorem two_heights_interpolate (a b c : V)
    (a₁ b₁ c₁ a₂ b₂ c₂ r : ℝ)
    (hpos : c = (1 - r) • a + r • b)
    (h₁ : c₁ = (1 - r) * a₁ + r * b₁)
    (h₂ : c₂ = (1 - r) * a₂ + r * b₂) :
    (c, c₁, c₂) = (1 - r) • (a, a₁, a₂) + r • (b, b₁, b₂) := by
  exact Prod.ext hpos (Prod.ext h₁ h₂)

/-- A common input and output of the normalized affine maps place their
parameters on the straight line (u ↦ (u,u z-x)). -/
theorem common_image_parametrization (x y z : V) (u : ℝ) (hu : u ≠ 0)
    (through : u⁻¹ • (x + y) = z) :
    y = u • z - x := by
  have scaled := congrArg (fun p : V => u • p) through
  rw [smul_smul, mul_inv_cancel₀ hu, one_smul] at scaled
  exact eq_sub_iff_add_eq.mpr (by simpa [add_comm] using scaled)

theorem parameter_on_affine_line (x y z : V) (u : ℝ) (hu : u ≠ 0)
    (through : u⁻¹ • (x + y) = z) :
    (u, y) = ((0 : ℝ), -x) + u • ((1 : ℝ), z) := by
  apply Prod.ext
  · change u = 0 + u * 1
    simp
  · change y = -x + u • z
    rw [common_image_parametrization x y z u hu through, sub_eq_add_neg, add_comm]

end Erdos101DoubleLift

#print axioms Erdos101DoubleLift.two_heights_interpolate
#print axioms Erdos101DoubleLift.common_image_parametrization
#print axioms Erdos101DoubleLift.parameter_on_affine_line
