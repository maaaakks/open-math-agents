import Mathlib

namespace Erdos101SinglePivot

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

theorem find_scaled_vertex (q c t u v : V) (s k j α β : ℝ) (hα : α ≠ 0)
    (independent : ∀ x y : ℝ, x • u + y • v = 0 → x = 0 ∧ y = 0)
    (hc : c = q + s • u) (ht : t = q + k • v)
    (hcross : t = c + j • (α • u + β • v)) :
    t = q + s • ((-β / α) • v) := by
  have equation : (s + j * α) • u + (j * β - k) • v = 0 := calc
    _ = c + j • (α • u + β • v) - t := by rw [hc, ht]; module
    _ = 0 := by rw [← hcross, sub_self]
  have coefficients := independent _ _ equation
  have hk : k = s * (-β / α) := by
    rw [← mul_div_assoc]
    apply (eq_div_iff hα).2
    linear_combination β * coefficients.1 - α * coefficients.2
  rw [ht, hk, mul_smul]

theorem affine_concurrence_parameter (q source image : V) (s : ℝ)
    (h : image = q + s • source) : q = image - s • source := by
  rw [h, add_sub_cancel_right]

end Erdos101SinglePivot

#print axioms Erdos101SinglePivot.find_scaled_vertex
#print axioms Erdos101SinglePivot.affine_concurrence_parameter
