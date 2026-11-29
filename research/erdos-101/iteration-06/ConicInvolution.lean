import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-! Algebra of the involution induced by secants through a point on a conic. -/

namespace Erdos101ConicResearch

noncomputable def centerMatrix (a b c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![b, -c; a, -b]

theorem conic_secant_determinant (a b c x y : ℝ) :
    (y * c - y ^ 2 * b) - x * (c - y ^ 2 * a) + x ^ 2 * (b - y * a) =
      (y - x) * (a * x * y - b * (x + y) + c) := by
  ring

theorem conic_secant_relation (a b c x y : ℝ) (hne : x ≠ y)
    (aligned : (y * c - y ^ 2 * b) - x * (c - y ^ 2 * a) + x ^ 2 * (b - y * a) = 0) :
    (a * x - b) * y = b * x - c := by
  rw [conic_secant_determinant] at aligned
  have hz := (mul_eq_zero.mp aligned).resolve_left (sub_ne_zero.mpr hne.symm)
  linear_combination hz

theorem centerMatrix_sq (a b c : ℝ) :
    centerMatrix a b c * centerMatrix a b c =
      (b ^ 2 - a * c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [centerMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem trace_product (M : Matrix (Fin 2) (Fin 2) ℝ) (a b c : ℝ) :
    (M * centerMatrix a b c).trace =
      M 0 1 * a + (M 0 0 - M 1 1) * b - M 1 0 * c := by
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, centerMatrix]
  ring

theorem trace_family_nonzero (M : Matrix (Fin 2) (Fin 2) ℝ)
    (nonscalar : M 0 1 ≠ 0 ∨ M 1 0 ≠ 0 ∨ M 0 0 ≠ M 1 1) :
    ¬ ∀ a b c : ℝ, (M * centerMatrix a b c).trace = 0 := by
  intro vanished
  rcases nonscalar with h | h | h
  · exact h (by simpa [trace_product] using vanished 1 0 0)
  · exact h (by simpa [trace_product] using vanished 0 0 1)
  · exact h (sub_eq_zero.mp (by simpa [trace_product] using vanished 0 1 0))

end Erdos101ConicResearch

#print axioms Erdos101ConicResearch.conic_secant_relation
#print axioms Erdos101ConicResearch.centerMatrix_sq
#print axioms Erdos101ConicResearch.trace_family_nonzero
