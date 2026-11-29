import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

namespace Erdos101BalancedTriangles

def anchorColumns (a c d : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![a i, c i, d i] j

def pivotColumns (a c d : Fin 3 → ℝ) (u v w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j => ![c i - u * a i, d i - v * c i, a i - w * d i] j

theorem pivotDeterminant (a c d : Fin 3 → ℝ) (u v w : ℝ) :
    (pivotColumns a c d u v w).det = (1 - u * v * w) * (anchorColumns a c d).det := by
  simp [Matrix.det_fin_three, pivotColumns, anchorColumns]
  ring

/-- With noncollinear anchors the pivot determinant vanishes precisely
when the three side gains multiply to one. -/
theorem pivotDeterminant_eq_zero_iff (a c d : Fin 3 → ℝ) (u v w : ℝ)
    (hn : (anchorColumns a c d).det ≠ 0) :
    (pivotColumns a c d u v w).det = 0 ↔ u * v * w = 1 := by
  rw [pivotDeterminant, mul_eq_zero]
  constructor
  · intro h
    linarith only [h.resolve_right hn]
  · intro h
    exact Or.inl (sub_eq_zero.mpr h.symm)

/-- Once the two endpoint heights have been fixed, a shadow triangle
is balanced precisely when its sides give the same height at the third mark. -/
theorem sameHeight_iff_balance (hc hd u v w : ℝ)
    (hcn : hc ≠ 0) (hu : u ≠ 0) (hw : w ≠ 0)
    (h : v = hd / hc) :
    hc / u = hd / w ↔ u * v = w := by
  rw [h, div_eq_div_iff hu hw, ← mul_div_assoc, div_eq_iff hcn]
  constructor <;> intro heq <;> linarith only [heq]

end Erdos101BalancedTriangles

#print axioms Erdos101BalancedTriangles.pivotDeterminant
#print axioms Erdos101BalancedTriangles.pivotDeterminant_eq_zero_iff
#print axioms Erdos101BalancedTriangles.sameHeight_iff_balance
