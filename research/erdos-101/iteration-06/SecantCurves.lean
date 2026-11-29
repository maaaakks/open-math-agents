import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-! The two monic parabolas used for the central-secant counterexample. -/

namespace Erdos101SecantCurves

open MvPolynomial

noncomputable def parabola (k : ℝ) : MvPolynomial (Fin 2) ℝ :=
  X 1 - C k * X 0 ^ 2

theorem parabola_irreducible (k : ℝ) : Irreducible (parabola k) := by
  unfold parabola
  rw [sub_eq_add_neg, ← one_mul (X (1 : Fin 2) : MvPolynomial (Fin 2) ℝ)]
  apply irreducible_mul_X_add
  · exact one_ne_zero
  · simp
  · rw [vars_neg]
    intro h
    have hu := vars_mul (C k) (X (0 : Fin 2) ^ 2) h
    simp only [Finset.mem_union, vars_C, Finset.notMem_empty, false_or] at hu
    have hv := vars_pow (X (0 : Fin 2) : MvPolynomial (Fin 2) ℝ) 2 hu
    simp [vars_X] at hv
  · exact isRelPrime_one_left

theorem parabola_totalDegree (k : ℝ) (hk : k ≠ 0) : (parabola k).totalDegree = 2 := by
  have hnonzero : (X (0 : Fin 2) ^ 2 : MvPolynomial (Fin 2) ℝ) ≠ 0 :=
    pow_ne_zero _ (X_ne_zero _)
  have hRight : (-(C k * X 0 ^ 2) : MvPolynomial (Fin 2) ℝ).totalDegree = 2 := by
    rw [totalDegree_neg, totalDegree_mul_of_isDomain (C_ne_zero.mpr hk) hnonzero,
      totalDegree_C, totalDegree_X_pow]
  unfold parabola
  rw [sub_eq_add_neg, totalDegree_add_eq_right_of_totalDegree_lt, hRight]
  rw [hRight, totalDegree_X]
  decide

theorem parabola_eval (k : ℝ) (p : Fin 2 → ℝ) :
    eval p (parabola k) = p 1 - k * p 0 ^ 2 := by
  simp [parabola]

theorem parabolas_not_associated : ¬ Associated (parabola 1) (parabola (1 / 2)) := by
  rintro ⟨unit, hu⟩
  have he : eval (fun _ => (1 : ℝ)) (parabola (1 / 2)) = 0 := by
    rw [← hu, map_mul, parabola_eval]
    norm_num
  rw [parabola_eval] at he
  norm_num at he

end Erdos101SecantCurves

#print axioms Erdos101SecantCurves.parabola_irreducible
#print axioms Erdos101SecantCurves.parabola_totalDegree
#print axioms Erdos101SecantCurves.parabolas_not_associated
