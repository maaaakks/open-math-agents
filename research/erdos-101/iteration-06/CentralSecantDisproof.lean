import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3
import RadialGeometry
import SecantCurves

/-!
# Counterexample to the single-center H3 of PR #48071

Two distinct parabolas through the origin support one marked secant
pair per positive ray, with no five marks collinear.
-/

namespace Erdos101CentralSecantResearch

open EuclideanGeometry MvPolynomial Erdos101Radial Erdos101SecantCurves

theorem centralSecantH3_false :
    ¬ OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3_H2_R3.H3 := by
  classical
  intro claimed
  obtain ⟨N, bound⟩ := claimed 2 (1 / 2) (by norm_num)
  let n := N + 1
  let W : Finset ℝ² := {0}
  let F := parabola 1
  let G := parabola (1 / 2)
  have hF : F.totalDegree = 2 := parabola_totalDegree 1 (by norm_num)
  have hG : G.totalDegree = 2 := parabola_totalDegree (1 / 2) (by norm_num)
  have hW : W.card ≤ n := by simp [W, n]
  have cap : NonCollinearFor 5 (((rayU n ∪ rayV n ∪ W : Finset ℝ²)) : Set ℝ²) := by
    simpa [W] using ray_noFive n
  have onF : ∀ x ∈ rayU n, eval (fun i => x i) F = 0 := by
    intro x hx
    rw [show eval (fun i => x i) F = x 1 - 1 * x 0 ^ 2 from parabola_eval 1 _,
      rayU_parabola hx]
    ring
  have onG : ∀ y ∈ rayV n, eval (fun i => y i) G = 0 := by
    intro y hy
    rw [show eval (fun i => y i) G = y 1 - (1 / 2 : ℝ) * y 0 ^ 2 from parabola_eval _ _,
      rayV_parabola hy]
    ring
  have onW : ∀ z ∈ W, eval (fun i => z i) F = 0 := by
    intro z hz
    have hzero : z = 0 := by simpa [W] using hz
    subst z
    simpa [F] using (parabola_eval 1 (fun _ => 0))
  have upper := bound n (by simp [n]) F G F
    (parabola_irreducible _) (parabola_irreducible _) (parabola_irreducible _)
    parabolas_not_associated
    hF.ge hG.ge hF.ge hF.le hG.le hF.le
    (rayU n) (rayV n) W (rayU_card n).le (rayV_card n).le hW
    (ray_disjoint n) cap onF onG onW 0 (by simp [W])
  have lower := ray_pair_count n
  have lowerReal : (n : ℝ) ≤
      (((rayU n ×ˢ rayV n).filter (fun xy =>
        (0 : ℝ²) ≠ xy.1 ∧ 0 ≠ xy.2 ∧ 0 ∈ line[ℝ, xy.1, xy.2])).card : ℝ) := by
    exact_mod_cast lower
  have positive : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by simp [n])
  have squareLower : (n : ℝ) ^ 2 ≤
      (((rayU n ×ˢ rayV n).filter (fun xy =>
        (0 : ℝ²) ≠ xy.1 ∧ 0 ≠ xy.2 ∧ 0 ∈ line[ℝ, xy.1, xy.2])).card : ℝ) ^ 2 := by
    gcongr
  nlinarith [sq_pos_of_pos positive]

end Erdos101CentralSecantResearch

#print axioms Erdos101CentralSecantResearch.centralSecantH3_false
