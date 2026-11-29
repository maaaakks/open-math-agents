import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R3
import SecantEnergy

/-! A global replacement for the false single-center hypothesis of #48071. -/

namespace Erdos101SecantRepair

open EuclideanGeometry MvPolynomial Finset Erdos101SecantEnergy
open scoped Classical BigOperators

/-- The total of the marked secant fibers, over all centers together. -/
def GlobalSecantBound : Prop :=
  ∀ d : ℕ, ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ F G H : MvPolynomial (Fin 2) ℝ,
      Irreducible F → Irreducible G → Irreducible H → ¬ Associated F G →
      2 ≤ F.totalDegree → 2 ≤ G.totalDegree → 2 ≤ H.totalDegree →
      F.totalDegree ≤ d → G.totalDegree ≤ d → H.totalDegree ≤ d →
      ∀ U V W : Finset ℝ², U.card ≤ n → V.card ≤ n → W.card ≤ n →
        Disjoint U V → NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²) →
        (∀ x ∈ U, eval (fun i => x i) F = 0) →
        (∀ y ∈ V, eval (fun i => y i) G = 0) →
        (∀ z ∈ W, eval (fun i => z i) H = 0) →
        ((∑ z ∈ W, (fiber U V z).card : ℕ) : ℝ) ≤ η * (n : ℝ)^2

theorem parent_energy_of_global :
    GlobalSecantBound → OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R3.H2 := by
  intro global d η hη
  obtain ⟨N, hN⟩ := global d (η / 2) (by positivity)
  refine ⟨N, ?_⟩
  intro n hn F G H hF hG hH hFG hdF hdG hdH hFd hGd hHd U V W hU hV hW hdisj hcap onF onG onH
  exact concurrent_le_of_total hU hdisj hcap
    (hN n hn F G H hF hG hH hFG hdF hdG hdH hFd hGd hHd U V W hU hV hW hdisj hcap onF onG onH)

end Erdos101SecantRepair

#print axioms Erdos101SecantRepair.parent_energy_of_global
