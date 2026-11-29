import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic

/-!
# A counting bound for incidences in cells

Every `k`-element subset of the marks in a cell lies on at most one
curve. A curve with fewer than `k` marks contributes only its visit.
-/

namespace Erdos101GridResearch

open Finset
open scoped BigOperators

variable {P C I : Type*} [DecidableEq P]

def hits (points : Finset P) (incident : P → C → Prop) [DecidableRel incident]
    (c : C) : Finset P := points.filter fun p => incident p c

private lemma degree_le_visit_and_choose (s k : ℕ) (hk : 0 < k) :
    s ≤ (if 0 < s then k - 1 else 0) + k * s.choose k := by
  by_cases hs : k ≤ s
  · have hChoose : 1 ≤ (s - 1).choose (k - 1) :=
      Nat.choose_pos (by omega)
    have hproduct : s.choose k * k = s * (s - 1).choose (k - 1) := by
      simpa only [Nat.choose_one_right] using
        (Nat.choose_mul (n := s) (k := k) (s := 1) (by omega : 1 ≤ k))
    have hle := Nat.mul_le_mul_left s hChoose
    rw [Nat.mul_one, ← hproduct, Nat.mul_comm] at hle
    exact hle.trans (Nat.le_add_left _ _)
  · by_cases hz : 0 < s
    · simp only [if_pos hz]
      omega
    · have hzero : s = 0 := by omega
      simp [hzero]

theorem cell_incidence_bound (points : Finset P) (curves : Finset C)
    (incident : P → C → Prop) [DecidableRel incident] (k : ℕ) (hk : 0 < k)
    (unique : ∀ c ∈ curves, ∀ d ∈ curves, ∀ a : Finset P,
      a.card = k → a ⊆ hits points incident c → a ⊆ hits points incident d → c = d) :
    ∑ c ∈ curves, (hits points incident c).card ≤
      (k - 1) * (curves.filter (fun c => 0 < (hits points incident c).card)).card +
        k * points.card.choose k := by
  classical
  let blocks := fun c => (hits points incident c).powersetCard k
  have hdisjoint : (curves : Set C).PairwiseDisjoint blocks := by
    intro c hc d hd hcd
    refine Finset.disjoint_left.mpr ?_
    intro a ha hb
    obtain ⟨hca, hcard⟩ := mem_powersetCard.mp ha
    have hda := (mem_powersetCard.mp hb).1
    exact hcd (unique c hc d hd a hcard hca hda)
  have hsub : curves.biUnion blocks ⊆ points.powersetCard k := by
    intro a ha
    obtain ⟨c, _, hc⟩ := mem_biUnion.mp ha
    obtain ⟨hcap, hcard⟩ := mem_powersetCard.mp hc
    exact mem_powersetCard.mpr ⟨hcap.trans (filter_subset _ _), hcard⟩
  have high : ∑ c ∈ curves, (hits points incident c).card.choose k ≤ points.card.choose k := by
    have h := card_le_card hsub
    rw [card_biUnion hdisjoint, card_powersetCard] at h
    simpa only [blocks, card_powersetCard] using h
  have low :
      ∑ c ∈ curves, (if 0 < (hits points incident c).card then k - 1 else 0) =
        (k - 1) * (curves.filter (fun c => 0 < (hits points incident c).card)).card := by
    rw [← sum_filter]
    simp [Nat.mul_comm]
  calc
    _ ≤ ∑ c ∈ curves, ((if 0 < (hits points incident c).card then k - 1 else 0) +
          k * (hits points incident c).card.choose k) :=
      sum_le_sum fun c _ => degree_le_visit_and_choose _ k hk
    _ = _ + k * (∑ c ∈ curves, (hits points incident c).card.choose k) := by
      rw [sum_add_distrib, ← mul_sum, low]
    _ ≤ _ := Nat.add_le_add_left (Nat.mul_le_mul_left _ high) _

theorem grid_incidence_bound (cells : Finset I) (points : I → Finset P) (curves : Finset C)
    (incident : P → C → Prop) [DecidableRel incident] (k maxPoints maxVisits : ℕ)
    (hk : 0 < k) (hmax : ∀ i ∈ cells, (points i).card ≤ maxPoints)
    (visits : ∑ i ∈ cells, (curves.filter (fun c => 0 < (hits (points i) incident c).card)).card
      ≤ maxVisits)
    (unique : ∀ i ∈ cells, ∀ c ∈ curves, ∀ d ∈ curves, ∀ a : Finset P,
      a.card = k → a ⊆ hits (points i) incident c → a ⊆ hits (points i) incident d → c = d) :
    ∑ i ∈ cells, ∑ c ∈ curves, (hits (points i) incident c).card ≤
      (k - 1) * maxVisits + cells.card * (k * maxPoints ^ k) := by
  classical
  have perCell (i : I) (hi : i ∈ cells) :
      ∑ c ∈ curves, (hits (points i) incident c).card ≤
        (k - 1) * (curves.filter (fun c => 0 < (hits (points i) incident c).card)).card +
          k * maxPoints ^ k := by
    apply (cell_incidence_bound (points i) curves incident k hk (unique i hi)).trans
    exact Nat.add_le_add_left (Nat.mul_le_mul_left _ ((Nat.choose_le_pow _ _).trans
      (Nat.pow_le_pow_left (hmax i hi) k))) _
  calc
    _ ≤ ∑ i ∈ cells, ((k - 1) *
        (curves.filter (fun c => 0 < (hits (points i) incident c).card)).card +
        k * maxPoints ^ k) := sum_le_sum perCell
    _ = (k - 1) * (∑ i ∈ cells,
        (curves.filter (fun c => 0 < (hits (points i) incident c).card)).card) +
        cells.card * (k * maxPoints ^ k) := by
      rw [sum_add_distrib, ← mul_sum]
      simp
    _ ≤ _ := Nat.add_le_add_right (Nat.mul_le_mul_left _ visits) _

end Erdos101GridResearch

#print axioms Erdos101GridResearch.grid_incidence_bound
