import FormalConjectures.ErdosProblems.«101»
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! The global incidence count controls the energy of concurrent secants. -/

namespace Erdos101SecantEnergy

open EuclideanGeometry Finset
open scoped Classical BigOperators

/-- Two secants counted by the energy can be placed in the square of the fiber of
some center. A uniform linear fiber bound then suffices for the energy estimate. -/
theorem card_le_mul_sum_fibers {α β : Type*} (Z : Finset α) (fiber : α → Finset β)
    (Q : Finset (β × β)) (K : ℕ) (max_fiber : ∀ z ∈ Z, (fiber z).card ≤ K)
    (witness : ∀ q ∈ Q, ∃ z ∈ Z, q.1 ∈ fiber z ∧ q.2 ∈ fiber z) :
    Q.card ≤ K * ∑ z ∈ Z, (fiber z).card := by
  classical
  calc
    Q.card ≤ (Z.biUnion fun z => (fiber z) ×ˢ (fiber z)).card :=
      card_le_card fun q hq => by
        obtain ⟨z, hz, h1, h2⟩ := witness q hq
        exact mem_biUnion.mpr ⟨z, hz, mem_product.mpr ⟨h1, h2⟩⟩
    _ ≤ ∑ z ∈ Z, ((fiber z) ×ˢ (fiber z)).card := card_biUnion_le
    _ ≤ ∑ z ∈ Z, K * (fiber z).card := by
      apply sum_le_sum
      intro z hz
      rw [card_product]
      exact Nat.mul_le_mul_right _ (max_fiber z hz)
    _ = K * ∑ z ∈ Z, (fiber z).card := (mul_sum ..).symm

noncomputable def fiber (U V : Finset ℝ²) (z : ℝ²) : Finset (ℝ² × ℝ²) :=
  (U ×ˢ V).filter fun p => z ≠ p.1 ∧ z ≠ p.2 ∧ z ∈ line[ℝ, p.1, p.2]

noncomputable def concurrent (U V W : Finset ℝ²) :
    Finset ((ℝ² × ℝ²) × (ℝ² × ℝ²)) :=
  ((U ×ˢ U) ×ˢ (V ×ˢ V)).filter fun q =>
    q.1.1 ≠ q.1.2 ∧ q.2.1 ≠ q.2.2 ∧
    line[ℝ, q.1.1, q.2.1] ≠ line[ℝ, q.1.2, q.2.2] ∧
    ∃ z ∈ W, z ≠ q.1.1 ∧ z ≠ q.2.1 ∧ z ≠ q.1.2 ∧ z ≠ q.2.2 ∧
      z ∈ line[ℝ, q.1.1, q.2.1] ∧ z ∈ line[ℝ, q.1.2, q.2.2]

theorem card_le_four_of_on_line {S A : Finset ℝ²} {x z : ℝ²} (hsub : A ⊆ S)
    (hcap : NonCollinearFor 5 (S : Set ℝ²))
    (hline : ∀ p ∈ A, p ∈ line[ℝ, x, z]) : A.card ≤ 4 := by
  by_contra! large
  obtain ⟨B, hBA, hcard⟩ := Finset.exists_subset_card_eq (show 5 ≤ A.card by omega)
  apply hcap (B : Set ℝ²) (fun p hp => hsub (hBA hp)) B.finite_toSet
    (by simpa using hcard)
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨x, z -ᵥ x, fun p hp => ?_⟩
  obtain ⟨s, hs⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp (hline p (hBA hp))
  exact ⟨s, by simpa [AffineMap.lineMap_apply] using hs.symm⟩

theorem fiber_card_le {U V W : Finset ℝ²} {z : ℝ²} (hz : z ∈ W)
    (hd : Disjoint U V) (hcap : NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)) :
    (fiber U V z).card ≤ 2 * U.card := by
  classical
  let F (x : ℝ²) := V.filter fun y => z ≠ x ∧ z ≠ y ∧ z ∈ line[ℝ, x, y]
  have sub : fiber U V z ⊆ U.biUnion (fun x => (F x).image fun y => (x, y)) := by
    intro p hp
    obtain ⟨hprod, h⟩ := mem_filter.mp hp
    obtain ⟨hx, hy⟩ := mem_product.mp hprod
    exact mem_biUnion.mpr ⟨p.1, hx, mem_image.mpr ⟨p.2, mem_filter.mpr ⟨hy, h⟩, rfl⟩⟩
  have small (x : ℝ²) (hx : x ∈ U) : (F x).card ≤ 2 := by
    by_cases hzx : z = x
    · subst z
      simp [F]
    have hnotx : x ∉ F x := fun hh => disjoint_left.mp hd hx (mem_filter.mp hh).1
    have hnotz : z ∉ F x := fun hh => (mem_filter.mp hh).2.2.1 rfl
    have hnotins : x ∉ insert z (F x) := by simp [Ne.symm hzx, hnotx]
    have hbound : (insert x (insert z (F x))).card ≤ 4 := by
      refine card_le_four_of_on_line (x := x) (z := z) ?_ hcap ?_
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_union_left W (mem_union_left V hx)
        rcases mem_insert.mp hp with rfl | hp
        · exact mem_union_right (U ∪ V) hz
        · exact mem_union_left W (mem_union_right U (mem_filter.mp hp).1)
      · intro p hp
        rcases mem_insert.mp hp with rfl | hp
        · exact left_mem_affineSpan_pair ℝ _ _
        rcases mem_insert.mp hp with rfl | hp
        · exact right_mem_affineSpan_pair ℝ _ _
        obtain ⟨_, _, hzline⟩ := (mem_filter.mp hp).2
        have heq := affineSpan_pair_eq_of_mem_of_mem_of_ne
          (left_mem_affineSpan_pair ℝ x p) hzline (Ne.symm hzx)
        rw [heq]
        exact right_mem_affineSpan_pair ℝ _ _
    rw [card_insert_of_notMem hnotins, card_insert_of_notMem hnotz] at hbound
    omega
  calc
    (fiber U V z).card ≤ (U.biUnion (fun x => (F x).image fun y => (x, y))).card :=
      card_le_card sub
    _ ≤ ∑ x ∈ U, ((F x).image fun y => (x, y)).card := card_biUnion_le
    _ ≤ ∑ _x ∈ U, 2 := sum_le_sum fun x hx => card_image_le.trans (small x hx)
    _ = 2 * U.card := by simp [Nat.mul_comm]

private def regroup {α β : Type*} : ((α × α) × (β × β)) ↪ ((α × β) × (α × β)) where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  inj' := by
    rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ ⟨⟨e, f⟩, ⟨g, h⟩⟩ heq
    simp only [Prod.mk.injEq] at heq ⊢
    tauto

/-- The ordered concurrent tuples in the reduction are bounded by twice the
size of the first endpoint set times the total marked secant count. -/
theorem concurrent_card_le {U V W : Finset ℝ²} (hd : Disjoint U V)
    (hcap : NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²)) :
    (concurrent U V W).card ≤ 2 * U.card * ∑ z ∈ W, (fiber U V z).card := by
  classical
  rw [← (card_map (s := concurrent U V W) (f := regroup))]
  apply card_le_mul_sum_fibers W (fiber U V) _ (2 * U.card)
    (fun z hz => fiber_card_le hz hd hcap)
  intro q hq
  obtain ⟨p, hp, rfl⟩ := mem_map.mp hq
  obtain ⟨hprod, _, _, _, z, hz, hzx, hzy, hzx', hzy', hL, hL'⟩ := mem_filter.mp hp
  obtain ⟨hu, hv⟩ := mem_product.mp hprod
  obtain ⟨hx, hx'⟩ := mem_product.mp hu
  obtain ⟨hy, hy'⟩ := mem_product.mp hv
  exact ⟨z, hz, mem_filter.mpr ⟨mem_product.mpr ⟨hx, hy⟩, hzx, hzy, hL⟩,
    mem_filter.mpr ⟨mem_product.mpr ⟨hx', hy'⟩, hzx', hzy', hL'⟩⟩

theorem concurrent_le_of_total {U V W : Finset ℝ²} {n : ℕ} {η : ℝ}
    (hU : U.card ≤ n) (hd : Disjoint U V)
    (hcap : NonCollinearFor 5 ((U ∪ V ∪ W : Finset ℝ²) : Set ℝ²))
    (htotal : ((∑ z ∈ W, (fiber U V z).card : ℕ) : ℝ) ≤ (η / 2) * (n : ℝ)^2) :
    ((concurrent U V W).card : ℝ) ≤ η * (n : ℝ)^3 := by
  let M : ℝ := ((∑ z ∈ W, (fiber U V z).card : ℕ) : ℝ)
  have hM : 0 ≤ M := Nat.cast_nonneg _
  have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hUn : (U.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hU
  calc
    ((concurrent U V W).card : ℝ) ≤ 2 * (U.card : ℝ) * M := by
      dsimp [M]
      exact_mod_cast concurrent_card_le hd hcap
    _ ≤ 2 * (n : ℝ) * M :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hUn (by norm_num)) hM
    _ ≤ 2 * (n : ℝ) * ((η / 2) * (n : ℝ)^2) :=
      mul_le_mul_of_nonneg_left htotal (mul_nonneg (by norm_num) hn)
    _ = η * (n : ℝ)^3 := by ring

#print axioms concurrent_card_le
#print axioms concurrent_le_of_total

end Erdos101SecantEnergy
