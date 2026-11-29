import FormalConjecturesForMathlib.Geometry.«2d»
import Mathlib.Tactic

/-! Two positive parabolas with one radial secant for each parameter. -/

namespace Erdos101Radial

open scoped EuclideanGeometry Finset Classical
open EuclideanGeometry

noncomputable def ray (t : ℝ) : ℝ² := WithLp.toLp 2 ![t, t ^ 2]

noncomputable def radialParameter {n : ℕ} (i : Fin n) : ℝ := (i.val : ℝ) + 1

noncomputable def rayU (n : ℕ) : Finset ℝ² :=
  Finset.univ.image fun i : Fin n => ray (radialParameter i)

noncomputable def rayV (n : ℕ) : Finset ℝ² :=
  Finset.univ.image fun i : Fin n => (2 : ℝ) • ray (radialParameter i)

@[simp] lemma ray_x (t : ℝ) : ray t 0 = t := rfl

@[simp] lemma ray_y (t : ℝ) : ray t 1 = t ^ 2 := rfl

private lemma parameter_pos {n : ℕ} (i : Fin n) : 0 < radialParameter i := by
  unfold radialParameter
  positivity

private lemma parameter_injective (n : ℕ) : Function.Injective (@radialParameter n) := by
  intro i j h
  apply Fin.ext
  unfold radialParameter at h
  exact_mod_cast add_right_cancel h

private lemma ray_injective : Function.Injective ray := by
  intro t u h
  exact congrArg (fun p : ℝ² => p 0) h

private lemma double_ray_injective : Function.Injective (fun t => (2 : ℝ) • ray t) := by
  intro t u h
  have hx := congrArg (fun p : ℝ² => p 0) h
  simp only [PiLp.smul_apply, ray_x, smul_eq_mul] at hx
  linarith

lemma rayU_card (n : ℕ) : (rayU n).card = n := by
  change (Finset.univ.image (ray ∘ @radialParameter n)).card = n
  rw [Finset.card_image_of_injective _ (ray_injective.comp (parameter_injective n))]
  simp

lemma rayV_card (n : ℕ) : (rayV n).card = n := by
  change (Finset.univ.image ((fun t => (2 : ℝ) • ray t) ∘ @radialParameter n)).card = n
  rw [Finset.card_image_of_injective _ (double_ray_injective.comp (parameter_injective n))]
  simp

lemma rayU_parabola {n : ℕ} {p : ℝ²} (hp : p ∈ rayU n) : p 1 = (p 0) ^ 2 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  simp

lemma rayV_parabola {n : ℕ} {p : ℝ²} (hp : p ∈ rayV n) : p 1 = (p 0) ^ 2 / 2 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  simp only [PiLp.smul_apply, ray_x, ray_y, smul_eq_mul]
  ring

lemma rayU_pos {n : ℕ} {p : ℝ²} (hp : p ∈ rayU n) : 0 < p 0 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  exact parameter_pos i

lemma rayV_pos {n : ℕ} {p : ℝ²} (hp : p ∈ rayV n) : 0 < p 0 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hp
  simp only [PiLp.smul_apply, ray_x, smul_eq_mul]
  exact mul_pos (by norm_num) (parameter_pos i)

lemma ray_disjoint (n : ℕ) : Disjoint (rayU n) (rayV n) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  have hpos := rayU_pos hp
  have hU := rayU_parabola hp
  have hV := rayV_parabola hq
  nlinarith [sq_pos_of_pos hpos]

private lemma collinear_det {S : Set ℝ²} (h : Collinear ℝ S) {p q r : ℝ²}
    (hp : p ∈ S) (hq : q ∈ S) (hr : r ∈ S) :
    (q 0 - p 0) * (r 1 - p 1) = (q 1 - p 1) * (r 0 - p 0) := by
  obtain ⟨v, hv⟩ := (collinear_iff_of_mem hp).mp h
  obtain ⟨a, ha⟩ := hv q hq
  obtain ⟨b, hb⟩ := hv r hr
  rw [ha, hb]
  simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

private lemma parabola_x_inj {k : ℝ} {p q : ℝ²}
    (hp : p 1 = k * (p 0) ^ 2) (hq : q 1 = k * (q 0) ^ 2) (hx : p 0 = q 0) : p = q := by
  ext i
  fin_cases i
  · exact hx
  · change p 1 = q 1
    rw [hp, hq, hx]

private lemma collinear_parabola_at_most_two {S A : Set ℝ²} {k : ℝ}
    (hk : k ≠ 0) (hCol : Collinear ℝ S) (hAS : A ⊆ S) (hFin : A.Finite)
    (h : ∀ p ∈ A, p 1 = k * (p 0) ^ 2) : A.ncard ≤ 2 := by
  by_contra! hlarge
  obtain ⟨p, q, r, hp, hq, hr, hpq, hpr, hqr⟩ := (Set.two_lt_ncard_iff hFin).mp hlarge
  have hpq' : q 0 - p 0 ≠ 0 := sub_ne_zero.mpr fun e => hpq (parabola_x_inj (h p hp) (h q hq) e.symm)
  have hpr' : r 0 - p 0 ≠ 0 := sub_ne_zero.mpr fun e => hpr (parabola_x_inj (h p hp) (h r hr) e.symm)
  have hqr' : r 0 - q 0 ≠ 0 := sub_ne_zero.mpr fun e => hqr (parabola_x_inj (h q hq) (h r hr) e.symm)
  have hd := collinear_det hCol (hAS hp) (hAS hq) (hAS hr)
  rw [h p hp, h q hq, h r hr] at hd
  have hz : k * (q 0 - p 0) * (r 0 - p 0) * (r 0 - q 0) = 0 := by linear_combination hd
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hk hpq') hpr') hqr') hz

private lemma collinear_parabola_through_zero_at_most_one {S A : Set ℝ²} {k : ℝ}
    (hk : k ≠ 0) (hCol : Collinear ℝ S) (hZero : 0 ∈ S) (hAS : A ⊆ S)
    (hFin : A.Finite) (h : ∀ p ∈ A, p 1 = k * (p 0) ^ 2)
    (hpos : ∀ p ∈ A, 0 < p 0) : A.ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff hFin]
  intro p q hp hq
  have hd := collinear_det hCol hZero (hAS hp) (hAS hq)
  simp only [PiLp.zero_apply, sub_zero, h p hp, h q hq] at hd
  have hz : k * p 0 * q 0 * (q 0 - p 0) = 0 := by linear_combination hd
  have hne := mul_ne_zero (mul_ne_zero hk (hpos p hp).ne') (hpos q hq).ne'
  exact parabola_x_inj (h p hp) (h q hq) (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left hne)).symm

theorem ray_noFive (n : ℕ) :
    NonCollinearFor 5 ((↑(rayU n) : Set ℝ²) ∪ ↑(rayV n) ∪ {0}) := by
  intro S hS hFin hcard hCol
  let A := S ∩ (↑(rayU n) : Set ℝ²)
  let B := S ∩ (↑(rayV n) : Set ℝ²)
  have hA : A ⊆ S := Set.inter_subset_left
  have hB : B ⊆ S := Set.inter_subset_left
  have hAfin := hFin.subset hA
  have hBfin := hFin.subset hB
  have hU : ∀ p ∈ A, p 1 = 1 * (p 0) ^ 2 := by
    intro p hp
    simpa using rayU_parabola hp.2
  have hV : ∀ p ∈ B, p 1 = (1 / 2 : ℝ) * (p 0) ^ 2 := by
    intro p hp
    rw [rayV_parabola hp.2]
    ring
  have hAB : S ⊆ A ∪ B ∪ {0} := by
    intro p hp
    rcases hS hp with (hu | hv) | hz
    · exact Or.inl (Or.inl ⟨hp, hu⟩)
    · exact Or.inl (Or.inr ⟨hp, hv⟩)
    · exact Or.inr hz
  have hABfin : (A ∪ B).Finite := hAfin.union hBfin
  have hsum := Set.ncard_union_le A B
  by_cases hZero : (0 : ℝ²) ∈ S
  · have hAcard := collinear_parabola_through_zero_at_most_one one_ne_zero hCol hZero hA hAfin hU
      (fun _ hp => rayU_pos hp.2)
    have hBcard := collinear_parabola_through_zero_at_most_one (by norm_num) hCol hZero hB hBfin hV
      (fun _ hp => rayV_pos hp.2)
    have hle := Set.ncard_le_ncard hAB (hABfin.union (Set.finite_singleton 0))
    have hunion := Set.ncard_union_le (A ∪ B) ({0} : Set ℝ²)
    rw [Set.ncard_singleton] at hunion
    omega
  · have hAcard := collinear_parabola_at_most_two one_ne_zero hCol hA hAfin hU
    have hBcard := collinear_parabola_at_most_two (by norm_num) hCol hB hBfin hV
    have hSub : S ⊆ A ∪ B := by
      intro p hp
      rcases hAB hp with hp' | hz
      · exact hp'
      · exact (hZero ((Set.mem_singleton_iff.mp hz) ▸ hp)).elim
    have hle := Set.ncard_le_ncard hSub hABfin
    omega

lemma radial_mem_line (t : ℝ) : (0 : ℝ²) ∈ line[ℝ, ray t, (2 : ℝ) • ray t] := by
  refine mem_affineSpan_pair_iff_exists_lineMap_eq.mpr ⟨-1, ?_⟩
  rw [AffineMap.lineMap_apply_module]
  module

theorem ray_pair_count (n : ℕ) :
    n ≤ ((rayU n ×ˢ rayV n).filter
      (fun xy => (0 : ℝ²) ≠ xy.1 ∧ 0 ≠ xy.2 ∧ 0 ∈ line[ℝ, xy.1, xy.2])).card := by
  classical
  let f (i : Fin n) := (ray (radialParameter i), (2 : ℝ) • ray (radialParameter i))
  have hf : Function.Injective f := by
    intro i j h
    exact parameter_injective n (ray_injective (congrArg Prod.fst h))
  let M : Finset (ℝ² × ℝ²) := Finset.univ.image f
  have hcard : M.card = n := by
    change (Finset.univ.image f).card = n
    rw [Finset.card_image_of_injective _ hf]
    simp
  calc
    n = M.card := hcard.symm
    _ ≤ _ := by
      apply Finset.card_le_card
      intro xy hxy
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hxy
      have hu : (f i).1 ∈ rayU n := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have hv : (f i).2 ∈ rayV n := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
      have huz : (0 : ℝ²) ≠ (f i).1 := by
        intro h
        have hpos := rayU_pos hu
        rw [← h] at hpos
        simp at hpos
      have hvz : (0 : ℝ²) ≠ (f i).2 := by
        intro h
        have hpos := rayV_pos hv
        rw [← h] at hpos
        simp at hpos
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, huz, hvz, radial_mem_line _⟩

#print axioms Erdos101Radial.ray_noFive
#print axioms Erdos101Radial.ray_pair_count

end Erdos101Radial
