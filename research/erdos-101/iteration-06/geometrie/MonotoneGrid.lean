import Mathlib.Data.Fin.Rev
import Mathlib.Tactic

/-! Cell traversal for two signed branches of a fractional-linear graph. -/

namespace Erdos101MonotoneGrid

open Finset
open scoped Classical

/-- A chain of cell indices maps injectively to the sum of its indices. -/
theorem chain_card_le {m n : ℕ} (cells : Finset (Fin m × Fin n))
    (chain : ∀ a ∈ cells, ∀ b ∈ cells,
      (a.1 ≤ b.1 ∧ a.2 ≤ b.2) ∨ (b.1 ≤ a.1 ∧ b.2 ≤ a.2)) :
    cells.card ≤ m + n - 1 := by
  classical
  let index := fun a : Fin m × Fin n => a.1.val + a.2.val
  have injective_on : Set.InjOn index (cells : Set (Fin m × Fin n)) := by
    intro a ha b hb hsum
    obtain h | h := chain a ha b hb
    all_goals
      have h₁ : a.1.val = b.1.val := by
        dsimp [index] at hsum
        have hx := h.1
        have hy := h.2
        change _ ≤ _ at hx hy
        omega
      have h₂ : a.2.val = b.2.val := by dsimp [index] at hsum; omega
      exact Prod.ext (Fin.ext h₁) (Fin.ext h₂)
  rw [← card_image_of_injOn injective_on]
  calc
    (cells.image index).card ≤ (range (m + n - 1)).card := by
      apply card_le_card
      intro t ht
      obtain ⟨a, _, rfl⟩ := mem_image.mp ht
      rw [mem_range]
      have hx := a.1.isLt
      have hy := a.2.isLt
      dsimp [index]
      omega
    _ = m + n - 1 := card_range _

theorem monotone_cells_le {m n : ℕ} (S : Finset ℝ) (X : ℝ → Fin m) (Y : ℝ → Fin n)
    (hX : MonotoneOn X (S : Set ℝ)) (hY : MonotoneOn Y (S : Set ℝ)) :
    (S.image fun x => (X x, Y x)).card ≤ m + n - 1 := by
  apply chain_card_le
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rcases le_total x y with h | h
  · exact Or.inl ⟨hX hx hy h, hY hx hy h⟩
  · exact Or.inr ⟨hX hy hx h, hY hy hx h⟩

theorem antitone_cells_le {m n : ℕ} (S : Finset ℝ) (X : ℝ → Fin m) (Y : ℝ → Fin n)
    (hX : MonotoneOn X (S : Set ℝ)) (hY : AntitoneOn Y (S : Set ℝ)) :
    (S.image fun x => (X x, Y x)).card ≤ m + n - 1 := by
  let flip : Fin m × Fin n → Fin m × Fin n := fun a => (a.1, a.2.rev)
  have injective_flip : Function.Injective flip := by
    intro a b h
    have h₁ : (flip a).1 = (flip b).1 := congrArg Prod.fst h
    have h₂ : (flip a).2 = (flip b).2 := congrArg Prod.snd h
    change a.2.rev = b.2.rev at h₂
    exact Prod.ext h₁ (by simpa using congrArg Fin.rev h₂)
  rw [← card_image_of_injective _ injective_flip, image_image]
  apply monotone_cells_le S X (fun x => (Y x).rev) hX
  intro x hx y hy hxy
  exact Fin.rev_le_rev.mpr (hY hx hy hxy)

structure FractionalMap where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ

def FractionalMap.denom (f : FractionalMap) (x : ℝ) : ℝ := f.c * x + f.d

noncomputable def FractionalMap.value (f : FractionalMap) (x : ℝ) : ℝ :=
  (f.a * x + f.b) / f.denom x

def FractionalMap.det (f : FractionalMap) : ℝ := f.a * f.d - f.b * f.c

theorem FractionalMap.sub_value (f : FractionalMap) {x y : ℝ}
    (hx : f.denom x ≠ 0) (hy : f.denom y ≠ 0) :
    f.value y - f.value x = f.det * (y - x) / (f.denom y * f.denom x) := by
  unfold FractionalMap.value FractionalMap.det
  field_simp [hx, hy]
  unfold FractionalMap.denom
  ring

theorem FractionalMap.branch_cells_le (f : FractionalMap) {m n : ℕ} (S : Finset ℝ)
    (X : ℝ → Fin m) (Y : ℝ → Fin n) (hX : Monotone X) (hY : Monotone Y)
    (same_sign : ∀ x ∈ S, ∀ y ∈ S, 0 < f.denom y * f.denom x) :
    (S.image fun x => (X x, Y (f.value x))).card ≤ m + n - 1 := by
  rcases le_total 0 f.det with hd | hd
  · apply monotone_cells_le S X (fun x => Y (f.value x)) (hX.monotoneOn _)
    intro x hx y hy hxy
    have hsign := same_sign x hx y hy
    have hne := mul_ne_zero_iff.mp (ne_of_gt hsign)
    have hdiff := f.sub_value hne.2 hne.1
    have hnonneg : 0 ≤ f.value y - f.value x := by
      rw [hdiff]
      exact div_nonneg (mul_nonneg hd (sub_nonneg.mpr hxy)) hsign.le
    exact hY (sub_nonneg.mp hnonneg)
  · apply antitone_cells_le S X (fun x => Y (f.value x)) (hX.monotoneOn _)
    intro x hx y hy hxy
    have hsign := same_sign x hx y hy
    have hne := mul_ne_zero_iff.mp (ne_of_gt hsign)
    have hdiff := f.sub_value hne.2 hne.1
    have hnonpos : f.value y - f.value x ≤ 0 := by
      rw [hdiff]
      exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hd (sub_nonneg.mpr hxy)) hsign.le
    exact hY (sub_nonpos.mp hnonpos)

/-- A fractional-linear graph crosses at most two chains of rectangular cells. -/
theorem FractionalMap.cells_le (f : FractionalMap) {m n : ℕ} (S : Finset ℝ)
    (X : ℝ → Fin m) (Y : ℝ → Fin n) (hX : Monotone X) (hY : Monotone Y)
    (defined : ∀ x ∈ S, f.denom x ≠ 0) :
    (S.image fun x => (X x, Y (f.value x))).card ≤ 2 * (m + n - 1) := by
  classical
  let P := S.filter fun x => 0 < f.denom x
  let N := S.filter fun x => f.denom x < 0
  let cell := fun x => (X x, Y (f.value x))
  have hP : (P.image cell).card ≤ m + n - 1 :=
    f.branch_cells_le P X Y hX hY fun x hx y hy =>
      mul_pos (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hN : (N.image cell).card ≤ m + n - 1 :=
    f.branch_cells_le N X Y hX hY fun x hx y hy =>
      mul_pos_of_neg_of_neg (mem_filter.mp hy).2 (mem_filter.mp hx).2
  have hS : S = P ∪ N := by
    ext x
    simp only [P, N, mem_union, mem_filter]
    constructor
    · intro hx
      rcases lt_or_gt_of_ne (defined x hx) with h | h
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl ⟨hx, h⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  change (S.image cell).card ≤ _
  rw [hS, image_union]
  exact (card_union_le _ _).trans (by omega)

def FractionalMap.graph (f : FractionalMap) : Set (ℝ × ℝ) :=
  {p | f.denom p.1 ≠ 0 ∧ p.2 = f.value p.1}

private theorem quadratic_three_zero {a b c x y z : ℝ} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : a*x^2 + b*x + c = 0) (hy : a*y^2 + b*y + c = 0)
    (hz : a*z^2 + b*z + c = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have pxy : (x-y) * (a*(x+y)+b) = 0 := by linear_combination hx - hy
  have pxz : (x-z) * (a*(x+z)+b) = 0 := by linear_combination hx - hz
  have xy := (mul_eq_zero.mp pxy).resolve_left (sub_ne_zero.mpr hxy)
  have xz := (mul_eq_zero.mp pxz).resolve_left (sub_ne_zero.mpr hxz)
  have pyz : a * (y-z) = 0 := by linear_combination xy - xz
  have ha := (mul_eq_zero.mp pyz).resolve_right (sub_ne_zero.mpr hyz)
  subst a
  simp only [zero_mul, zero_add] at xy hx
  subst b
  exact ⟨rfl, rfl, by simpa using hx⟩

private theorem denominator_nonzero (f g : FractionalMap) (hg : g.det ≠ 0) (x : ℝ)
    (hf : f.denom x ≠ 0)
    (cross : (f.a*x+f.b)*g.denom x = (g.a*x+g.b)*f.denom x) : g.denom x ≠ 0 := by
  intro zero_denom
  rw [zero_denom, mul_zero] at cross
  have zero_num := (mul_eq_zero.mp cross.symm).resolve_right hf
  apply hg
  unfold FractionalMap.det
  unfold FractionalMap.denom at zero_denom
  linear_combination g.a * zero_denom - g.c * zero_num

/-- Three common graph points with distinct abscissas determine the graph. -/
theorem FractionalMap.graph_eq_of_three (f g : FractionalMap) (hf : f.det ≠ 0) (hg : g.det ≠ 0)
    {u v w : ℝ × ℝ} (huv : u.1 ≠ v.1) (huw : u.1 ≠ w.1) (hvw : v.1 ≠ w.1)
    (hu : u ∈ f.graph ∩ g.graph) (hv : v ∈ f.graph ∩ g.graph)
    (hw : w ∈ f.graph ∩ g.graph) : f.graph = g.graph := by
  let a := f.a*g.c - g.a*f.c
  let b := f.a*g.d + f.b*g.c - g.a*f.d - g.b*f.c
  let c := f.b*g.d - g.b*f.d
  have cross_at (x : ℝ) : (f.a*x+f.b)*g.denom x - (g.a*x+g.b)*f.denom x = a*x^2 + b*x + c := by
    dsimp [FractionalMap.denom, a, b, c]
    ring
  have root (p : ℝ × ℝ) (hp : p ∈ f.graph ∩ g.graph) : a*p.1^2 + b*p.1 + c = 0 := by
    obtain ⟨⟨df, vf⟩, ⟨dg, vg⟩⟩ := hp
    have both := vf.symm.trans vg
    unfold FractionalMap.value at both
    rw [← cross_at]
    exact sub_eq_zero.mpr ((div_eq_div_iff df dg).mp both)
  obtain ⟨ha, hb, hc⟩ := quadratic_three_zero huv huw hvw (root u hu) (root v hv) (root w hw)
  have cross (x : ℝ) : (f.a*x+f.b)*g.denom x = (g.a*x+g.b)*f.denom x := by
    apply sub_eq_zero.mp
    rw [cross_at, ha, hb, hc]
    ring
  ext p
  change (f.denom p.1 ≠ 0 ∧ p.2 = f.value p.1) ↔ (g.denom p.1 ≠ 0 ∧ p.2 = g.value p.1)
  constructor
  · rintro ⟨df, vf⟩
    have dg := denominator_nonzero f g hg p.1 df (cross p.1)
    exact ⟨dg, vf.trans ((div_eq_div_iff df dg).mpr (cross p.1))⟩
  · rintro ⟨dg, vg⟩
    have df := denominator_nonzero g f hf p.1 dg (cross p.1).symm
    exact ⟨df, vg.trans ((div_eq_div_iff dg df).mpr (cross p.1).symm)⟩

#print axioms chain_card_le
#print axioms FractionalMap.cells_le
#print axioms FractionalMap.graph_eq_of_three

end Erdos101MonotoneGrid
