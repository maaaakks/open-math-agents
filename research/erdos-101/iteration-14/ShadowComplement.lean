import Mathlib

namespace Erdos101ShadowComplement

def blend (position first second : ℝ) : ℝ :=
  (1 - position) * first + position * second

noncomputable def valueOnLine (x₁ y₁ x₂ y₂ x : ℝ) : ℝ :=
  blend ((x - x₁) / (x₂ - x₁)) y₁ y₂

noncomputable def verticalGap (a c d ya yc yd : ℝ) : ℝ :=
  yc - valueOnLine a ya d yd c

theorem complement_gap_identity
    (a c d a' c' d' ya yc yd : ℝ) (hac : a ≠ c) (hcd : c ≠ d)
    (had : a ≠ d) (had' : a' ≠ d') :
    verticalGap a' c' d'
      (valueOnLine c yc d yd a') (valueOnLine a ya d yd c')
      (valueOnLine a ya c yc d') =
      -blend ((c' - a') / (d' - a')) ((d - a') / (d - c))
        ((d' - a) / (c - a)) * verticalGap a c d ya yc yd := by
  unfold verticalGap valueOnLine blend
  field_simp [sub_ne_zero.mpr hac.symm, sub_ne_zero.mpr hcd.symm,
    sub_ne_zero.mpr had.symm, sub_ne_zero.mpr had'.symm]
  ring

theorem complement_gap_expands
    (a c d a' c' d' ya yc yd : ℝ) (hac : a < c) (hcd : c < d)
    (ha'c : a' < c) (hcd' : c < d') (ha'c' : a' < c') (hc'd' : c' < d')
    (hnonzero : verticalGap a c d ya yc yd ≠ 0) :
    |verticalGap a' c' d'
      (valueOnLine c yc d yd a') (valueOnLine a ya d yd c')
      (valueOnLine a ya c yc d')| > |verticalGap a c d ya yc yd| := by
  have hα : 1 < (d - a') / (d - c) := by
    apply (lt_div_iff₀ (sub_pos.mpr hcd)).2
    linarith
  have hβ : 1 < (d' - a) / (c - a) := by
    apply (lt_div_iff₀ (sub_pos.mpr hac)).2
    linarith
  have had' := ha'c'.trans hc'd'
  let t := (c' - a') / (d' - a')
  have htpos : 0 < t := div_pos (sub_pos.mpr ha'c') (sub_pos.mpr had')
  have htlt : t < 1 := (div_lt_iff₀ (sub_pos.mpr had')).2 (by linarith)
  have hblend : 1 < blend t ((d - a') / (d - c)) ((d' - a) / (c - a)) := by
    unfold blend
    nlinarith [mul_pos (sub_pos.mpr htlt) (sub_pos.mpr hα),
      mul_pos htpos (sub_pos.mpr hβ)]
  rw [complement_gap_identity _ _ _ _ _ _ _ _ _ hac.ne hcd.ne (hac.trans hcd).ne had'.ne,
    abs_mul, abs_neg, abs_of_pos (zero_lt_one.trans hblend)]
  exact (lt_mul_iff_one_lt_left (abs_pos.mpr hnonzero)).2 hblend

end Erdos101ShadowComplement

#print axioms Erdos101ShadowComplement.complement_gap_identity
#print axioms Erdos101ShadowComplement.complement_gap_expands
