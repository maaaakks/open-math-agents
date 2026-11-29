import OMAReductions.R_oeis_a398768_R1_H1_R1

theorem OMA.solution : OMA.R_oeis_a398768_R1_H1_R1.H1 := by
  intro k hk hdigits _ hlength hdiv
  have sum_mod_length (digits : List ℕ)
      (hodd : ∀ d ∈ digits, Nat.ModEq 2 d 1) :
      Nat.ModEq 2 digits.sum digits.length := by
    induction digits with
    | nil => exact Nat.ModEq.refl 0
    | cons d ds ih =>
      have hd := hodd d (List.mem_cons_self)
      have hds := ih fun e he => hodd e (List.mem_cons_of_mem d he)
      simpa [List.sum_cons, List.length_cons, Nat.add_comm] using hd.add hds
  have hsum := sum_mod_length (Nat.digits 10 k) (by
    intro d hd
    rcases hdigits d hd with rfl | rfl | rfl | rfl <;> decide)
  have hsumEven : Even (Nat.digits 10 k).sum := by
    exact Nat.even_iff.mpr (Eq.trans hsum (Nat.even_iff.mp hlength))
  have hkEven := even_iff_two_dvd.mpr ((hsumEven.mul_left (Nat.digits 10 k).prod).two_dvd.trans hdiv)
  exact Nat.zero_ne_one ((Nat.even_iff.mp hkEven).symm.trans hk)
