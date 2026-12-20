
theorem zeta_ne_zero_low (s : ℂ) (h1 : 1/2 ≤ s.re) (h2 : s.re < 1) (h3 : |s.im| ≤ 1/2) :
    riemannZeta s ≠ 0 := by
  have hs1 : s ≠ 1 := by rintro rfl; simp at h2
  have h0 : 0 < s.re := by linarith
  by_cases hs : s.re ≤ 5/8
  · exact zeta_ne_zero_N2 s h0 hs1 (CN2_of_abs _ _ (strip1 s.re |s.im| h1 hs (abs_nonneg _) h3))
  · push_neg at hs
    apply zeta_ne_zero_parabola s (by linarith) h2
    have : s.im^2 ≤ 1/4 := by
      have := sq_abs s.im
      nlinarith [abs_nonneg s.im]
    linarith

end EM

#print axioms EM.zeta_ne_zero_low
