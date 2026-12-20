import Mathlib

/-! Certified trig enclosures, abs-free (every side condition is a rational inequality for norm_num). -/

theorem mul_lb (x y x0 x1 y0 y1 m : ℝ) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h1 : m ≤ x0*y0) (h2 : m ≤ x0*y1) (h3 : m ≤ x1*y0) (h4 : m ≤ x1*y1) : m ≤ x*y := by
  rcases le_total 0 x with hx | hx
  · rcases le_total 0 y0 with hy | hy
    · nlinarith [mul_le_mul_of_nonneg_left hy0 hx, mul_le_mul_of_nonneg_right hx0 hy]
    · nlinarith [mul_le_mul_of_nonneg_left hy0 hx, mul_le_mul_of_nonpos_right hx1 hy]
  · rcases le_total 0 y1 with hy | hy
    · nlinarith [mul_le_mul_of_nonpos_left hy1 hx, mul_le_mul_of_nonneg_right hx0 hy]
    · nlinarith [mul_le_mul_of_nonpos_left hy1 hx, mul_le_mul_of_nonpos_right hx1 hy]

theorem mul_ub (x y x0 x1 y0 y1 m : ℝ) (hx0 : x0 ≤ x) (hx1 : x ≤ x1) (hy0 : y0 ≤ y) (hy1 : y ≤ y1)
    (h1 : x0*y0 ≤ m) (h2 : x0*y1 ≤ m) (h3 : x1*y0 ≤ m) (h4 : x1*y1 ≤ m) : x*y ≤ m := by
  have := mul_lb (-x) y (-x1) (-x0) y0 y1 (-m) (by linarith) (by linarith) hy0 hy1
    (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
  nlinarith

theorem trig_base (y clo chi slo shi : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (h1 : clo ≤ 1 - y^2/2 - y^4*(5/96)) (h2 : 1 - y^2/2 + y^4*(5/96) ≤ chi)
    (h3 : slo ≤ y - y^3/6 - y^4*(5/96)) (h4 : y - y^3/6 + y^4*(5/96) ≤ shi) :
    (clo ≤ Real.cos y ∧ Real.cos y ≤ chi) ∧ (slo ≤ Real.sin y ∧ Real.sin y ≤ shi) := by
  have hy : |y| ≤ 1 := by rw [abs_of_nonneg hy0]; exact hy1
  have hc := abs_le.1 (Real.cos_bound hy)
  have hs := abs_le.1 (Real.sin_bound hy)
  rw [abs_of_nonneg hy0] at hc hs
  exact ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩

theorem trig_dbl (y c0 c1 s0 s1 Q0 Q1 c0' c1' s0' s1' : ℝ)
    (hc : c0 ≤ Real.cos y ∧ Real.cos y ≤ c1) (hs : s0 ≤ Real.sin y ∧ Real.sin y ≤ s1)
    (hQ0 : Q0 ≤ c0*c0 ∧ Q0 ≤ c0*c1 ∧ Q0 ≤ c1*c1 ∨ Q0 ≤ 0)
    (hQa : c0*c0 ≤ Q1) (hQb : c1*c1 ≤ Q1)
    (hc0 : c0' ≤ 2*Q0 - 1) (hc1 : 2*Q1 - 1 ≤ c1')
    (hm1 : s0' ≤ 2*(s0*c0)) (hm2 : s0' ≤ 2*(s0*c1)) (hm3 : s0' ≤ 2*(s1*c0)) (hm4 : s0' ≤ 2*(s1*c1))
    (hn1 : 2*(s0*c0) ≤ s1') (hn2 : 2*(s0*c1) ≤ s1') (hn3 : 2*(s1*c0) ≤ s1') (hn4 : 2*(s1*c1) ≤ s1') :
    (c0' ≤ Real.cos (2*y) ∧ Real.cos (2*y) ≤ c1') ∧ (s0' ≤ Real.sin (2*y) ∧ Real.sin (2*y) ≤ s1') := by
  set c := Real.cos y
  set s := Real.sin y
  have hcc_lo : Q0 ≤ c*c := by
    rcases hQ0 with ⟨h1, h2, h3⟩ | h
    · exact mul_lb c c c0 c1 c0 c1 Q0 hc.1 hc.2 hc.1 hc.2 h1 h2 (by linarith [mul_comm c0 c1]) h3
    · nlinarith [mul_self_nonneg c]
  have hcc_hi : c*c ≤ Q1 := by
    rcases le_total 0 c with h | h
    · rcases le_total 0 c0 with h' | h'
      · nlinarith [hc.1, hc.2]
      · nlinarith [hc.1, hc.2]
    · nlinarith [hc.1, hc.2]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.cos_two_mul]; nlinarith
  · rw [Real.cos_two_mul]; nlinarith
  · rw [Real.sin_two_mul]
    have := mul_lb s c s0 s1 c0 c1 (s0'/2) hs.1 hs.2 hc.1 hc.2 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith
  · rw [Real.sin_two_mul]
    have := mul_ub s c s0 s1 c0 c1 (s1'/2) hs.1 hs.2 hc.1 hc.2 (by linarith) (by linarith) (by linarith) (by linarith)
    linarith

/-- Lipschitz widening: an enclosure at x0 gives one at any x with |x - x0| ≤ δ. -/
theorem trig_shift (x x0 c0 c1 s0 s1 δ : ℝ)
    (hc : c0 ≤ Real.cos x0 ∧ Real.cos x0 ≤ c1) (hs : s0 ≤ Real.sin x0 ∧ Real.sin x0 ≤ s1)
    (hx1 : x0 - δ ≤ x) (hx2 : x ≤ x0 + δ) :
    (c0 - δ ≤ Real.cos x ∧ Real.cos x ≤ c1 + δ) ∧ (s0 - δ ≤ Real.sin x ∧ Real.sin x ≤ s1 + δ) := by
  have hd : |x - x0| ≤ δ := abs_le.2 ⟨by linarith, by linarith⟩
  have h1 := abs_le.1 ((Real.abs_cos_sub_cos_le x x0).trans hd)
  have h2 := abs_le.1 ((Real.abs_sin_sub_sin_le x x0).trans hd)
  exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, ⟨by linarith [h2.1], by linarith [h2.2]⟩⟩

/-- Period reduction: an enclosure at a rational r near x - 2πm gives one at x. -/
theorem trig_reduce (x r c0 c1 s0 s1 δ : ℝ) (m : ℕ)
    (h : (c0 ≤ Real.cos r ∧ Real.cos r ≤ c1) ∧ (s0 ≤ Real.sin r ∧ Real.sin r ≤ s1))
    (hlo : r - δ ≤ x - m * (2 * (3141593/1000000))) (hhi : x - m * (2 * (3141592/1000000)) ≤ r + δ) :
    (c0 - δ ≤ Real.cos x ∧ Real.cos x ≤ c1 + δ) ∧ (s0 - δ ≤ Real.sin x ∧ Real.sin x ≤ s1 + δ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  norm_num at p1 p2
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have a1 : r - δ ≤ x - m * (2 * Real.pi) := by nlinarith
  have a2 : x - m * (2 * Real.pi) ≤ r + δ := by nlinarith
  have hs := trig_shift (x - m * (2 * Real.pi)) r c0 c1 s0 s1 δ h.1 h.2 a1 a2
  rw [Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi] at hs
  exact hs

theorem cs_0 : ((-266429613/500000000) - (3001/1000000000) ≤ Real.cos (23) ∧ Real.cos (23) ≤ (-266365043/500000000) + (3001/1000000000)) ∧ ((-211581903/250000000) - (3001/1000000000) ≤ Real.sin (23) ∧ Real.sin (23) ≤ (-846143379/1000000000) + (3001/1000000000)) := by
  have h0 := trig_base (830089/51200000) (99986857/100000000) (999868579/1000000000) (16211961/1000000000) (1621197/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (830089/51200000) (99986857/100000000) (999868579/1000000000) (16211961/1000000000) (1621197/100000000) (999737157/1000000000) (124967147/125000000) (499737157/500000000) (62467147/62500000) (1620983/50000000) (32419679/1000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/51200000) = (830089/25600000) by norm_num] at h1
  have h2 := trig_dbl (830089/25600000) (499737157/500000000) (62467147/62500000) (1620983/50000000) (32419679/1000000000) (124868613/125000000) (998948981/1000000000) (62368613/62500000) (498948981/500000000) (32402617/500000000) (16201319/250000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/25600000) = (830089/12800000) by norm_num] at h2
  have h3 := trig_dbl (830089/12800000) (62368613/62500000) (498948981/500000000) (32402617/500000000) (16201319/250000000) (199160007/200000000) (995800343/1000000000) (99160007/100000000) (495800343/500000000) (129338001/1000000000) (64669053/500000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/12800000) = (830089/6400000) by norm_num] at h3
  have h4 := trig_dbl (830089/6400000) (99160007/100000000) (495800343/500000000) (129338001/1000000000) (64669053/500000000) (491635349/500000000) (983271921/1000000000) (241635349/250000000) (483271921/500000000) (256503141/1000000000) (25650351/100000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/6400000) = (830089/3200000) by norm_num] at h4
  have h5 := trig_dbl (830089/3200000) (241635349/250000000) (483271921/500000000) (256503141/1000000000) (25650351/100000000) (93420227/100000000) (934206999/1000000000) (43420227/50000000) (434206999/500000000) (495841807/1000000000) (495843777/1000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/3200000) = (830089/1600000) by norm_num] at h5
  have h6 := trig_dbl (830089/1600000) (43420227/50000000) (434206999/500000000) (495841807/1000000000) (495843777/1000000000) (150825289/200000000) (94267859/125000000) (50825289/100000000) (31767859/62500000) (107647819/125000000) (430597677/500000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/1600000) = (830089/800000) by norm_num] at h6
  have h7 := trig_dbl (830089/800000) (50825289/100000000) (31767859/62500000) (107647819/125000000) (430597677/500000000) (258321/1000000) (129177199/500000000) (-241679/500000) (-120822801/250000000) (875397041/1000000000) (875466643/1000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/800000) = (830089/400000) by norm_num] at h7
  have h8 := trig_dbl (830089/400000) (-241679/500000) (-120822801/250000000) (875397041/1000000000) (875466643/1000000000) (233570387/1000000000) (233634957/1000000000) (-266429613/500000000) (-266365043/500000000) (-211581903/250000000) (-846143379/1000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(830089/400000) = (830089/200000) by norm_num] at h8
  exact trig_reduce (23) (830089/200000) (-266429613/500000000) (-266365043/500000000) (-211581903/250000000) (-846143379/1000000000) (3001/1000000000) 3 h8 (by norm_num) (by norm_num)

#print axioms cs_0
