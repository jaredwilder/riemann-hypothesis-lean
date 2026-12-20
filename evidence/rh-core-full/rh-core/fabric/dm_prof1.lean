import Mathlib
open Complex
namespace EM
theorem zeta_ne_zero_of_main_gt (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (h : ‖s‖ * (N:ℝ) ^ (-s.re) / s.re <
      ‖∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s + (N : ℂ) ^ (1 - s) / (s - 1)‖) :
    riemannZeta s ≠ 0 := by sorry

/-! ## DMSL rh_boxes: generic N-term Euler–Maclaurin box machinery (oracle/dmsl/rh_boxes.py) -/

noncomputable def rr (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.cos (t * Real.log n)
noncomputable def ii (n : ℕ) (σ t : ℝ) : ℝ := (n:ℝ)^(-σ) * Real.sin (t * Real.log n)
noncomputable def SR (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, rr (k+1) σ t
noncomputable def SI (N : ℕ) (σ t : ℝ) : ℝ := ∑ k ∈ Finset.range N, ii (k+1) σ t
noncomputable def PRe (N : ℕ) (σ t : ℝ) : ℝ := (σ-1) * SR N σ t + t * SI N σ t + (N:ℝ) * rr N σ t
noncomputable def PIm (N : ℕ) (σ t : ℝ) : ℝ := t * SR N σ t - (σ-1) * SI N σ t - (N:ℝ) * ii N σ t
def critN (N : ℕ) (σ t : ℝ) : Prop :=
  (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 < σ^2*(PRe N σ t^2 + PIm N σ t^2)
def ZC (σ t : ℝ) : Prop := ∃ N : ℕ, 1 ≤ N ∧ critN N σ t

theorem ncpow_eq (n : ℕ) (hn : 0 < n) (s : ℂ) :
    ((n:ℂ))^(-s) = ⟨rr n s.re s.im, -ii n s.re s.im⟩ := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hne : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hne]
  have hre : (Complex.log (n:ℂ)).re = Real.log n := by
    rw [Complex.log_re]; simp
  have him : (Complex.log (n:ℂ)).im = 0 := by
    rw [Complex.log_im]; simpa using Complex.arg_ofReal_of_nonneg hn'.le
  unfold rr ii
  rw [Real.rpow_def_of_pos hn']
  apply Complex.ext
  · simp [Complex.exp_re, hre, him, mul_comm]
  · simp [Complex.exp_im, hre, him, mul_comm]

theorem term_re (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).re = rr (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

theorem term_im (k : ℕ) (s : ℂ) : (1 / ((k:ℂ) + 1) ^ s).im = -ii (k+1) s.re s.im := by
  have e : ((k:ℂ) + 1) = (((k+1:ℕ)):ℂ) := by push_cast; ring
  rw [e, one_div, ← Complex.cpow_neg, ncpow_eq (k+1) (by omega) s]

theorem zeta_ne_zero_crit (N : ℕ) (hN : 1 ≤ N) (s : ℂ) (h0 : 0 < s.re) (h1 : s ≠ 1)
    (hC : critN N s.re s.im) : riemannZeta s ≠ 0 := by
  apply zeta_ne_zero_of_main_gt N hN s h0 h1
  have hu : s - 1 ≠ 0 := sub_ne_zero.2 h1
  have hN0 : 0 < N := by omega
  have hNe : (N:ℂ) ≠ 0 := by exact_mod_cast hN0.ne'
  set S : ℂ := ∑ n ∈ Finset.range N, 1 / ((n : ℂ) + 1) ^ s with hS
  set P : ℂ := (s-1) * S + (N:ℂ) * (N:ℂ)^(-s) with hP
  have hX : S + (N : ℂ) ^ (1 - s) / (s - 1) = P / (s-1) := by
    rw [hP, Complex.cpow_sub _ _ hNe, Complex.cpow_one, Complex.cpow_neg]
    field_simp
  have hSre : S.re = SR N s.re s.im := by
    rw [hS, Complex.re_sum]; unfold SR; exact Finset.sum_congr rfl (fun k _ => term_re k s)
  have hSim : S.im = -SI N s.re s.im := by
    rw [hS, Complex.im_sum]; unfold SI; rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun k _ => term_im k s)
  have hw := ncpow_eq N hN0 s
  have hPre : P.re = PRe N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PRe; ring
  have hPim : P.im = PIm N s.re s.im := by
    rw [hP, hw]
    simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.natCast_re, Complex.natCast_im, hSre, hSim]
    unfold PIm; ring
  rw [hX, norm_div]
  have hun : 0 < ‖s - 1‖ := norm_pos_iff.2 hu
  rw [div_lt_div_iff₀ h0 hun]
  apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
  have hQ : ‖P‖^2 = PRe N s.re s.im ^2 + PIm N s.re s.im ^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hPre, hPim]; ring
  have hs2 : ‖s‖^2 = s.re^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hu2 : ‖s - 1‖^2 = (s.re-1)^2 + s.im^2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp; ring
  have : (‖s‖ * (N:ℝ) ^ (-s.re) * ‖s - 1‖)^2
      = (s.re^2 + s.im^2) * ((s.re-1)^2 + s.im^2) * ((N:ℝ)^(-s.re))^2 := by
    rw [mul_pow, mul_pow, hs2, hu2]; ring
  rw [this, mul_pow, hQ]
  unfold critN at hC
  linarith

theorem rr_neg (n : ℕ) (σ t : ℝ) : rr n σ (-t) = rr n σ t := by
  unfold rr; rw [neg_mul, Real.cos_neg]
theorem ii_neg (n : ℕ) (σ t : ℝ) : ii n σ (-t) = -ii n σ t := by
  unfold ii; rw [neg_mul, Real.sin_neg]; ring
theorem SR_neg (N : ℕ) (σ t : ℝ) : SR N σ (-t) = SR N σ t := by
  unfold SR; exact Finset.sum_congr rfl (fun k _ => rr_neg _ _ _)
theorem SI_neg (N : ℕ) (σ t : ℝ) : SI N σ (-t) = -SI N σ t := by
  unfold SI; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl (fun k _ => ii_neg _ _ _)
theorem crit_neg {N : ℕ} {σ t : ℝ} (h : critN N σ t) : critN N σ (-t) := by
  unfold critN PRe PIm at *
  rw [SR_neg, SI_neg, rr_neg, ii_neg]
  exact lt_of_eq_of_lt (by ring) (lt_of_lt_of_eq h (by ring))

theorem zeta_of_ZC (s : ℂ) (h0 : 0 < s.re) (h1 : s.re < 1) (h : ZC s.re |s.im|) :
    riemannZeta s ≠ 0 := by
  obtain ⟨N, hN, hC⟩ := h
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  apply zeta_ne_zero_crit N hN s h0 hs1
  rcases abs_cases s.im with ⟨he, _⟩ | ⟨he, _⟩
  · rw [he] at hC; exact hC
  · rw [he] at hC; have := crit_neg hC; rwa [neg_neg] at this

theorem iadd (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a + c ∧ b + d ≤ hi) : lo ≤ x + y ∧ x + y ≤ hi :=
  ⟨by linarith [hx.1, hy.1, h.1], by linarith [hx.2, hy.2, h.2]⟩
theorem isub (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a - d ∧ b - c ≤ hi) : lo ≤ x - y ∧ x - y ≤ hi :=
  ⟨by linarith [hx.1, hy.2, h.1], by linarith [hx.2, hy.1, h.2]⟩
theorem icmul (lo hi c : ℝ) (hc : 0 ≤ c) {x a b : ℝ} (hx : a ≤ x ∧ x ≤ b)
    (h : lo ≤ c * a ∧ c * b ≤ hi) : lo ≤ c * x ∧ c * x ≤ hi :=
  ⟨le_trans h.1 (mul_le_mul_of_nonneg_left hx.1 hc), le_trans (mul_le_mul_of_nonneg_left hx.2 hc) h.2⟩
theorem imul_nn (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : 0 ≤ a ∧ 0 ≤ c ∧ lo ≤ a * c ∧ b * d ≤ hi) : lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  constructor
  · exact le_trans h2 (mul_le_mul hx.1 hy.1 h1 (by linarith [hx.1]))
  · exact le_trans (mul_le_mul hx.2 hy.2 (by linarith [hy.1]) (by linarith [hx.1, hx.2])) h3
theorem imul (lo hi : ℝ) {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d)
    (h : lo ≤ a*c ∧ lo ≤ a*d ∧ lo ≤ b*c ∧ lo ≤ b*d ∧ a*c ≤ hi ∧ a*d ≤ hi ∧ b*c ≤ hi ∧ b*d ≤ hi) :
    lo ≤ x * y ∧ x * y ≤ hi := by
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨hy1, hy2⟩ := hy
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8⟩ := h
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : a*y ≤ x*y := mul_le_mul_of_nonneg_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy1 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy2 ha; linarith
    · have e1 : b*y ≤ x*y := mul_le_mul_of_nonpos_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy1 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy2 hb; linarith
  · rcases le_total 0 y with hy0 | hy0
    · have e1 : x*y ≤ b*y := mul_le_mul_of_nonneg_right hx2 hy0
      rcases le_total 0 b with hb | hb
      · have := mul_le_mul_of_nonneg_left hy2 hb; linarith
      · have := mul_le_mul_of_nonpos_left hy1 hb; linarith
    · have e1 : x*y ≤ a*y := mul_le_mul_of_nonpos_right hx1 hy0
      rcases le_total 0 a with ha | ha
      · have := mul_le_mul_of_nonneg_left hy2 ha; linarith
      · have := mul_le_mul_of_nonpos_left hy1 ha; linarith

theorem SR_one (σ t : ℝ) : SR 1 σ t = 1 := by simp [SR, rr]
theorem SI_one (σ t : ℝ) : SI 1 σ t = 0 := by simp [SI, ii]
theorem SR_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SR n σ t ∧ SR n σ t ≤ hi1)
    (hr : lo2 ≤ rr (n+1) σ t ∧ rr (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SR (n+1) σ t ∧ SR (n+1) σ t ≤ hi := by
  have e : SR (n+1) σ t = SR n σ t + rr (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc
theorem SI_step (n : ℕ) {σ t lo1 hi1 lo2 hi2 lo hi : ℝ} (h : lo1 ≤ SI n σ t ∧ SI n σ t ≤ hi1)
    (hr : lo2 ≤ ii (n+1) σ t ∧ ii (n+1) σ t ≤ hi2) (hc : lo ≤ lo1 + lo2 ∧ hi1 + hi2 ≤ hi) :
    lo ≤ SI (n+1) σ t ∧ SI (n+1) σ t ≤ hi := by
  have e : SI (n+1) σ t = SI n σ t + ii (n+1) σ t := Finset.sum_range_succ _ _
  rw [e]; exact iadd lo hi h hr hc

theorem rpow_encl (n : ℕ) (hn : 1 ≤ n) (σ a b : ℝ) (ka kb m : ℕ) (q0 q1 : ℝ) (hm : 0 < m)
    (ha : a = (ka:ℝ)/m) (hb : b = (kb:ℝ)/m) (hq0 : 0 ≤ q0) (hq1 : 0 ≤ q1)
    (h0 : q0^m * (n:ℝ)^kb ≤ 1) (h1 : 1 ≤ q1^m * (n:ℝ)^ka) (hσ1 : a ≤ σ) (hσ2 : σ ≤ b) :
    q0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ q1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hm0 : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have key : ∀ k : ℕ, ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
    intro k
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg hn0.le, Real.rpow_natCast]; simp
  have hpk : ∀ k : ℕ, (0:ℝ) < (n:ℝ)^k := fun k => by positivity
  have lo : q0 ≤ (n:ℝ)^(-((kb:ℝ)/m)) := by
    have hp : 0 ≤ (n:ℝ)^(-((kb:ℝ)/m)) := by positivity
    by_contra hc
    have hc' : (n:ℝ)^(-((kb:ℝ)/m)) < q0 := not_le.1 hc
    have := pow_lt_pow_left₀ hc' hp (Nat.pos_iff_ne_zero.1 hm)
    rw [key] at this
    have h3 : q0^m ≤ 1 / (n:ℝ)^kb := by rw [le_div_iff₀ (hpk kb)]; exact h0
    linarith
  have hi : (n:ℝ)^(-((ka:ℝ)/m)) ≤ q1 := by
    by_contra hc
    have hc' : q1 < (n:ℝ)^(-((ka:ℝ)/m)) := not_le.1 hc
    have := pow_lt_pow_left₀ hc' hq1 (Nat.pos_iff_ne_zero.1 hm)
    rw [key] at this
    have h3 : 1 / (n:ℝ)^ka ≤ q1^m := by rw [div_le_iff₀ (hpk ka)]; linarith
    linarith
  constructor
  · refine le_trans lo ?_
    apply Real.rpow_le_rpow_of_exponent_le hn1; rw [← hb]; linarith
  · refine le_trans ?_ hi
    apply Real.rpow_le_rpow_of_exponent_le hn1; rw [← ha]; linarith

theorem log_next (k : ℕ) (hk : 1 ≤ k) (K : ℕ) (lo hi lo' hi' : ℝ)
    (h1 : lo ≤ Real.log (k:ℝ)) (h2 : Real.log (k:ℝ) ≤ hi)
    (h3 : lo' ≤ lo + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      - (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)))
    (h4 : hi + (∑ i ∈ Finset.range K, (1/((k:ℝ)+1))^(i+1)/((i:ℝ)+1))
      + (1/((k:ℝ)+1))^(K+1)/(1 - 1/((k:ℝ)+1)) ≤ hi') :
    lo' ≤ Real.log ((k+1:ℕ):ℝ) ∧ Real.log ((k+1:ℕ):ℝ) ≤ hi' := by
  have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (k:ℝ) + 1 ≠ 0 := by positivity
  set x : ℝ := 1/((k:ℝ)+1) with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by rw [hx, div_lt_one (by linarith)]; linarith
  have hb := Real.abs_log_sub_add_sum_range_le (show |x| < 1 by rw [abs_of_pos hx0]; exact hx1) K
  rw [abs_of_pos hx0] at hb
  have hl : Real.log (1 - x) = Real.log (k:ℝ) - Real.log ((k+1:ℕ):ℝ) := by
    have e : 1 - x = (k:ℝ) / ((k+1:ℕ):ℝ) := by
      rw [hx]; push_cast; field_simp <;> ring
    have hkp : (0:ℝ) < ((k+1:ℕ):ℝ) := by push_cast; linarith
    rw [e, Real.log_div (ne_of_gt (by linarith)) hkp.ne']
  rw [hl] at hb
  have := abs_le.1 hb
  constructor <;> linarith [this.1, this.2]

noncomputable def Cp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j) / ((2*j).factorial : ℝ)
noncomputable def Sp (p : ℝ) : ℝ := ∑ j ∈ Finset.range 20, (-1:ℝ)^j * p^(2*j+1) / ((2*j+1).factorial : ℝ)

theorem sum_even_odd (f : ℕ → ℂ) (n : ℕ) :
    ∑ m ∈ Finset.range (2*n), f m = ∑ j ∈ Finset.range n, (f (2*j) + f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1) = 2*n+1+1 by ring, Finset.sum_range_succ, Finset.sum_range_succ, ih,
      Finset.sum_range_succ]; ring

theorem pI_pow_even (p : ℝ) (j : ℕ) : ((p:ℂ)*Complex.I)^(2*j) = (((-1:ℝ)^j * p^(2*j) : ℝ) : ℂ) := by
  rw [pow_mul, mul_pow, Complex.I_sq]; push_cast; ring

theorem cs_taylor (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 20) :
    |Real.cos p - Cp p| ≤ p^40 / (Nat.factorial 40) * 2 ∧
    |Real.sin p - Sp p| ≤ p^40 / (Nat.factorial 40) * 2 := by
  have hn : ‖(p:ℂ)*Complex.I‖ = p := by
    rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_of_nonneg hp0]
  have hb := Complex.exp_bound' (x := (p:ℂ) * Complex.I) (n := 40) (by rw [hn]; norm_num; linarith)
  rw [hn] at hb
  have hs : ∑ m ∈ Finset.range 40, ((p:ℂ)*Complex.I)^m / (m.factorial : ℂ)
      = ((Cp p : ℝ) : ℂ) + ((Sp p : ℝ) : ℂ) * Complex.I := by
    rw [show (40:ℕ) = 2*20 from rfl, sum_even_odd]
    unfold Cp Sp
    push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ, pI_pow_even]
    push_cast
    ring
  have he : Complex.exp ((p:ℂ)*Complex.I) = ((Real.cos p : ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [hs, he] at hb
  have hre : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).re
      = Real.cos p - Cp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (((Real.cos p:ℝ):ℂ) + ((Real.sin p:ℝ):ℂ) * Complex.I - (((Cp p:ℝ):ℂ) + ((Sp p:ℝ):ℂ)*Complex.I)).im
      = Real.sin p - Sp p := by simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  constructor
  · rw [← hre]; exact le_trans (Complex.abs_re_le_norm _) hb
  · rw [← him]; exact le_trans (Complex.abs_im_le_norm _) hb

theorem cs_pt (p cl ch sl sh : ℝ) (h0 : 0 ≤ p) (h1 : p ≤ 20)
    (h : cl ≤ Cp p - p^40 / (Nat.factorial 40) * 2 ∧ Cp p + p^40 / (Nat.factorial 40) * 2 ≤ ch ∧
         sl ≤ Sp p - p^40 / (Nat.factorial 40) * 2 ∧ Sp p + p^40 / (Nat.factorial 40) * 2 ≤ sh) :
    (cl ≤ Real.cos p ∧ Real.cos p ≤ ch) ∧ (sl ≤ Real.sin p ∧ Real.sin p ≤ sh) := by
  obtain ⟨hc, hs⟩ := cs_taylor p h0 h1
  obtain ⟨a1, a2, a3, a4⟩ := h
  have c := abs_le.1 hc
  have s := abs_le.1 hs
  exact ⟨⟨by linarith [c.1], by linarith [c.2]⟩, by linarith [s.1], by linarith [s.2]⟩

theorem dtrig (x c w : ℝ) {lo hi : ℝ} (hw : 0 ≤ w ∧ w ≤ 1 ∧ c - w ≤ lo ∧ hi ≤ c + w)
    (hx : lo ≤ x ∧ x ≤ hi) :
    (1 - w^2/2 ≤ Real.cos (x - c) ∧ Real.cos (x - c) ≤ 1) ∧ (-w ≤ Real.sin (x - c) ∧ Real.sin (x - c) ≤ w) := by
  obtain ⟨hw0, hw1, hl, hh⟩ := hw
  have hp := Real.pi_gt_three
  have d1 : -w ≤ x - c := by linarith [hx.1]
  have d2 : x - c ≤ w := by linarith [hx.2]
  have hsq : (x - c)^2 ≤ w^2 := by nlinarith
  refine ⟨⟨by linarith [Real.one_sub_sq_div_two_le_cos (x := x - c)], Real.cos_le_one _⟩, ?_⟩
  rcases le_total 0 (x - c) with h | h
  · have := Real.sin_le h
    have := Real.sin_nonneg_of_nonneg_of_le_pi h (by linarith)
    constructor <;> linarith
  · have e1 := Real.sin_le (show 0 ≤ -(x - c) by linarith)
    have e2 := Real.sin_nonneg_of_nonneg_of_le_pi (show 0 ≤ -(x - c) by linarith) (by linarith)
    rw [Real.sin_neg] at e1 e2
    constructor <;> linarith

theorem cos_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ∧
         Real.cos c * Real.cos (x - c) - Real.sin c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.cos x ∧ Real.cos x ≤ hi := by
  have e := Real.cos_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sin_encl2 (x c : ℝ) {lo hi : ℝ}
    (h : lo ≤ Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ∧
         Real.sin c * Real.cos (x - c) + Real.cos c * Real.sin (x - c) ≤ hi) :
    lo ≤ Real.sin x ∧ Real.sin x ≤ hi := by
  have e := Real.sin_add c (x - c)
  rw [show c + (x - c) = x by ring] at e
  rw [e]; exact h

theorem sq_lo_pos {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdl : d ≤ lo) : d^2 ≤ x^2 :=
  pow_le_pow_left₀ hd (le_trans hdl h.1) 2
theorem sq_lo_neg {x lo hi d : ℝ} (h : lo ≤ x ∧ x ≤ hi) (hd : 0 ≤ d) (hdh : hi ≤ -d) : d^2 ≤ x^2 := by
  have := pow_le_pow_left₀ hd (show d ≤ -x by linarith [h.2]) 2
  rwa [neg_sq] at this
theorem sq_lo_zero {x : ℝ} : (0:ℝ)^2 ≤ x^2 := by nlinarith [sq_nonneg x]

theorem crit_of_bounds (N : ℕ) (σ t a b t1 r1 dR dI : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b)
    (hb : b ≤ 1) (ht : 0 ≤ t) (ht1 : t ≤ t1) (hr : (N:ℝ)^(-σ) ≤ r1)
    (hR : dR^2 ≤ PRe N σ t ^ 2) (hI : dI^2 ≤ PIm N σ t ^ 2)
    (hnum : r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) < a^2*(dR^2+dI^2)) : critN N σ t := by
  unfold critN
  have hr0 : 0 ≤ (N:ℝ)^(-σ) := by positivity
  have hrr : ((N:ℝ)^(-σ))^2 ≤ r1^2 := pow_le_pow_left₀ hr0 hr 2
  have hσ2 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have hτ2 : t^2 ≤ t1^2 := pow_le_pow_left₀ ht ht1 2
  have hs3 : (σ-1)^2 ≤ (1-a)^2 := by
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (show (0:ℝ) ≤ 2 - a - σ by linarith)]
  have hA : (σ^2+t^2)*((σ-1)^2+t^2) ≤ (b^2+t1^2)*((1-a)^2+t1^2) :=
    mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hL : (σ^2+t^2)*((σ-1)^2+t^2)*((N:ℝ)^(-σ))^2 ≤ r1^2*((b^2+t1^2)*((1-a)^2+t1^2)) := by
    calc _ ≤ ((b^2+t1^2)*((1-a)^2+t1^2)) * r1^2 := mul_le_mul hA hrr (by positivity) (by positivity)
      _ = _ := by ring
  have hσa : a^2 ≤ σ^2 := pow_le_pow_left₀ ha.le h1 2
  have hR2 : a^2*(dR^2+dI^2) ≤ σ^2*(PRe N σ t^2 + PIm N σ t^2) :=
    mul_le_mul hσa (by linarith) (by positivity) (by positivity)
  linarith

theorem logb1 : (0:ℝ) ≤ Real.log ((1:ℕ):ℝ) ∧ Real.log ((1:ℕ):ℝ) ≤ 0 := by simp

theorem Cp_eq (p : ℝ) : Cp p = 0 + p^0/1 - p^2/2 + p^4/24 - p^6/720 + p^8/40320 - p^10/3628800 + p^12/479001600 - p^14/87178291200 + p^16/20922789888000 - p^18/6402373705728000 + p^20/2432902008176640000 - p^22/1124000727777607680000 + p^24/620448401733239439360000 - p^26/403291461126605635584000000 + p^28/304888344611713860501504000000 - p^30/265252859812191058636308480000000 + p^32/263130836933693530167218012160000000 - p^34/295232799039604140847618609643520000000 + p^36/371993326789901217467999448150835200000000 - p^38/523022617466601111760007224100074291200000000 := by
  simp only [Cp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

theorem Sp_eq (p : ℝ) : Sp p = 0 + p^1/1 - p^3/6 + p^5/120 - p^7/5040 + p^9/362880 - p^11/39916800 + p^13/6227020800 - p^15/1307674368000 + p^17/355687428096000 - p^19/121645100408832000 + p^21/51090942171709440000 - p^23/25852016738884976640000 + p^25/15511210043330985984000000 - p^27/10888869450418352160768000000 + p^29/8841761993739701954543616000000 - p^31/8222838654177922817725562880000000 + p^33/8683317618811886495518194401280000000 - p^35/10333147966386144929666651337523200000000 + p^37/13763753091226345046315979581580902400000000 - p^39/20397882081197443358640281739902897356800000000 := by
  simp only [Sp, Finset.sum_range_succ, Finset.sum_range_zero]
  norm_num [Nat.factorial]
  ring

-- @@PRELUDE_END
set_option profiler true
set_option profiler.threshold 100

namespace RB_stub
open EM

theorem logb2 : (346573590279507/500000000000000) ≤ Real.log (((2:ℕ)):ℝ) ∧ Real.log (((2:ℕ)):ℝ) ≤ (346573590280417/500000000000000) :=
  log_next 1 (by norm_num) 40 (0) (0) (346573590279507/500000000000000) (346573590280417/500000000000000) logb1.1 logb1.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem logb3 : (549306144333589/500000000000000) ≤ Real.log (((3:ℕ)):ℝ) ∧ Real.log (((3:ℕ)):ℝ) ≤ (1098612288668999/1000000000000000) :=
  log_next 2 (by norm_num) 40 (346573590279507/500000000000000) (346573590280417/500000000000000) (549306144333589/500000000000000) (1098612288668999/1000000000000000) logb2.1 logb2.2
    (by norm_num [Finset.sum_range_succ]) (by norm_num [Finset.sum_range_succ])

theorem pt0 : ((187360383871/200000000000) ≤ Real.cos (183/512) ∧ Real.cos (183/512) ≤ (234200479839/250000000000)) ∧ ((174930103107/500000000000) ≤ Real.sin (183/512) ∧ Real.sin (183/512) ≤ (69972041243/200000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt1 : ((210958709269/250000000000) ≤ Real.cos (145/256) ∧ Real.cos (145/256) ≤ (843834837077/1000000000000)) ∧ ((67075373617/125000000000) ≤ Real.sin (145/256) ∧ Real.sin (145/256) ≤ (536602988937/1000000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt2 : ((929069774283/1000000000000) ≤ Real.cos (97/256) ∧ Real.cos (97/256) ≤ (232267443571/250000000000)) ∧ ((184952260403/500000000000) ≤ Real.sin (97/256) ∧ Real.sin (97/256) ≤ (369904520807/1000000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt3 : ((825004628051/1000000000000) ≤ Real.cos (615/1024) ∧ Real.cos (615/1024) ≤ (206251157013/250000000000)) ∧ ((282562985763/500000000000) ≤ Real.sin (615/1024) ∧ Real.sin (615/1024) ≤ (565125971527/1000000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt4 : ((932989677283/1000000000000) ≤ Real.cos (377/1024) ∧ Real.cos (377/1024) ≤ (233247419321/250000000000)) ∧ ((89975782187/250000000000) ≤ Real.sin (377/1024) ∧ Real.sin (377/1024) ≤ (359903128749/1000000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

theorem pt5 : ((834541598859/1000000000000) ≤ Real.cos (1195/2048) ∧ Real.cos (1195/2048) ≤ (41727079943/50000000000)) ∧ ((275472466761/500000000000) ≤ Real.sin (1195/2048) ∧ Real.sin (1195/2048) ≤ (550944933523/1000000000000)) :=
  cs_pt _ _ _ _ _ (by norm_num) (by norm_num) (by rw [Cp_eq, Sp_eq]; norm_num)

set_option maxHeartbeats 4000000 in
theorem bx0 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (1/2) ≤ t) (h4 : t ≤ (17/32)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (17/32) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_encl 2 (by norm_num) σ (1/2) (17/32) 16 17 32 (11609075/16777216) (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx2 : (22713/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (24135/65536) := imul_nn (22713/65536) (24135/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (183/512) (711/65536) (by norm_num) hx2
  have hc2 : (23323778879/25000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (117574694049/125000000000) := cos_encl2 _ (183/512) (isub (23323778879/25000000000) (117574694049/125000000000) (imul (234186697049/250000000000) (234200479839/250000000000) pt0.1 hd2.1 (by norm_num)) (imul (-948908259/250000000000) (948908259/250000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (67935250739/200000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (90005892331/250000000000) := sin_encl2 _ (183/512) (iadd (67935250739/200000000000) (90005892331/250000000000) (imul (87459904201/250000000000) (69972041243/200000000000) pt0.2 hd2.1 (by norm_num)) (imul (-10163363109/1000000000000) (10163363109/1000000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (645560022091/1000000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (332551532237/500000000000) := imul (645560022091/1000000000000) (332551532237/500000000000) hp2 hc2 (by norm_num)
  have hi2 : (117520305659/500000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (254575167277/1000000000000) := imul (117520305659/500000000000) (254575167277/1000000000000) hp2 hs2 (by norm_num)
  have hS2 : (1645560022091/1000000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (832551532237/500000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (117520305659/500000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (254575167277/1000000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_encl 3 (by norm_num) σ (1/2) (17/32) 16 17 32 (146241/262144) (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx3 : (575851/1048576) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (611989/1048576) := imul_nn (575851/1048576) (611989/1048576) hT hL3 (by norm_num)
  have hd3 := dtrig _ (145/256) (18069/1048576) (by norm_num) hx3
  have hc3 : (208615710459/250000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (853081548243/1000000000000) := cos_encl2 _ (145/256) (isub (208615710459/250000000000) (853081548243/1000000000000) (imul (421854776501/500000000000) (843834837077/1000000000000) pt1.1 hd3.1 (by norm_num)) (imul (-4623355583/500000000000) (4623355583/500000000000) pt1.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (521982407229/1000000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (137785975313/250000000000) := sin_encl2 _ (145/256) (iadd (521982407229/1000000000000) (137785975313/250000000000) (imul (67065414943/125000000000) (536602988937/1000000000000) pt1.2 hd3.1 (by norm_num)) (imul (-2908182463/200000000000) (2908182463/200000000000) pt1.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (11637943311/25000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (246263502611/500000000000) := imul (11637943311/25000000000) (246263502611/500000000000) hp3 hc3 (by norm_num)
  have hi3 : (291195790159/1000000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (19887698287/62500000000) := imul (291195790159/1000000000000) (19887698287/62500000000) hp3 hs3 (by norm_num)
  have hS3 : (2111077754531/1000000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (33712969839/15625000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (526236401477/1000000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (572778339869/1000000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul (-33712969839/31250000000) (-247391924359/250000000000) hM hS3 (by norm_num)
  have e2 := imul (131559100369/500000000000) (594313463/1953125000) hT hI3 (by norm_num)
  have e3 := icmul (34913829933/25000000000) (738790507833/500000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (58085636321/100000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (396150905643/500000000000) := iadd (58085636321/100000000000) (396150905643/500000000000) (iadd (-81569683411/100000000000) (-34263960219/50000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul (211107775453/200000000000) (573120487263/500000000000) hT hS3 (by norm_num)
  have f2 := imul (-57277833987/200000000000) (-30834164149/125000000000) hM hI3 (by norm_num)
  have f3 := icmul (873587370477/1000000000000) (59663094861/62500000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (347602672681/1000000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (17470086687/31250000000) := isub (347602672681/1000000000000) (17470086687/31250000000) (isub (1302212190457/1000000000000) (1432630144461/1000000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (58085636321/100000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (347602672681/1000000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (17/32) (9686333/16777216) (58085636321/100000000000) (347602672681/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx1 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (1/2) ≤ t) (h4 : t ≤ (17/32)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (17/32) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_encl 2 (by norm_num) σ (17/32) (9/16) 17 18 32 (2840079/4194304) (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx2 : (22713/65536) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (24135/65536) := imul_nn (22713/65536) (24135/65536) hT hL2 (by norm_num)
  have hd2 := dtrig _ (183/512) (711/65536) (by norm_num) hx2
  have hc2 : (23323778879/25000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (117574694049/125000000000) := cos_encl2 _ (183/512) (isub (23323778879/25000000000) (117574694049/125000000000) (imul (234186697049/250000000000) (234200479839/250000000000) pt0.1 hd2.1 (by norm_num)) (imul (-948908259/250000000000) (948908259/250000000000) pt0.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (67935250739/200000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (90005892331/250000000000) := sin_encl2 _ (183/512) (iadd (67935250739/200000000000) (90005892331/250000000000) (imul (87459904201/250000000000) (69972041243/200000000000) pt0.2 hd2.1 (by norm_num)) (imul (-10163363109/1000000000000) (10163363109/1000000000000) pt0.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (126345395269/200000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (325425631807/500000000000) := imul (126345395269/200000000000) (325425631807/500000000000) hp2 hc2 (by norm_num)
  have hi2 : (46000833269/200000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (249120141159/1000000000000) := imul (46000833269/200000000000) (249120141159/1000000000000) hp2 hs2 (by norm_num)
  have hS2 : (326345395269/200000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (825425631807/500000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (46000833269/200000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (249120141159/1000000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul (-38691826491/50000000000) (-14277611043/20000000000) hM hS2 (by norm_num)
  have e2 := imul (28750520793/250000000000) (132345074991/1000000000000) hT hI2 (by norm_num)
  have e3 := icmul (126345395269/100000000000) (325425631807/250000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (302309753021/500000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (720167050069/1000000000000) := iadd (302309753021/500000000000) (720167050069/1000000000000) (iadd (-82354305831/125000000000) (-581535477159/1000000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul (203965872043/250000000000) (175402946759/200000000000) hT hS2 (by norm_num)
  have f2 := imul (-116775066169/1000000000000) (-4025072911/40000000000) hM hI2 (by norm_num)
  have f3 := icmul (46000833269/100000000000) (249120141159/500000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (418250028629/1000000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (266890733637/500000000000) := isub (418250028629/1000000000000) (266890733637/500000000000) (isub (916490310947/1000000000000) (248447449991/250000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (302309753021/500000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (418250028629/1000000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (17/32) (9/16) (17/32) (1451135/2097152) (302309753021/500000000000) (418250028629/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx2 (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ (17/32)) (h3 : (17/32) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (17/32) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-1/2) ≤ σ - 1 ∧ σ - 1 ≤ (-15/32) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (11609075/16777216) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (5931643/8388608) := rpow_encl 2 (by norm_num) σ (1/2) (17/32) 16 17 32 (11609075/16777216) (5931643/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx2 : (385789/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/1048576) := imul_nn (385789/1048576) (408835/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (11523/1048576) (by norm_num) hx2
  have hc2 : (184989745049/200000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (93313472503/100000000000) := cos_encl2 _ (97/256) (isub (184989745049/200000000000) (93313472503/100000000000) (imul (929013675991/1000000000000) (232267443571/250000000000) pt2.1 hd2.1 (by norm_num)) (imul (-2032475373/500000000000) (2032475373/500000000000) pt2.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (359672462067/1000000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (380114244289/1000000000000) := sin_encl2 _ (97/256) (iadd (359672462067/1000000000000) (380114244289/1000000000000) (imul (369882185549/1000000000000) (369904520807/1000000000000) pt2.2 hd2.1 (by norm_num)) (imul (-5104861741/500000000000) (5104861741/500000000000) pt2.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (640022702367/1000000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (131965209479/200000000000) := imul (640022702367/1000000000000) (131965209479/200000000000) hp2 hc2 (by norm_num)
  have hi2 : (124438541757/500000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (268781423133/1000000000000) := imul (124438541757/500000000000) (268781423133/1000000000000) hp2 hs2 (by norm_num)
  have hS2 : (1640022702367/1000000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (331965209479/200000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (124438541757/500000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (268781423133/1000000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (146241/262144) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9686333/16777216) := rpow_encl 3 (by norm_num) σ (1/2) (17/32) 16 17 32 (146241/262144) (9686333/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx3 : (152883/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/262144) := imul_nn (152883/262144) (161997/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (4557/262144) (by norm_num) hx3
  have hc3 : (203764016139/250000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (834828538011/1000000000000) := cos_encl2 _ (615/1024) (isub (203764016139/250000000000) (834828538011/1000000000000) (imul (164975994903/200000000000) (206251157013/250000000000) pt3.1 hd3.1 (by norm_num)) (imul (-9823909959/1000000000000) (9823909959/1000000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (137674763499/250000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (579467501717/1000000000000) := sin_encl2 _ (615/1024) (iadd (137674763499/250000000000) (579467501717/1000000000000) (imul (282520292093/500000000000) (565125971527/1000000000000) pt3.2 hd3.1 (by norm_num)) (imul (-1434153019/100000000000) (1434153019/100000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (454691367861/1000000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (30124288861/62500000000) := imul (454691367861/1000000000000) (30124288861/62500000000) hp3 hc3 (by norm_num)
  have hi3 : (307215806409/1000000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (83638953929/250000000000) := imul (307215806409/1000000000000) (83638953929/250000000000) hp3 hs3 (by norm_num)
  have hS3 : (523678517557/250000000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2141814669171/1000000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (556092889923/1000000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (603337238849/1000000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul (-535453667293/500000000000) (-981897220419/1000000000000) hM hS3 (by norm_num)
  have e2 := imul (295424347771/1000000000000) (339377196853/1000000000000) hT hI3 (by norm_num)
  have e3 := icmul (1364074103583/1000000000000) (90372866583/62500000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (18393472399/31250000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (401722920881/500000000000) := iadd (18393472399/31250000000) (401722920881/500000000000) (iadd (-155096597363/200000000000) (-321260011783/500000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul (69551053113/62500000000) (1204770751409/1000000000000) hT hS3 (by norm_num)
  have f2 := imul (-12066744777/40000000000) (-260668542151/1000000000000) hM hI3 (by norm_num)
  have f3 := icmul (921647419227/1000000000000) (250916861787/250000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (369817944811/1000000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (584791951607/1000000000000) := isub (369817944811/1000000000000) (584791951607/1000000000000) (isub (1373485391959/1000000000000) (753219685417/500000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (18393472399/31250000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (369817944811/1000000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (1/2) (17/32) (9/16) (9686333/16777216) (18393472399/31250000000) (369817944811/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx3 (σ t : ℝ) (h1 : (17/32) ≤ σ) (h2 : σ ≤ (9/16)) (h3 : (17/32) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (17/32) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-15/32) ≤ σ - 1 ∧ σ - 1 ≤ (-7/16) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2840079/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (1451135/2097152) := rpow_encl 2 (by norm_num) σ (17/32) (9/16) 17 18 32 (2840079/4194304) (1451135/2097152) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx2 : (385789/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/1048576) := imul_nn (385789/1048576) (408835/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (97/256) (11523/1048576) (by norm_num) hx2
  have hc2 : (184989745049/200000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (93313472503/100000000000) := cos_encl2 _ (97/256) (isub (184989745049/200000000000) (93313472503/100000000000) (imul (929013675991/1000000000000) (232267443571/250000000000) pt2.1 hd2.1 (by norm_num)) (imul (-2032475373/500000000000) (2032475373/500000000000) pt2.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (359672462067/1000000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (380114244289/1000000000000) := sin_encl2 _ (97/256) (iadd (359672462067/1000000000000) (380114244289/1000000000000) (imul (369882185549/1000000000000) (369904520807/1000000000000) pt2.2 hd2.1 (by norm_num)) (imul (-5104861741/500000000000) (5104861741/500000000000) pt2.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (125261662037/200000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (645687322239/1000000000000) := imul (125261662037/200000000000) (645687322239/1000000000000) hp2 hc2 (by norm_num)
  have hi2 : (243544150923/1000000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (131510992977/500000000000) := imul (243544150923/1000000000000) (131510992977/500000000000) hp2 hs2 (by norm_num)
  have hS2 : (325261662037/200000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (1645687322239/1000000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (243544150923/1000000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (131510992977/500000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (9043553/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (9359429/16777216) := rpow_encl 3 (by norm_num) σ (17/32) (9/16) 17 18 32 (9043553/16777216) (9359429/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx3 : (152883/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/262144) := imul_nn (152883/262144) (161997/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (615/1024) (4557/262144) (by norm_num) hx3
  have hc3 : (203764016139/250000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (834828538011/1000000000000) := cos_encl2 _ (615/1024) (isub (203764016139/250000000000) (834828538011/1000000000000) (imul (164975994903/200000000000) (206251157013/250000000000) pt3.1 hd3.1 (by norm_num)) (imul (-9823909959/1000000000000) (9823909959/1000000000000) pt3.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (137674763499/250000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (579467501717/1000000000000) := sin_encl2 _ (615/1024) (iadd (137674763499/250000000000) (579467501717/1000000000000) (imul (282520292093/500000000000) (565125971527/1000000000000) pt3.2 hd3.1 (by norm_num)) (imul (-1434153019/100000000000) (1434153019/100000000000) pt3.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (439345998631/1000000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (116430497597/250000000000) := imul (439345998631/1000000000000) (116430497597/250000000000) hp3 hc3 (by norm_num)
  have hi3 : (148423793371/500000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (323264893301/1000000000000) := imul (148423793371/500000000000) (323264893301/1000000000000) hp3 hs3 (by norm_num)
  have hS3 : (129103394301/62500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (2111409312627/1000000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (108078347533/200000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (117257375851/200000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul (-494861557647/500000000000) (-903723760107/1000000000000) hM hS3 (by norm_num)
  have e2 := imul (143541555317/500000000000) (329786369581/1000000000000) hT hI3 (by norm_num)
  have e3 := icmul (1318037995893/1000000000000) (349291492791/250000000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (615397991233/1000000000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (411614290319/500000000000) := iadd (615397991233/1000000000000) (411614290319/500000000000) (iadd (-35132000233/50000000000) (-286968695263/500000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul (548689425779/500000000000) (1187667738353/1000000000000) hT hS3 (by norm_num)
  have f2 := imul (-274821974651/1000000000000) (-59105346307/250000000000) hM hI3 (by norm_num)
  have f3 := icmul (445271380113/500000000000) (969794679903/1000000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (364005556883/1000000000000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (285973476389/500000000000) := isub (364005556883/1000000000000) (285973476389/500000000000) (isub (666900118393/500000000000) (365622428251/250000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (615397991233/1000000000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (364005556883/1000000000000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (17/32) (9/16) (9/16) (9359429/16777216) (615397991233/1000000000000) (364005556883/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx4 (σ t : ℝ) (h1 : (9/16) ≤ σ) (h2 : σ ≤ (5/8)) (h3 : (1/2) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨3, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-7/16) ≤ σ - 1 ∧ σ - 1 ≤ (-3/8) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (2719669/4194304) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (11360321/16777216) := rpow_encl 2 (by norm_num) σ (9/16) (5/8) 9 10 16 (2719669/4194304) (11360321/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx2 : (363261/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/1048576) := imul_nn (363261/1048576) (408835/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (377/1024) (22787/1048576) (by norm_num) hx2
  have hc2 : (924948183373/1000000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (235202716933/250000000000) := cos_encl2 _ (377/1024) (isub (924948183373/1000000000000) (235202716933/250000000000) (imul (932769373821/1000000000000) (233247419321/250000000000) pt4.1 hd2.1 (by norm_num)) (imul (-488824403/62500000000) (488824403/62500000000) pt4.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (84885749011/250000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (76035655767/200000000000) := sin_encl2 _ (377/1024) (iadd (84885749011/250000000000) (76035655767/200000000000) (imul (35981814613/100000000000) (359903128749/1000000000000) pt4.2 hd2.1 (by norm_num)) (imul (-10137575043/500000000000) (10137575043/500000000000) pt4.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (599754548293/1000000000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (318524642519/500000000000) := imul (599754548293/1000000000000) (318524642519/500000000000) hp2 hc2 (by norm_num)
  have hi2 : (44033267999/200000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (128714659357/500000000000) := imul (44033267999/200000000000) (128714659357/500000000000) hp2 hs2 (by norm_num)
  have hS2 : (1599754548293/1000000000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (818524642519/500000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (44033267999/200000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (128714659357/500000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have hL3 := logb3
  have hp3 : (8443431/16777216) ≤ (((3:ℕ)):ℝ)^(-σ) ∧ (((3:ℕ)):ℝ)^(-σ) ≤ (4521779/8388608) := rpow_encl 3 (by norm_num) σ (9/16) (5/8) 9 10 16 (8443431/16777216) (4521779/8388608) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx3 : (143923/262144) ≤ t * Real.log (((3:ℕ)):ℝ) ∧ t * Real.log (((3:ℕ)):ℝ) ≤ (161997/262144) := imul_nn (143923/262144) (161997/262144) hT hL3 (by norm_num)
  have hd3 := dtrig _ (1195/2048) (9037/262144) (by norm_num) hx3
  have hc3 : (815052751657/1000000000000) ≤ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((3:ℕ)):ℝ)) ≤ (106691819313/125000000000) := cos_encl2 _ (1195/2048) (isub (815052751657/1000000000000) (106691819313/125000000000) (imul (834045707301/1000000000000) (41727079943/50000000000) pt5.1 hd3.1 (by norm_num)) (imul (-4748238911/250000000000) (4748238911/250000000000) pt5.2 hd3.2 (by norm_num)) (by norm_num))
  have hs3 : (130462013773/250000000000) ≤ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((3:ℕ)):ℝ)) ≤ (144928608973/250000000000) := sin_encl2 _ (1195/2048) (iadd (130462013773/250000000000) (144928608973/250000000000) (imul (550617557461/1000000000000) (550944933523/1000000000000) pt5.2 hd3.1 (by norm_num)) (imul (-28769502369/1000000000000) (28769502369/1000000000000) pt5.1 hd3.2 (by norm_num)) (by norm_num))
  have hr3 : (410189728139/1000000000000) ≤ rr 3 σ t ∧ rr 3 σ t ≤ (14377737881/31250000000) := imul (410189728139/1000000000000) (14377737881/31250000000) hp3 hc3 (by norm_num)
  have hi3 : (131314636637/500000000000) ≤ ii 3 σ t ∧ ii 3 σ t ≤ (312488146093/1000000000000) := imul (131314636637/500000000000) (312488146093/1000000000000) hp3 hs3 (by norm_num)
  have hS3 : (125621517277/62500000000) ≤ SR 3 σ t ∧ SR 3 σ t ≤ (209713689723/100000000000) := SR_step 2 hS2 hr3 (by norm_num)
  have hI3 : (482795613269/1000000000000) ≤ SI 3 σ t ∧ SI 3 σ t ≤ (569917464807/1000000000000) := SI_step 2 hI2 hi3 (by norm_num)
  have e1 := imul (-917497392539/1000000000000) (-376864551831/500000000000) hM hS3 (by norm_num)
  have e2 := imul (120698903317/500000000000) (160289286977/500000000000) hT hI3 (by norm_num)
  have e3 := icmul (1230569184417/1000000000000) (43133213643/31250000000) (((3:ℕ)):ℝ) (by positivity) hr3 (by norm_num)
  have hPR : (34654349907/62500000000) ≤ PRe 3 σ t ∧ PRe 3 σ t ≤ (236778076717/250000000000) := iadd (34654349907/62500000000) (236778076717/250000000000) (iadd (-135219917181/200000000000) (-108287632427/250000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul (125621517277/125000000000) (294909876173/250000000000) hT hS3 (by norm_num)
  have f2 := imul (-124669445427/500000000000) (-7241934199/40000000000) hM hI3 (by norm_num)
  have f3 := icmul (393943909911/500000000000) (937464438279/1000000000000) (((3:ℕ)):ℝ) (by positivity) hi3 (by norm_num)
  have hPI : (1941844179/7812500000) ≤ PIm 3 σ t ∧ PIm 3 σ t ≤ (160272643931/250000000000) := isub (1941844179/7812500000) (160272643931/250000000000) (isub (1186020493191/1000000000000) (714489197773/500000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (34654349907/62500000000)^2 ≤ PRe 3 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (1941844179/7812500000)^2 ≤ PIm 3 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 3 σ t (9/16) (5/8) (9/16) (4521779/8388608) (34654349907/62500000000) (1941844179/7812500000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp3.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx5 (σ t : ℝ) (h1 : (5/8) ≤ σ) (h2 : σ ≤ (3/4)) (h3 : (1/2) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-3/8) ≤ σ - 1 ∧ σ - 1 ≤ (-1/4) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4987895/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (10878681/16777216) := rpow_encl 2 (by norm_num) σ (5/8) (3/4) 5 6 8 (4987895/8388608) (10878681/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx2 : (363261/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/1048576) := imul_nn (363261/1048576) (408835/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (377/1024) (22787/1048576) (by norm_num) hx2
  have hc2 : (924948183373/1000000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (235202716933/250000000000) := cos_encl2 _ (377/1024) (isub (924948183373/1000000000000) (235202716933/250000000000) (imul (932769373821/1000000000000) (233247419321/250000000000) pt4.1 hd2.1 (by norm_num)) (imul (-488824403/62500000000) (488824403/62500000000) pt4.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (84885749011/250000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (76035655767/200000000000) := sin_encl2 _ (377/1024) (iadd (84885749011/250000000000) (76035655767/200000000000) (imul (35981814613/100000000000) (359903128749/1000000000000) pt4.2 hd2.1 (by norm_num)) (imul (-10137575043/500000000000) (10137575043/500000000000) pt4.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (8593396133/15625000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (30502025221/50000000000) := imul (8593396133/15625000000) (30502025221/50000000000) hp2 hc2 (by norm_num)
  have hi2 : (12618339153/62500000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (246515167867/1000000000000) := imul (12618339153/62500000000) (246515167867/1000000000000) hp2 hs2 (by norm_num)
  have hS2 : (24218396133/15625000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (80502025221/50000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (12618339153/62500000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (246515167867/1000000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul (-301882594579/500000000000) (-24218396133/62500000000) hM hS2 (by norm_num)
  have e2 := imul (12618339153/125000000000) (69332390963/500000000000) hT hI2 (by norm_num)
  have e3 := icmul (8593396133/7812500000) (30502025221/25000000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (59713622909/100000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (485625726319/500000000000) := iadd (59713622909/100000000000) (485625726319/500000000000) (iadd (-251409237967/500000000000) (-124414778101/500000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul (24218396133/31250000000) (905647783737/1000000000000) hT hS2 (by norm_num)
  have f2 := imul (-92443187951/1000000000000) (-12618339153/250000000000) hM hI2 (by norm_num)
  have f3 := icmul (12618339153/31250000000) (246515167867/500000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (166215848567/500000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (74288014849/125000000000) := isub (166215848567/500000000000) (74288014849/125000000000) (isub (206365508217/250000000000) (124761371461/125000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (59713622909/100000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (166215848567/500000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (5/8) (3/4) (9/16) (10878681/16777216) (59713622909/100000000000) (166215848567/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

set_option maxHeartbeats 4000000 in
theorem bx6 (σ t : ℝ) (h1 : (3/4) ≤ σ) (h2 : σ ≤ (1)) (h3 : (1/2) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  refine ⟨2, by norm_num, ?_⟩
  have hS1 : (1) ≤ SR 1 σ t ∧ SR 1 σ t ≤ (1) := by rw [SR_one]; norm_num
  have hI1 : (0) ≤ SI 1 σ t ∧ SI 1 σ t ≤ (0) := by rw [SI_one]; norm_num
  have hT : (1/2) ≤ t ∧ t ≤ (9/16) := ⟨h3, h4⟩
  have hM : (-1/4) ≤ σ - 1 ∧ σ - 1 ≤ (0) := ⟨by linarith, by linarith⟩
  have hL2 := logb2
  have hp2 : (4194303/8388608) ≤ (((2:ℕ)):ℝ)^(-σ) ∧ (((2:ℕ)):ℝ)^(-σ) ≤ (9975795/16777216) := rpow_encl 2 (by norm_num) σ (3/4) (1) 3 4 4 (4194303/8388608) (9975795/16777216) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) h1 h2
  have hx2 : (363261/1048576) ≤ t * Real.log (((2:ℕ)):ℝ) ∧ t * Real.log (((2:ℕ)):ℝ) ≤ (408835/1048576) := imul_nn (363261/1048576) (408835/1048576) hT hL2 (by norm_num)
  have hd2 := dtrig _ (377/1024) (22787/1048576) (by norm_num) hx2
  have hc2 : (924948183373/1000000000000) ≤ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.cos (t * Real.log (((2:ℕ)):ℝ)) ≤ (235202716933/250000000000) := cos_encl2 _ (377/1024) (isub (924948183373/1000000000000) (235202716933/250000000000) (imul (932769373821/1000000000000) (233247419321/250000000000) pt4.1 hd2.1 (by norm_num)) (imul (-488824403/62500000000) (488824403/62500000000) pt4.2 hd2.2 (by norm_num)) (by norm_num))
  have hs2 : (84885749011/250000000000) ≤ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ∧ Real.sin (t * Real.log (((2:ℕ)):ℝ)) ≤ (76035655767/200000000000) := sin_encl2 _ (377/1024) (iadd (84885749011/250000000000) (76035655767/200000000000) (imul (35981814613/100000000000) (359903128749/1000000000000) pt4.2 hd2.1 (by norm_num)) (imul (-10137575043/500000000000) (10137575043/500000000000) pt4.1 hd2.2 (by norm_num)) (by norm_num))
  have hr2 : (28904623839/62500000000) ≤ rr 2 σ t ∧ rr 2 σ t ≤ (69926204907/125000000000) := imul (28904623839/62500000000) (69926204907/125000000000) hp2 hc2 (by norm_num)
  have hi2 : (33954291509/200000000000) ≤ ii 2 σ t ∧ ii 2 σ t ≤ (226055417843/1000000000000) := imul (33954291509/200000000000) (226055417843/1000000000000) hp2 hs2 (by norm_num)
  have hS2 : (91404623839/62500000000) ≤ SR 2 σ t ∧ SR 2 σ t ≤ (194926204907/125000000000) := SR_step 1 hS1 hr2 (by norm_num)
  have hI2 : (33954291509/200000000000) ≤ SI 2 σ t ∧ SI 2 σ t ≤ (226055417843/1000000000000) := SI_step 1 hI1 hi2 (by norm_num)
  have e1 := imul (-194926204907/500000000000) (0) hM hS2 (by norm_num)
  have e2 := imul (21221432193/250000000000) (127156172537/1000000000000) hT hI2 (by norm_num)
  have e3 := icmul (28904623839/31250000000) (69926204907/62500000000) (((2:ℕ)):ℝ) (by positivity) hr2 (by norm_num)
  have hPR : (309990640903/500000000000) ≤ PRe 2 σ t ∧ PRe 2 σ t ≤ (1245975451049/1000000000000) := iadd (309990640903/500000000000) (1245975451049/1000000000000) (iadd (-152483340521/500000000000) (127156172537/1000000000000) e1 e2 (by norm_num)) e3 (by norm_num)
  have f1 := imul (91404623839/125000000000) (438583961041/500000000000) hT hS2 (by norm_num)
  have f2 := imul (-56513854461/1000000000000) (0) hM hI2 (by norm_num)
  have f3 := icmul (33954291509/100000000000) (226055417843/500000000000) (((2:ℕ)):ℝ) (by positivity) hi2 (by norm_num)
  have hPI : (139563077513/500000000000) ≤ PIm 2 σ t ∧ PIm 2 σ t ≤ (594138861453/1000000000000) := isub (139563077513/500000000000) (594138861453/1000000000000) (isub (91404623839/125000000000) (933681776543/1000000000000) f1 f2 (by norm_num)) f3 (by norm_num)
  have hdR : (309990640903/500000000000)^2 ≤ PRe 2 σ t ^ 2 := sq_lo_pos hPR (by norm_num) (by norm_num)
  have hdI : (139563077513/500000000000)^2 ≤ PIm 2 σ t ^ 2 := sq_lo_pos hPI (by norm_num) (by norm_num)
  exact crit_of_bounds 2 σ t (3/4) (1) (9/16) (9975795/16777216) (309990640903/500000000000) (139563077513/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hp2.2 hdR hdI (by norm_num)

theorem cover (σ t : ℝ) (h1 : (1/2) ≤ σ) (h2 : σ ≤ 1) (h3 : (1/2) ≤ t) (h4 : t ≤ (9/16)) : ZC σ t := by
  rcases le_total σ (3/4) with hh | hh
  · 
    rcases le_total σ (5/8) with hh | hh
    · 
      rcases le_total σ (9/16) with hh | hh
      · 
        rcases le_total t (17/32) with hh | hh
        · 
          rcases le_total σ (17/32) with hh | hh
          · 
            exact bx0 σ t (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact bx1 σ t (by linarith) (by linarith) (by linarith) (by linarith)
        · 
          rcases le_total σ (17/32) with hh | hh
          · 
            exact bx2 σ t (by linarith) (by linarith) (by linarith) (by linarith)
          · 
            exact bx3 σ t (by linarith) (by linarith) (by linarith) (by linarith)
      · 
        exact bx4 σ t (by linarith) (by linarith) (by linarith) (by linarith)
    · 
      exact bx5 σ t (by linarith) (by linarith) (by linarith) (by linarith)
  · 
    exact bx6 σ t (by linarith) (by linarith) (by linarith) (by linarith)

theorem zeta_ne_zero_rect (s : ℂ) : (1/2) ≤ s.re → s.re < 1 → (1/2) ≤ |s.im| → |s.im| ≤ (9/16) → riemannZeta s ≠ 0 := by
  intro h1 h2 h0 h3
  exact zeta_of_ZC s (by linarith) h2 (cover s.re |s.im| h1 h2.le h0 h3)

end RB_stub
end EM

#print axioms EM.RB_stub.zeta_ne_zero_rect
