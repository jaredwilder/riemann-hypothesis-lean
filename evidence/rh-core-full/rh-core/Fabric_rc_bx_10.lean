import Mathlib
open Complex
namespace EM
end EM

namespace RCL

/-- log(1-x) enclosure from the Mercator series (Mathlib's abs_log_sub_add_sum_range_le). -/
theorem log_one_sub_encl (x : ℝ) (n : ℕ) (h0 : 0 ≤ x) (h1 : x < 1) (lo hi : ℝ)
    (hlo : lo ≤ -(∑ i ∈ Finset.range n, x^(i+1)/(i+1)) - x^(n+1)/(1-x))
    (hhi : -(∑ i ∈ Finset.range n, x^(i+1)/(i+1)) + x^(n+1)/(1-x) ≤ hi) :
    lo ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ hi := by
  have hx : |x| < 1 := by rw [abs_of_nonneg h0]; exact h1
  have h := Real.abs_log_sub_add_sum_range_le hx n
  rw [abs_of_nonneg h0] at h
  have := abs_le.1 h
  constructor <;> linarith [this.1, this.2]

theorem log3_encl : (10986122883/10000000000 : ℝ) < Real.log 3 ∧ Real.log 3 < 10986122890/10000000000 := by
  have e := log_one_sub_encl (1/3) 40 (by norm_num) (by norm_num) (-(4054651081081644/10000000000000000)) (-(4054651081081643/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h23 : Real.log (1 - 1/3) = Real.log 2 - Real.log 3 := by
    rw [show (1:ℝ) - 1/3 = 2/3 by norm_num, Real.log_div (by norm_num) (by norm_num)]
  rw [h23] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]


theorem log5_encl : (16094379118/10000000000 : ℝ) < Real.log 5 ∧ Real.log 5 < 16094379131/10000000000 := by
  have e := log_one_sub_encl (1/5) 40 (by norm_num) (by norm_num) (-(2231435513142098/10000000000000000)) (-(2231435513142097/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h : Real.log (1 - 1/5) = 2 * Real.log 2 - Real.log 5 := by
    rw [show (1:ℝ) - 1/5 = 2^2/5 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]

theorem log7_encl : (19459101482/10000000000 : ℝ) < Real.log 7 ∧ Real.log 7 < 19459101499/10000000000 := by
  have e := log_one_sub_encl (1/8) 40 (by norm_num) (by norm_num) (-(1335313926245227/10000000000000000)) (-(1335313926245226/10000000000000000))
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
    (by simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num)
  have h : Real.log (1 - 1/8) = Real.log 7 - 3 * Real.log 2 := by
    rw [show (1:ℝ) - 1/8 = 7/2^3 by norm_num, Real.log_div (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
  rw [h] at e
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  constructor <;> linarith [e.1, e.2]

end RCL

namespace EM
open Complex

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
/-- linear lower bound of r * X from a lower bound X0 of X and r ∈ [r0,r1], r0 > 0. -/
theorem scal_lb (r X r0 r1 X0 m : ℝ) (hr : r0 ≤ r ∧ r ≤ r1) (hr0 : 0 < r0) (hX : X0 ≤ X)
    (h1 : m ≤ r0*X0) (h2 : m ≤ r1*X0) : m ≤ r*X := by
  rcases le_total 0 X0 with h | h
  · nlinarith [mul_le_mul_of_nonneg_right hr.1 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]
  · nlinarith [mul_le_mul_of_nonpos_right hr.2 h, mul_le_mul_of_nonneg_left hX (le_trans hr0.le hr.1)]

/-- projection of z * n^(-s) onto (α, β). -/
noncomputable def tproj (α β : ℝ) (n : ℕ) (u v σ τ : ℝ) : ℝ :=
  (n:ℝ)^(-σ) * (Real.cos (τ*Real.log n) * (α*u + β*v) + Real.sin (τ*Real.log n) * (α*v - β*u))

/-- Generic per-term box floor: m ≤ tproj given enclosures. -/
theorem tproj_lb (α β : ℝ) (n : ℕ) (u v σ τ ρ0 ρ1 C0 C1 S0 S1 A0 A1 B0 B1 Pc Ps m : ℝ)
    (hρ : ρ0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ ρ1) (hρ0 : 0 < ρ0)
    (hc : C0 ≤ Real.cos (τ*Real.log n) ∧ Real.cos (τ*Real.log n) ≤ C1)
    (hs : S0 ≤ Real.sin (τ*Real.log n) ∧ Real.sin (τ*Real.log n) ≤ S1)
    (hA : A0 ≤ α*u + β*v ∧ α*u + β*v ≤ A1) (hB : B0 ≤ α*v - β*u ∧ α*v - β*u ≤ B1)
    (h1 : Pc ≤ C0*A0) (h2 : Pc ≤ C0*A1) (h3 : Pc ≤ C1*A0) (h4 : Pc ≤ C1*A1)
    (h5 : Ps ≤ S0*B0) (h6 : Ps ≤ S0*B1) (h7 : Ps ≤ S1*B0) (h8 : Ps ≤ S1*B1)
    (hm1 : m ≤ ρ0*(Pc+Ps)) (hm2 : m ≤ ρ1*(Pc+Ps)) : m ≤ tproj α β n u v σ τ := by
  unfold tproj
  have a := mul_lb _ _ C0 C1 A0 A1 Pc hc.1 hc.2 hA.1 hA.2 h1 h2 h3 h4
  have b := mul_lb _ _ S0 S1 B0 B1 Ps hs.1 hs.2 hB.1 hB.2 h5 h6 h7 h8
  exact scal_lb _ _ ρ0 ρ1 (Pc+Ps) m hρ hρ0 (by linarith) hm1 hm2

theorem nat_rpow_lo (n : ℕ) (hn : 0 < n) (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : q^m * (n:ℝ)^k ≤ 1) :
    q ≤ (n:ℝ)^(-((k:ℝ)/m)) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)^k := by positivity
  have e : ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg hn'.le, Real.rpow_natCast]; simp
  have hp : 0 ≤ (n:ℝ)^(-((k:ℝ)/m)) := by positivity
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hp (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : q^m ≤ 1 / (n:ℝ)^k := by rw [le_div_iff₀ h2]; exact h
  linarith

theorem nat_rpow_hi (n : ℕ) (hn : 0 < n) (q : ℝ) (k m : ℕ) (hq : 0 ≤ q) (hm : 0 < m) (h : 1 ≤ q^m * (n:ℝ)^k) :
    (n:ℝ)^(-((k:ℝ)/m)) ≤ q := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h2 : (0:ℝ) < (n:ℝ)^k := by positivity
  have e : ((n:ℝ)^(-((k:ℝ)/m)))^m = 1 / (n:ℝ)^k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le]
    have : -((k:ℝ)/m) * m = -(k:ℝ) := by field_simp
    rw [this, Real.rpow_neg hn'.le, Real.rpow_natCast]; simp
  by_contra hc
  push_neg at hc
  have := pow_lt_pow_left₀ hc hq (Nat.pos_iff_ne_zero.1 hm)
  rw [e] at this
  have h3 : 1 / (n:ℝ)^k ≤ q^m := by rw [div_le_iff₀ h2]; linarith
  linarith

theorem rpowN_encl (n : ℕ) (hn : 1 ≤ n) (σ : ℝ) (ka kb : ℕ) (r0 r1 : ℝ) (hr0 : 0 < r0) (hr1 : 0 < r1)
    (hr0' : r0^64 * (n:ℝ)^kb ≤ 1) (hr1' : 1 ≤ r1^64 * (n:ℝ)^ka)
    (h1 : (ka:ℝ)/64 ≤ σ) (h2 : σ ≤ (kb:ℝ)/64) : r0 ≤ (n:ℝ)^(-σ) ∧ (n:ℝ)^(-σ) ≤ r1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hlo := nat_rpow_lo n (by omega) r0 kb 64 hr0.le (by norm_num) hr0'
  have hhi := nat_rpow_hi n (by omega) r1 ka 64 hr1.le (by norm_num) hr1'
  push_cast at hlo hhi
  constructor
  · exact le_trans hlo (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith))
  · exact le_trans (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) hhi

theorem phase_boundN (n : ℕ) (L0 L1 : ℝ) (hL : L0 < Real.log (n:ℝ) ∧ Real.log (n:ℝ) < L1)
    (τ t0 t1 xc δ : ℝ) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) (ht0 : 0 ≤ t0)
    (hlo : xc - δ ≤ t0 * L0) (hhi : t1 * L1 ≤ xc + δ) (hL0 : 0 ≤ L0) :
    xc - δ ≤ τ * Real.log (n:ℝ) ∧ τ * Real.log (n:ℝ) ≤ xc + δ := by
  have hτ : 0 ≤ τ := le_trans ht0 h3
  constructor
  · nlinarith [hL.1]
  · nlinarith [hL.2]

theorem tproj_one (α β u v σ τ : ℝ) : tproj α β 1 u v σ τ = α*u + β*v := by
  simp [tproj]

theorem rpow_shift (n : ℕ) (hn : 0 < n) (σ : ℝ) (k : ℕ) :
    (n:ℝ)^(-(σ + k)) = (n:ℝ)^(-σ) / (n:ℝ)^k := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [show -(σ + k) = -σ + (-(k:ℝ)) by ring, Real.rpow_add hn', Real.rpow_neg hn'.le (k:ℝ), Real.rpow_natCast]
  ring

/-- Box bound for the second-order tail side. -/
theorem K_box (N : ℕ) (hN : 0 < N) (σ τ a b t1 ρ1 ℓ : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1)
    (h3 : 0 ≤ τ) (h4 : τ ≤ t1) (hρ : (N:ℝ)^(-σ) ≤ ρ1)
    (hfin : (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2)*(ρ1/(N:ℝ)^2 + ρ1/((N:ℝ)*(a+1)))^2 < 144*ℓ^2) :
    (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2)
      * ((N:ℝ) ^ (-(σ+2)) + (N:ℝ) ^ (-(σ+1)) / (σ+1))^2 < 144 * ℓ^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e2 := rpow_shift N hN σ 2
  have e1 := rpow_shift N hN σ 1
  push_cast at e1 e2
  rw [e1, e2]
  set ρ := (N:ℝ)^(-σ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 0 ≤ ρ1 := le_trans hρ0.le hρ
  have hσ1 : 0 < σ + 1 := by linarith
  have ha1 : 0 < a + 1 := by linarith
  have hB : ρ/(N:ℝ)^2 + ρ/(N:ℝ)^1/(σ+1) ≤ ρ1/(N:ℝ)^2 + ρ1/((N:ℝ)*(a+1)) := by
    have i1 : ρ/(N:ℝ)^2 ≤ ρ1/(N:ℝ)^2 := div_le_div_of_nonneg_right hρ (by positivity)
    have i2 : ρ/(N:ℝ)^1/(σ+1) ≤ ρ1/((N:ℝ)*(a+1)) := by
      rw [pow_one, div_div]
      exact div_le_div₀ hρ1 hρ (by positivity) (by nlinarith)
    linarith
  have hB0 : 0 ≤ ρ/(N:ℝ)^2 + ρ/(N:ℝ)^1/(σ+1) :=
    add_nonneg (div_nonneg hρ0.le (by positivity)) (div_nonneg (div_nonneg hρ0.le (by positivity)) hσ1.le)
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ h3 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e3 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ-1)^2+τ^2) ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2) := by
    apply mul_le_mul _ e3 (by positivity) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hP : 0 ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((1-a)^2+t1^2) := by positivity
  have := mul_le_mul hL hB2 (sq_nonneg _) hP
  linarith

theorem log4_encl : (13862943606/10000000000 : ℝ) < Real.log ((4:ℕ):ℝ) ∧ Real.log ((4:ℕ):ℝ) < 13862943616/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have e : Real.log ((4:ℕ):ℝ) = 2 * Real.log 2 := by
    rw [show ((4:ℕ):ℝ) = 2^2 by norm_num, Real.log_pow]; push_cast; ring
  rw [e]; constructor <;> linarith

theorem log6_encl : (17917594686/10000000000 : ℝ) < Real.log ((6:ℕ):ℝ) ∧ Real.log ((6:ℕ):ℝ) < 17917594698/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  have l3 := RCL.log3_encl
  have e : Real.log ((6:ℕ):ℝ) = Real.log 2 + Real.log 3 := by
    rw [show ((6:ℕ):ℝ) = 2*3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  rw [e]; constructor <;> linarith [l3.1, l3.2]

theorem log2_encl : (6931471803/10000000000 : ℝ) < Real.log ((2:ℕ):ℝ) ∧ Real.log ((2:ℕ):ℝ) < 6931471808/10000000000 := by
  have l0 := Real.log_two_gt_d9
  have l1 := Real.log_two_lt_d9
  push_cast; constructor <;> linarith

theorem log3n_encl : (10986122883/10000000000 : ℝ) < Real.log ((3:ℕ):ℝ) ∧ Real.log ((3:ℕ):ℝ) < 10986122890/10000000000 := by
  push_cast; exact RCL.log3_encl

theorem log5n_encl : (16094379118/10000000000 : ℝ) < Real.log ((5:ℕ):ℝ) ∧ Real.log ((5:ℕ):ℝ) < 16094379131/10000000000 := by
  push_cast; exact RCL.log5_encl
theorem K_box4 (N : ℕ) (hN : 0 < N) (σ τ a b t1 ρ1 ℓ : ℝ) (ha : 0 < a) (h1 : a ≤ σ) (h2 : σ ≤ b) (hb : b ≤ 1)
    (h3 : 0 ≤ τ) (h4 : τ ≤ t1) (hρ : (N:ℝ)^(-σ) ≤ ρ1)
    (hfin : (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2)
        *(ρ1/(N:ℝ)^4 + ρ1/((N:ℝ)^3*(a+3)))^2 < 518400*ℓ^2) :
    (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ+2)^2+τ^2)*((σ+3)^2+τ^2)*((σ-1)^2+τ^2)
      * ((N:ℝ) ^ (-(σ+4)) + (N:ℝ) ^ (-(σ+3)) / (σ+3))^2 < 518400 * ℓ^2 := by
  have hN' : (0:ℝ) < N := by exact_mod_cast hN
  have e4 := rpow_shift N hN σ 4
  have e3 := rpow_shift N hN σ 3
  push_cast at e3 e4
  rw [e3, e4]
  set ρ := (N:ℝ)^(-σ)
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : 0 ≤ ρ1 := le_trans hρ0.le hρ
  have hσ3 : 0 < σ + 3 := by linarith
  have hB : ρ/(N:ℝ)^4 + ρ/(N:ℝ)^3/(σ+3) ≤ ρ1/(N:ℝ)^4 + ρ1/((N:ℝ)^3*(a+3)) := by
    have i1 : ρ/(N:ℝ)^4 ≤ ρ1/(N:ℝ)^4 := div_le_div_of_nonneg_right hρ (by positivity)
    have i2 : ρ/(N:ℝ)^3/(σ+3) ≤ ρ1/((N:ℝ)^3*(a+3)) := by
      rw [div_div]
      exact div_le_div₀ hρ1 hρ (by positivity) (by nlinarith [pow_pos hN' 3])
    linarith
  have hB0 : 0 ≤ ρ/(N:ℝ)^4 + ρ/(N:ℝ)^3/(σ+3) :=
    add_nonneg (div_nonneg hρ0.le (by positivity)) (div_nonneg (div_nonneg hρ0.le (by positivity)) hσ3.le)
  have hB2 := pow_le_pow_left₀ hB0 hB 2
  have s1 : σ^2 ≤ b^2 := pow_le_pow_left₀ (by linarith) h2 2
  have s2 : τ^2 ≤ t1^2 := pow_le_pow_left₀ h3 h4 2
  have s3 : (σ+1)^2 ≤ (b+1)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s5 : (σ+2)^2 ≤ (b+2)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s6 : (σ+3)^2 ≤ (b+3)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have s4 : (1-σ)^2 ≤ (1-a)^2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
  have e5 : (σ-1)^2+τ^2 ≤ (1-a)^2+t1^2 := by
    have : (σ-1)^2 = (1-σ)^2 := by ring
    linarith
  have hL : (σ^2+τ^2)*((σ+1)^2+τ^2)*((σ+2)^2+τ^2)*((σ+3)^2+τ^2)*((σ-1)^2+τ^2) ≤
      (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2) := by
    apply mul_le_mul _ e5 (by positivity) (by positivity)
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    apply mul_le_mul _ (by linarith) (by positivity) (by positivity)
    exact mul_le_mul (by linarith) (by linarith) (by positivity) (by positivity)
  have hP : 0 ≤ (b^2+t1^2)*((b+1)^2+t1^2)*((b+2)^2+t1^2)*((b+3)^2+t1^2)*((1-a)^2+t1^2) := by positivity
  have := mul_le_mul hL hB2 (sq_nonneg _) hP
  linarith

/-- box bounds for the quadratic atoms σ², τ², στ. -/
theorem box_quad (σ τ a b t0 t1 : ℝ) (ha : 0 ≤ a) (h1 : a ≤ σ) (h2 : σ ≤ b) (ht : 0 ≤ t0) (h3 : t0 ≤ τ) (h4 : τ ≤ t1) :
    (a^2 ≤ σ^2 ∧ σ^2 ≤ b^2) ∧ (t0^2 ≤ τ^2 ∧ τ^2 ≤ t1^2) ∧ (a*t0 ≤ σ*τ ∧ σ*τ ≤ b*t1) := by
  refine ⟨⟨pow_le_pow_left₀ ha h1 2, pow_le_pow_left₀ (by linarith) h2 2⟩,
    ⟨pow_le_pow_left₀ ht h3 2, pow_le_pow_left₀ (by linarith) h4 2⟩,
    ⟨mul_le_mul h1 h3 ht (by linarith), mul_le_mul h2 h4 (by linarith) (by linarith)⟩⟩

def CERT4 (M : ℕ) (α β ℓ a b t0 t1 : ℝ) : Prop :=
  ∀ s : ℂ, a ≤ s.re → s.re ≤ b → t0 ≤ s.im → s.im ≤ t1 →
    (ℓ ≤ ∑ n ∈ Finset.range M, tproj α β (n+1) (s.re - 1) s.im s.re s.im
      + tproj α β (M+1) ((s.re - 1)/2 + ((M+1:ℕ):ℝ) + (s.re^2 - s.re - s.im^2)/(12*((M+1:ℕ):ℝ)))
          (s.im/2 + (2*s.re*s.im - s.im)/(12*((M+1:ℕ):ℝ))) s.re s.im) ∧
    ((s.re^2+s.im^2)*((s.re+1)^2+s.im^2)*((s.re+2)^2+s.im^2)*((s.re+3)^2+s.im^2)*((s.re-1)^2+s.im^2)
      * (((M+1:ℕ):ℝ) ^ (-(s.re+4)) + ((M+1:ℕ):ℝ) ^ (-(s.re+3)) / (s.re+3))^2 < 518400 * ℓ^2)

-- @@PRELUDE_END
theorem cs_0_6_0 : ((-31513049474041/50000000000000) ≤ Real.cos (9227/4096) ∧ Real.cos (9227/4096) ≤ (-15756520882047/25000000000000)) ∧ ((77638329983969/100000000000000) ≤ Real.sin (9227/4096) ∧ Real.sin (9227/4096) ≤ (38819174675519/50000000000000)) := by
  have h0 := trig_base (9227/16777216) (12499998109567/12500000000000) (49999992438269/50000000000000) (54997202961/100000000000000) (54997202963/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9227/16777216) (12499998109567/12500000000000) (49999992438269/50000000000000) (54997202961/100000000000000) (54997202963/100000000000000) (49999984876537/50000000000000) (99999969753079/100000000000000) (24999984876537/25000000000000) (49999969753079/50000000000000) (109994389287/100000000000000) (27498597323/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/16777216) = (9227/8388608) by norm_num] at h1
  have h2 := trig_dbl (9227/8388608) (24999984876537/25000000000000) (49999969753079/50000000000000) (109994389287/100000000000000) (27498597323/25000000000000) (24999969753083/25000000000000) (99999879012353/100000000000000) (12499969753083/12500000000000) (49999879012353/50000000000000) (109994322747/50000000000000) (43997729101/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/8388608) = (9227/4194304) by norm_num] at h2
  have h3 := trig_dbl (9227/4194304) (12499969753083/12500000000000) (49999879012353/50000000000000) (109994322747/50000000000000) (43997729101/20000000000000) (99999516049913/100000000000000) (49999758024999/50000000000000) (49999516049913/50000000000000) (24999758024999/25000000000000) (439976226351/100000000000000) (219988113187/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/4194304) = (9227/2097152) by norm_num] at h3
  have h4 := trig_dbl (9227/2097152) (49999516049913/50000000000000) (24999758024999/25000000000000) (439976226351/100000000000000) (219988113187/50000000000000) (4999903210451/5000000000000) (99998064209361/100000000000000) (2499903210451/2500000000000) (49998064209361/50000000000000) (21998598391/2500000000000) (879943935689/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/2097152) = (9227/1048576) by norm_num] at h4
  have h5 := trig_dbl (9227/1048576) (2499903210451/2500000000000) (49998064209361/50000000000000) (21998598391/2500000000000) (879943935689/100000000000000) (99992256985971/100000000000000) (12499032123417/12500000000000) (49992256985971/50000000000000) (6249032123417/6250000000000) (879909867889/50000000000000) (1759819735889/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/1048576) = (9227/524288) by norm_num] at h5
  have h6 := trig_dbl (9227/524288) (49992256985971/50000000000000) (6249032123417/6250000000000) (879909867889/50000000000000) (1759819735889/100000000000000) (49984515171027/50000000000000) (49984515173757/50000000000000) (24984515171027/25000000000000) (24984515173757/25000000000000) (3519094419199/100000000000000) (1759547209759/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/524288) = (9227/262144) by norm_num] at h6
  have h7 := trig_dbl (9227/262144) (24984515171027/25000000000000) (24984515173757/25000000000000) (3519094419199/100000000000000) (1759547209759/50000000000000) (24969039933251/25000000000000) (6242259984677/6250000000000) (12469039933251/12500000000000) (3117259984677/3125000000000) (351691471619/5000000000000) (7033829433787/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/262144) = (9227/131072) by norm_num] at h7
  have h8 := trig_dbl (9227/131072) (12469039933251/12500000000000) (3117259984677/3125000000000) (351691471619/5000000000000) (7033829433787/100000000000000) (19901050477697/20000000000000) (99505252475581/100000000000000) (9901050477697/10000000000000) (49505252475581/50000000000000) (14032816012163/100000000000000) (1754102002639/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/131072) = (9227/65536) by norm_num] at h8
  have h9 := trig_dbl (9227/65536) (9901050477697/10000000000000) (49505252475581/50000000000000) (14032816012163/100000000000000) (1754102002639/12500000000000) (98030800561903/100000000000000) (98030800906841/100000000000000) (48030800561903/50000000000000) (48030800906841/50000000000000) (6946980984033/25000000000000) (13893962001371/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/65536) = (9227/32768) by norm_num] at h9
  have h10 := trig_dbl (9227/32768) (48030800561903/50000000000000) (48030800906841/50000000000000) (6946980984033/25000000000000) (13893962001371/50000000000000) (23069578026173/25000000000000) (11534789178763/12500000000000) (10569578026173/12500000000000) (5284789178763/6250000000000) (53387049304227/100000000000000) (26693524907803/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/32768) = (9227/16384) by norm_num] at h10
  have h11 := trig_dbl (9227/16384) (10569578026173/12500000000000) (5284789178763/6250000000000) (53387049304227/100000000000000) (26693524907803/50000000000000) (71498226976869/100000000000000) (14299646291953/20000000000000) (21498226976869/50000000000000) (4299646291953/10000000000000) (90284573313307/100000000000000) (90284577008511/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/16384) = (9227/8192) by norm_num] at h11
  have h12 := trig_dbl (9227/8192) (21498226976869/50000000000000) (4299646291953/10000000000000) (90284573313307/100000000000000) (90284577008511/100000000000000) (18486950525959/100000000000000) (9243479117953/50000000000000) (-31513049474041/50000000000000) (-15756520882047/25000000000000) (77638329983969/100000000000000) (38819174675519/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/8192) = (9227/4096) by norm_num] at h12
  exact h12
theorem cs_1_6_0 : ((-22734929295289/25000000000000) ≤ Real.cos (14625/4096) ∧ Real.cos (14625/4096) ≤ (-22734925548951/25000000000000)) ∧ ((-41592917210857/100000000000000) ≤ Real.sin (14625/4096) ∧ Real.sin (14625/4096) ≤ (-4159287698151/10000000000000)) := by
  have h0 := trig_base (14625/16777216) (99999962005389/100000000000000) (24999990501349/25000000000000) (4358589097/5000000000000) (87171781947/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14625/16777216) (99999962005389/100000000000000) (24999990501349/25000000000000) (4358589097/5000000000000) (87171781947/100000000000000) (12499990501349/12500000000000) (99999924010807/100000000000000) (6249990501349/6250000000000) (49999924010807/50000000000000) (87171748819/50000000000000) (174343497653/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/16777216) = (14625/8388608) by norm_num] at h1
  have h2 := trig_dbl (14625/8388608) (6249990501349/6250000000000) (49999924010807/50000000000000) (87171748819/50000000000000) (174343497653/100000000000000) (49999848021699/50000000000000) (99999696043459/100000000000000) (24999848021699/25000000000000) (49999696043459/50000000000000) (348686465347/100000000000000) (174343232689/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/8388608) = (14625/4194304) by norm_num] at h2
  have h3 := trig_dbl (14625/4194304) (24999848021699/25000000000000) (49999696043459/50000000000000) (348686465347/100000000000000) (174343232689/50000000000000) (99998784177287/100000000000000) (24999696044383/25000000000000) (49998784177287/50000000000000) (12499696044383/12500000000000) (697368691271/100000000000000) (139473738267/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/4194304) = (14625/2097152) by norm_num] at h3
  have h4 := trig_dbl (14625/2097152) (49998784177287/50000000000000) (12499696044383/12500000000000) (697368691271/100000000000000) (139473738267/20000000000000) (24998784192069/25000000000000) (99995136769257/100000000000000) (12498784192069/12500000000000) (49995136769257/50000000000000) (697351733737/50000000000000) (139470346761/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/2097152) = (14625/1048576) by norm_num] at h4
  have h5 := trig_dbl (14625/1048576) (12498784192069/12500000000000) (49995136769257/50000000000000) (697351733737/50000000000000) (139470346761/10000000000000) (12497568502393/12500000000000) (99980548023069/100000000000000) (6247568502393/6250000000000) (49980548023069/50000000000000) (1394567812151/50000000000000) (2789135624629/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/1048576) = (14625/524288) by norm_num] at h5
  have h6 := trig_dbl (14625/524288) (6247568502393/6250000000000) (49980548023069/50000000000000) (1394567812151/50000000000000) (2789135624629/100000000000000) (49961103605879/50000000000000) (99922207227453/100000000000000) (24961103605879/25000000000000) (49922207227453/50000000000000) (5576101080093/100000000000000) (1115220216237/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/524288) = (14625/262144) by norm_num] at h6
  have h7 := trig_dbl (14625/262144) (24961103605879/25000000000000) (49922207227453/50000000000000) (5576101080093/100000000000000) (1115220216237/20000000000000) (24922267728937/25000000000000) (99689070978431/100000000000000) (12422267728937/12500000000000) (49689070978431/50000000000000) (2783712735541/25000000000000) (5567425473923/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/262144) = (14625/131072) by norm_num] at h7
  have h8 := trig_dbl (14625/131072) (12422267728937/12500000000000) (49689070978431/50000000000000) (2783712735541/25000000000000) (5567425473923/50000000000000) (98760150738809/100000000000000) (98760150987983/100000000000000) (48760150738809/50000000000000) (48760150987983/50000000000000) (11065607962029/50000000000000) (22131215963271/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/131072) = (14625/65536) by norm_num] at h8
  have h9 := trig_dbl (14625/65536) (48760150738809/50000000000000) (48760150987983/50000000000000) (11065607962029/50000000000000) (22131215963271/100000000000000) (19020418400571/20000000000000) (23775523243709/25000000000000) (9020418400571/10000000000000) (11275523243709/12500000000000) (43164856979607/100000000000000) (43164857276671/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/65536) = (14625/32768) by norm_num] at h9
  have h10 := trig_dbl (14625/32768) (9020418400571/10000000000000) (11275523243709/12500000000000) (43164856979607/100000000000000) (43164857276671/100000000000000) (81367948121359/100000000000000) (81367951628431/100000000000000) (31367948121359/50000000000000) (31367951628431/50000000000000) (19468253507843/25000000000000) (38936508122759/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/32768) = (14625/16384) by norm_num] at h10
  have h11 := trig_dbl (14625/16384) (31367948121359/50000000000000) (31367951628431/50000000000000) (19468253507843/25000000000000) (38936508122759/50000000000000) (3935792677377/10000000000000) (2459870973409/6250000000000) (-1064207322623/5000000000000) (-665129026591/3125000000000) (97708666567597/100000000000000) (48854340134989/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/16384) = (14625/8192) by norm_num] at h11
  have h12 := trig_dbl (14625/8192) (-1064207322623/5000000000000) (-665129026591/3125000000000) (97708666567597/100000000000000) (48854340134989/50000000000000) (2265070704711/50000000000000) (2265074451049/50000000000000) (-22734929295289/25000000000000) (-22734925548951/25000000000000) (-41592917210857/100000000000000) (-4159287698151/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/8192) = (14625/4096) by norm_num] at h12
  exact h12
theorem rcbox_6_0 : CERT4 2 (-10677/250000) (998987/1000000) (47092815023/500000000000) (1/2) (3/4) (3) (7/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (3/4) (3) (7/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 48 (148650889/250000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (3) (7/2) (9227/4096) (6933183437/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (9227/4096) _ _ _ _ (6933183437/40000000000) cs_0_6_0.1 cs_0_6_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-10677/250000) (998987/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (707106783/1000000000) _ _ _ _ (1503819/500000) (7035617/2000000) (16043/160000) (742739/2000000) (-2826877756683/1000000000000) (60467442077/1000000000000) (-97807374901/50000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 48 (54836417/125000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (3) (7/2) (14625/4096) (10988791029/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (14625/4096) _ _ _ _ (10988791029/40000000000) cs_1_6_0.1 cs_1_6_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-10677/250000) (998987/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (577350271/1000000000) _ _ _ _ (22185511/16000000) (1694171284723/1000000000000) (-1346976450521/500000000000) (-154025360243/62500000000) (-2006096930271/1000000000000) (86999064737/250000000000) (-478652435967/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (3/4) (7/2) (577350271/1000000000) (47092815023/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_6_1 : ((-31513049474041/50000000000000) ≤ Real.cos (9227/4096) ∧ Real.cos (9227/4096) ≤ (-15756520882047/25000000000000)) ∧ ((77638329983969/100000000000000) ≤ Real.sin (9227/4096) ∧ Real.sin (9227/4096) ≤ (38819174675519/50000000000000)) := by
  have h0 := trig_base (9227/16777216) (12499998109567/12500000000000) (49999992438269/50000000000000) (54997202961/100000000000000) (54997202963/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9227/16777216) (12499998109567/12500000000000) (49999992438269/50000000000000) (54997202961/100000000000000) (54997202963/100000000000000) (49999984876537/50000000000000) (99999969753079/100000000000000) (24999984876537/25000000000000) (49999969753079/50000000000000) (109994389287/100000000000000) (27498597323/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/16777216) = (9227/8388608) by norm_num] at h1
  have h2 := trig_dbl (9227/8388608) (24999984876537/25000000000000) (49999969753079/50000000000000) (109994389287/100000000000000) (27498597323/25000000000000) (24999969753083/25000000000000) (99999879012353/100000000000000) (12499969753083/12500000000000) (49999879012353/50000000000000) (109994322747/50000000000000) (43997729101/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/8388608) = (9227/4194304) by norm_num] at h2
  have h3 := trig_dbl (9227/4194304) (12499969753083/12500000000000) (49999879012353/50000000000000) (109994322747/50000000000000) (43997729101/20000000000000) (99999516049913/100000000000000) (49999758024999/50000000000000) (49999516049913/50000000000000) (24999758024999/25000000000000) (439976226351/100000000000000) (219988113187/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/4194304) = (9227/2097152) by norm_num] at h3
  have h4 := trig_dbl (9227/2097152) (49999516049913/50000000000000) (24999758024999/25000000000000) (439976226351/100000000000000) (219988113187/50000000000000) (4999903210451/5000000000000) (99998064209361/100000000000000) (2499903210451/2500000000000) (49998064209361/50000000000000) (21998598391/2500000000000) (879943935689/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/2097152) = (9227/1048576) by norm_num] at h4
  have h5 := trig_dbl (9227/1048576) (2499903210451/2500000000000) (49998064209361/50000000000000) (21998598391/2500000000000) (879943935689/100000000000000) (99992256985971/100000000000000) (12499032123417/12500000000000) (49992256985971/50000000000000) (6249032123417/6250000000000) (879909867889/50000000000000) (1759819735889/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/1048576) = (9227/524288) by norm_num] at h5
  have h6 := trig_dbl (9227/524288) (49992256985971/50000000000000) (6249032123417/6250000000000) (879909867889/50000000000000) (1759819735889/100000000000000) (49984515171027/50000000000000) (49984515173757/50000000000000) (24984515171027/25000000000000) (24984515173757/25000000000000) (3519094419199/100000000000000) (1759547209759/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/524288) = (9227/262144) by norm_num] at h6
  have h7 := trig_dbl (9227/262144) (24984515171027/25000000000000) (24984515173757/25000000000000) (3519094419199/100000000000000) (1759547209759/50000000000000) (24969039933251/25000000000000) (6242259984677/6250000000000) (12469039933251/12500000000000) (3117259984677/3125000000000) (351691471619/5000000000000) (7033829433787/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/262144) = (9227/131072) by norm_num] at h7
  have h8 := trig_dbl (9227/131072) (12469039933251/12500000000000) (3117259984677/3125000000000) (351691471619/5000000000000) (7033829433787/100000000000000) (19901050477697/20000000000000) (99505252475581/100000000000000) (9901050477697/10000000000000) (49505252475581/50000000000000) (14032816012163/100000000000000) (1754102002639/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/131072) = (9227/65536) by norm_num] at h8
  have h9 := trig_dbl (9227/65536) (9901050477697/10000000000000) (49505252475581/50000000000000) (14032816012163/100000000000000) (1754102002639/12500000000000) (98030800561903/100000000000000) (98030800906841/100000000000000) (48030800561903/50000000000000) (48030800906841/50000000000000) (6946980984033/25000000000000) (13893962001371/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/65536) = (9227/32768) by norm_num] at h9
  have h10 := trig_dbl (9227/32768) (48030800561903/50000000000000) (48030800906841/50000000000000) (6946980984033/25000000000000) (13893962001371/50000000000000) (23069578026173/25000000000000) (11534789178763/12500000000000) (10569578026173/12500000000000) (5284789178763/6250000000000) (53387049304227/100000000000000) (26693524907803/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/32768) = (9227/16384) by norm_num] at h10
  have h11 := trig_dbl (9227/16384) (10569578026173/12500000000000) (5284789178763/6250000000000) (53387049304227/100000000000000) (26693524907803/50000000000000) (71498226976869/100000000000000) (14299646291953/20000000000000) (21498226976869/50000000000000) (4299646291953/10000000000000) (90284573313307/100000000000000) (90284577008511/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/16384) = (9227/8192) by norm_num] at h11
  have h12 := trig_dbl (9227/8192) (21498226976869/50000000000000) (4299646291953/10000000000000) (90284573313307/100000000000000) (90284577008511/100000000000000) (18486950525959/100000000000000) (9243479117953/50000000000000) (-31513049474041/50000000000000) (-15756520882047/25000000000000) (77638329983969/100000000000000) (38819174675519/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9227/8192) = (9227/4096) by norm_num] at h12
  exact h12
theorem cs_1_6_1 : ((-22734929295289/25000000000000) ≤ Real.cos (14625/4096) ∧ Real.cos (14625/4096) ≤ (-22734925548951/25000000000000)) ∧ ((-41592917210857/100000000000000) ≤ Real.sin (14625/4096) ∧ Real.sin (14625/4096) ≤ (-4159287698151/10000000000000)) := by
  have h0 := trig_base (14625/16777216) (99999962005389/100000000000000) (24999990501349/25000000000000) (4358589097/5000000000000) (87171781947/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14625/16777216) (99999962005389/100000000000000) (24999990501349/25000000000000) (4358589097/5000000000000) (87171781947/100000000000000) (12499990501349/12500000000000) (99999924010807/100000000000000) (6249990501349/6250000000000) (49999924010807/50000000000000) (87171748819/50000000000000) (174343497653/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/16777216) = (14625/8388608) by norm_num] at h1
  have h2 := trig_dbl (14625/8388608) (6249990501349/6250000000000) (49999924010807/50000000000000) (87171748819/50000000000000) (174343497653/100000000000000) (49999848021699/50000000000000) (99999696043459/100000000000000) (24999848021699/25000000000000) (49999696043459/50000000000000) (348686465347/100000000000000) (174343232689/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/8388608) = (14625/4194304) by norm_num] at h2
  have h3 := trig_dbl (14625/4194304) (24999848021699/25000000000000) (49999696043459/50000000000000) (348686465347/100000000000000) (174343232689/50000000000000) (99998784177287/100000000000000) (24999696044383/25000000000000) (49998784177287/50000000000000) (12499696044383/12500000000000) (697368691271/100000000000000) (139473738267/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/4194304) = (14625/2097152) by norm_num] at h3
  have h4 := trig_dbl (14625/2097152) (49998784177287/50000000000000) (12499696044383/12500000000000) (697368691271/100000000000000) (139473738267/20000000000000) (24998784192069/25000000000000) (99995136769257/100000000000000) (12498784192069/12500000000000) (49995136769257/50000000000000) (697351733737/50000000000000) (139470346761/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/2097152) = (14625/1048576) by norm_num] at h4
  have h5 := trig_dbl (14625/1048576) (12498784192069/12500000000000) (49995136769257/50000000000000) (697351733737/50000000000000) (139470346761/10000000000000) (12497568502393/12500000000000) (99980548023069/100000000000000) (6247568502393/6250000000000) (49980548023069/50000000000000) (1394567812151/50000000000000) (2789135624629/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/1048576) = (14625/524288) by norm_num] at h5
  have h6 := trig_dbl (14625/524288) (6247568502393/6250000000000) (49980548023069/50000000000000) (1394567812151/50000000000000) (2789135624629/100000000000000) (49961103605879/50000000000000) (99922207227453/100000000000000) (24961103605879/25000000000000) (49922207227453/50000000000000) (5576101080093/100000000000000) (1115220216237/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/524288) = (14625/262144) by norm_num] at h6
  have h7 := trig_dbl (14625/262144) (24961103605879/25000000000000) (49922207227453/50000000000000) (5576101080093/100000000000000) (1115220216237/20000000000000) (24922267728937/25000000000000) (99689070978431/100000000000000) (12422267728937/12500000000000) (49689070978431/50000000000000) (2783712735541/25000000000000) (5567425473923/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/262144) = (14625/131072) by norm_num] at h7
  have h8 := trig_dbl (14625/131072) (12422267728937/12500000000000) (49689070978431/50000000000000) (2783712735541/25000000000000) (5567425473923/50000000000000) (98760150738809/100000000000000) (98760150987983/100000000000000) (48760150738809/50000000000000) (48760150987983/50000000000000) (11065607962029/50000000000000) (22131215963271/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/131072) = (14625/65536) by norm_num] at h8
  have h9 := trig_dbl (14625/65536) (48760150738809/50000000000000) (48760150987983/50000000000000) (11065607962029/50000000000000) (22131215963271/100000000000000) (19020418400571/20000000000000) (23775523243709/25000000000000) (9020418400571/10000000000000) (11275523243709/12500000000000) (43164856979607/100000000000000) (43164857276671/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/65536) = (14625/32768) by norm_num] at h9
  have h10 := trig_dbl (14625/32768) (9020418400571/10000000000000) (11275523243709/12500000000000) (43164856979607/100000000000000) (43164857276671/100000000000000) (81367948121359/100000000000000) (81367951628431/100000000000000) (31367948121359/50000000000000) (31367951628431/50000000000000) (19468253507843/25000000000000) (38936508122759/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/32768) = (14625/16384) by norm_num] at h10
  have h11 := trig_dbl (14625/16384) (31367948121359/50000000000000) (31367951628431/50000000000000) (19468253507843/25000000000000) (38936508122759/50000000000000) (3935792677377/10000000000000) (2459870973409/6250000000000) (-1064207322623/5000000000000) (-665129026591/3125000000000) (97708666567597/100000000000000) (48854340134989/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/16384) = (14625/8192) by norm_num] at h11
  have h12 := trig_dbl (14625/8192) (-1064207322623/5000000000000) (-665129026591/3125000000000) (97708666567597/100000000000000) (48854340134989/50000000000000) (2265070704711/50000000000000) (2265074451049/50000000000000) (-22734929295289/25000000000000) (-22734925548951/25000000000000) (-41592917210857/100000000000000) (-4159287698151/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14625/8192) = (14625/4096) by norm_num] at h12
  exact h12
theorem rcbox_6_1 : CERT4 2 (52499/1000000) (24963/25000) (486342562697/1000000000000) (3/4) (1) (3) (7/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (3/4) (1) (3) (7/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (3) (7/2) (9227/4096) (6933183437/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (9227/4096) _ _ _ _ (6933183437/40000000000) cs_0_6_1.1 cs_0_6_1.2 hx2.1 hx2.2
  have t2 := tproj_lb (52499/1000000) (24963/25000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (11929741/4000000) (174741/50000) (157497/1000000) (866753/2000000) (-140420220737/50000000000) (4748957539/50000000000) (-201676539879/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (3) (7/2) (14625/4096) (10988791029/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (14625/4096) _ _ _ _ (10988791029/40000000000) cs_1_6_1.1 cs_1_6_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (52499/1000000) (24963/25000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (418045487413/250000000000) (994430291667/500000000000) (-2664994041667/1000000000000) (-303599111111/125000000000) (-1177521761507/500000000000) (342967400693/1000000000000) (-882680368271/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (7/2) (438691339/1000000000) (486342562697/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_7_0 : ((-42828070872289/50000000000000) ≤ Real.cos (10647/4096) ∧ Real.cos (10647/4096) ≤ (-10707016607727/12500000000000)) ∧ ((1290112675809/2500000000000) ≤ Real.sin (10647/4096) ∧ Real.sin (10647/4096) ≤ (25802262598491/50000000000000)) := by
  have h0 := trig_base (10647/16777216) (19999995972693/20000000000000) (99999979863467/100000000000000) (63461061031/100000000000000) (31730530517/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (10647/16777216) (19999995972693/20000000000000) (99999979863467/100000000000000) (63461061031/100000000000000) (31730530517/50000000000000) (49999979863467/50000000000000) (99999959726939/100000000000000) (24999979863467/25000000000000) (49999959726939/50000000000000) (15865262063/12500000000000) (126922096511/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/16777216) = (10647/8388608) by norm_num] at h1
  have h2 := trig_dbl (10647/8388608) (24999979863467/25000000000000) (49999959726939/50000000000000) (15865262063/12500000000000) (126922096511/100000000000000) (499999194539/500000000000) (99999838907821/100000000000000) (249999194539/250000000000) (49999838907821/50000000000000) (126921994273/50000000000000) (253843988561/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/8388608) = (10647/4194304) by norm_num] at h2
  have h3 := trig_dbl (10647/4194304) (249999194539/250000000000) (49999838907821/50000000000000) (126921994273/50000000000000) (253843988561/100000000000000) (49999677816119/50000000000000) (99999355632323/100000000000000) (24999677816119/25000000000000) (49999355632323/50000000000000) (2538431707/500000000000) (507686341431/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/4194304) = (10647/2097152) by norm_num] at h3
  have h4 := trig_dbl (10647/2097152) (24999677816119/25000000000000) (49999355632323/50000000000000) (2538431707/500000000000) (507686341431/100000000000000) (2499935563639/2500000000000) (99997422545901/100000000000000) (1249935563639/1250000000000) (49997422545901/50000000000000) (1015359597331/100000000000000) (253839899349/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/2097152) = (10647/1048576) by norm_num] at h4
  have h5 := trig_dbl (10647/1048576) (1249935563639/1250000000000) (49997422545901/50000000000000) (1015359597331/100000000000000) (253839899349/25000000000000) (9998969044797/10000000000000) (19997938089867/20000000000000) (4998969044797/5000000000000) (9997938089867/10000000000000) (2030614512937/100000000000000) (1015307256541/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/1048576) = (10647/524288) by norm_num] at h5
  have h6 := trig_dbl (10647/524288) (4998969044797/5000000000000) (9997938089867/10000000000000) (2030614512937/100000000000000) (1015307256541/50000000000000) (49979383021677/50000000000000) (49979383024407/50000000000000) (24979383021677/25000000000000) (24979383024407/25000000000000) (812078327367/20000000000000) (1015097909309/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/524288) = (10647/262144) by norm_num] at h6
  have h7 := trig_dbl (10647/262144) (24979383021677/25000000000000) (24979383024407/25000000000000) (812078327367/20000000000000) (1015097909309/25000000000000) (99835132182983/100000000000000) (49917566102403/50000000000000) (49835132182983/50000000000000) (24917566102403/25000000000000) (8114086233161/100000000000000) (162281724697/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/262144) = (10647/131072) by norm_num] at h7
  have h8 := trig_dbl (10647/131072) (49835132182983/50000000000000) (24917566102403/25000000000000) (8114086233161/100000000000000) (162281724697/2000000000000) (19868323197563/20000000000000) (4967080803741/5000000000000) (9868323197563/10000000000000) (2467080803741/2500000000000) (4043665599737/25000000000000) (8087331204699/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/131072) = (10647/65536) by norm_num] at h8
  have h9 := trig_dbl (10647/65536) (9868323197563/10000000000000) (2467080803741/2500000000000) (4043665599737/25000000000000) (8087331204699/50000000000000) (2434595068289/2500000000000) (48691901537499/50000000000000) (1184595068289/1250000000000) (23691901537499/25000000000000) (31923359232857/100000000000000) (15961679654887/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/65536) = (10647/32768) by norm_num] at h9
  have h10 := trig_dbl (10647/32768) (1184595068289/1250000000000) (23691901537499/25000000000000) (31923359232857/100000000000000) (15961679654887/50000000000000) (17961798090427/20000000000000) (11226123969251/12500000000000) (7961798090427/10000000000000) (4976123969251/6250000000000) (1890812695523/3125000000000) (6050600684107/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/32768) = (10647/16384) by norm_num] at h10
  have h11 := trig_dbl (10647/16384) (7961798090427/10000000000000) (4976123969251/6250000000000) (1890812695523/3125000000000) (6050600684107/10000000000000) (63390228832727/100000000000000) (15847558244707/25000000000000) (13390228832727/50000000000000) (3347558244707/12500000000000) (1505426890857/1562500000000) (19269465019233/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/16384) = (10647/8192) by norm_num] at h11
  have h12 := trig_dbl (10647/8192) (13390228832727/50000000000000) (3347558244707/12500000000000) (1505426890857/1562500000000) (19269465019233/20000000000000) (7171929127711/100000000000000) (1792983392273/25000000000000) (-42828070872289/50000000000000) (-10707016607727/12500000000000) (1290112675809/2500000000000) (25802262598491/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(10647/8192) = (10647/4096) by norm_num] at h12
  exact h12
theorem cs_1_7_0 : ((-27922500335283/50000000000000) ≤ Real.cos (16875/4096) ∧ Real.cos (16875/4096) ≤ (-27922482318711/50000000000000)) ∧ ((-82953855496459/100000000000000) ≤ Real.sin (16875/4096) ∧ Real.sin (16875/4096) ≤ (-82953803307661/100000000000000)) := by
  have h0 := trig_base (16875/33554432) (19999997470773/20000000000000) (99999987353867/100000000000000) (12572854227/25000000000000) (5029141691/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (16875/33554432) (19999997470773/20000000000000) (99999987353867/100000000000000) (12572854227/25000000000000) (5029141691/10000000000000) (99999974707731/100000000000000) (12499996838467/12500000000000) (49999974707731/50000000000000) (6249996838467/6250000000000) (12572852637/12500000000000) (100582821101/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/33554432) = (16875/16777216) by norm_num] at h1
  have h2 := trig_dbl (16875/16777216) (49999974707731/50000000000000) (6249996838467/6250000000000) (12572852637/12500000000000) (100582821101/100000000000000) (99999898830949/100000000000000) (9999989883097/10000000000000) (49999898830949/50000000000000) (4999989883097/5000000000000) (201165540433/100000000000000) (50291385111/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/16777216) = (16875/8388608) by norm_num] at h2
  have h3 := trig_dbl (16875/8388608) (49999898830949/50000000000000) (4999989883097/5000000000000) (201165540433/100000000000000) (50291385111/25000000000000) (19999919064841/20000000000000) (9999959532429/10000000000000) (9999919064841/10000000000000) (4999959532429/5000000000000) (100582566699/25000000000000) (20116513341/5000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/8388608) = (16875/4194304) by norm_num] at h3
  have h4 := trig_dbl (16875/4194304) (9999919064841/10000000000000) (4999959532429/5000000000000) (100582566699/25000000000000) (20116513341/5000000000000) (9999838130337/10000000000000) (99998381303711/100000000000000) (4999838130337/5000000000000) (49998381303711/50000000000000) (804654021059/100000000000000) (804654021109/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/4194304) = (16875/2097152) by norm_num] at h4
  have h5 := trig_dbl (16875/2097152) (4999838130337/5000000000000) (49998381303711/50000000000000) (804654021059/100000000000000) (804654021109/100000000000000) (99993525318287/100000000000000) (24998381329913/25000000000000) (49993525318287/50000000000000) (12498381329913/12500000000000) (1609255942487/100000000000000) (1609255942599/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/2097152) = (16875/1048576) by norm_num] at h5
  have h6 := trig_dbl (16875/1048576) (49993525318287/50000000000000) (12498381329913/12500000000000) (1609255942487/100000000000000) (1609255942599/100000000000000) (12496762868751/12500000000000) (24993525738867/25000000000000) (6246762868751/6250000000000) (12493525738867/12500000000000) (3218095108173/100000000000000) (643619021697/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/1048576) = (16875/524288) by norm_num] at h6
  have h7 := trig_dbl (16875/524288) (6246762868751/6250000000000) (12493525738867/12500000000000) (3218095108173/100000000000000) (643619021697/20000000000000) (99896438626319/100000000000000) (99896438648149/100000000000000) (49896438626319/50000000000000) (49896438648149/50000000000000) (128657132991/2000000000000) (6432856650877/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/524288) = (16875/262144) by norm_num] at h7
  have h8 := trig_dbl (16875/262144) (49896438626319/50000000000000) (49896438648149/50000000000000) (128657132991/2000000000000) (6432856650877/100000000000000) (248965458759/250000000000) (4979309179537/5000000000000) (123965458759/125000000000) (2479309179537/2500000000000) (12839065480247/100000000000000) (12839065488513/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/262144) = (16875/131072) by norm_num] at h8
  have h9 := trig_dbl (16875/131072) (123965458759/125000000000) (2479309179537/2500000000000) (12839065480247/100000000000000) (12839065488513/100000000000000) (98351583778107/100000000000000) (98351584123783/100000000000000) (48351583778107/50000000000000) (48351584123783/50000000000000) (2546561027673/10000000000000) (12732805168939/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/131072) = (16875/65536) by norm_num] at h9
  have h10 := trig_dbl (16875/65536) (48351583778107/50000000000000) (48351584123783/50000000000000) (2546561027673/10000000000000) (12732805168939/50000000000000) (93515026154051/100000000000000) (93515027491171/100000000000000) (43515026154051/50000000000000) (43515027491171/50000000000000) (49252103550237/100000000000000) (6156513002577/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/65536) = (16875/32768) by norm_num] at h10
  have h11 := trig_dbl (16875/32768) (43515026154051/50000000000000) (43515027491171/50000000000000) (49252103550237/100000000000000) (6156513002577/12500000000000) (75742300047509/100000000000000) (15148460940459/20000000000000) (25742300047509/50000000000000) (5148460940459/10000000000000) (85728262965223/100000000000000) (17145653283641/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/32768) = (16875/16384) by norm_num] at h11
  have h12 := trig_dbl (16875/16384) (25742300047509/50000000000000) (5148460940459/10000000000000) (85728262965223/100000000000000) (17145653283641/20000000000000) (26506640469439/100000000000000) (3313331256929/12500000000000) (-23493359530561/50000000000000) (-2936668743071/6250000000000) (882737067121/1000000000000) (88273726229479/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/16384) = (16875/8192) by norm_num] at h12
  have h13 := trig_dbl (16875/8192) (-23493359530561/50000000000000) (-2936668743071/6250000000000) (882737067121/1000000000000) (88273726229479/100000000000000) (22077499664717/100000000000000) (22077517681289/100000000000000) (-27922500335283/50000000000000) (-27922482318711/50000000000000) (-82953855496459/100000000000000) (-82953803307661/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16875/8192) = (16875/4096) by norm_num] at h13
  exact h13
theorem rcbox_7_0 : CERT4 2 (-1187/10000) (992829/1000000) (228640287921/1000000000000) (1/2) (1) (7/2) (4) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (7/2) (4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (7/2) (4) (10647/4096) (6934004133/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (10647/4096) _ _ _ _ (6934004133/40000000000) cs_0_7_0.1 cs_0_7_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-1187/10000) (992829/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (6949803/2000000) (2015333/500000) (-1187/2500) (161929/2000000) (-207561467489/50000000000) (-163662457347/500000000000) (-791704024611/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (7/2) (4) (16875/4096) (10989201513/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (16875/4096) _ _ _ _ (10989201513/40000000000) cs_1_7_0.1 cs_1_7_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-1187/10000) (992829/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (710870861111/500000000000) (364625438889/200000000000) (-180702390191/62500000000) (-2489852770833/1000000000000) (-1518993197053/1000000000000) (1381390224257/1000000000000) (-15889022727/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (4) (577350271/1000000000) (228640287921/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_6_0
#print axioms EM.rcbox_6_1
#print axioms EM.rcbox_7_0
