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
theorem cs_0_11_0 : ((-33223834666733/50000000000000) ≤ Real.cos (16325/4096) ∧ Real.cos (16325/4096) ≤ (-33223817886793/50000000000000)) ∧ ((-74730937480887/100000000000000) ≤ Real.sin (16325/4096) ∧ Real.sin (16325/4096) ≤ (-4670680259037/6250000000000)) := by
  have h0 := trig_base (16325/16777216) (49999976329543/50000000000000) (12499994082387/12500000000000) (24326141809/25000000000000) (48652283623/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (16325/16777216) (49999976329543/50000000000000) (12499994082387/12500000000000) (24326141809/25000000000000) (48652283623/50000000000000) (49999952659097/50000000000000) (19999981063643/20000000000000) (24999952659097/25000000000000) (9999981063643/10000000000000) (97304521171/50000000000000) (194609042363/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/16777216) = (16325/8388608) by norm_num] at h1
  have h2 := trig_dbl (16325/8388608) (24999952659097/25000000000000) (9999981063643/10000000000000) (97304521171/50000000000000) (194609042363/100000000000000) (49999810636567/50000000000000) (99999621273219/100000000000000) (24999810636567/25000000000000) (49999621273219/50000000000000) (194608673823/50000000000000) (389217347689/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/8388608) = (16325/4194304) by norm_num] at h2
  have h3 := trig_dbl (16325/4194304) (24999810636567/25000000000000) (49999621273219/50000000000000) (194608673823/50000000000000) (389217347689/100000000000000) (99998485098273/100000000000000) (49999242549307/50000000000000) (49998485098273/50000000000000) (24999242549307/25000000000000) (778428799009/100000000000000) (778428799097/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/4194304) = (16325/2097152) by norm_num] at h3
  have h4 := trig_dbl (16325/2097152) (49998485098273/50000000000000) (24999242549307/25000000000000) (778428799009/100000000000000) (778428799097/100000000000000) (99993940484889/100000000000000) (49996970243127/50000000000000) (49993940484889/50000000000000) (24996970243127/25000000000000) (389202607073/25000000000000) (4865032589/312500000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/2097152) = (16325/1048576) by norm_num] at h4
  have h5 := trig_dbl (16325/1048576) (49993940484889/50000000000000) (24996970243127/25000000000000) (389202607073/25000000000000) (4865032589/312500000000) (12496970426033/12500000000000) (3999030536549/4000000000000) (6246970426033/6250000000000) (1999030536549/2000000000000) (3113243515931/100000000000000) (3113243516393/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/1048576) = (16325/524288) by norm_num] at h5
  have h6 := trig_dbl (16325/524288) (6246970426033/6250000000000) (1999030536549/2000000000000) (3113243515931/100000000000000) (3113243516393/100000000000000) (99903077129551/100000000000000) (19980615430277/20000000000000) (49903077129551/50000000000000) (9980615430277/10000000000000) (6223468855379/100000000000000) (6223468856983/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/524288) = (16325/262144) by norm_num] at h6
  have h7 := trig_dbl (16325/262144) (49903077129551/50000000000000) (9980615430277/10000000000000) (6223468855379/100000000000000) (6223468856983/100000000000000) (24903171069979/25000000000000) (24903171091771/25000000000000) (12403171069979/12500000000000) (12403171091771/12500000000000) (12422809852133/100000000000000) (12422809860771/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/262144) = (16325/131072) by norm_num] at h7
  have h8 := trig_dbl (16325/131072) (12403171069979/12500000000000) (12403171091771/12500000000000) (12422809852133/100000000000000) (12422809860771/100000000000000) (12307092207293/12500000000000) (98456738004317/100000000000000) (6057092207293/6250000000000) (48456738004317/50000000000000) (6163289430633/25000000000000) (2465315778299/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/131072) = (16325/65536) by norm_num] at h8
  have h9 := trig_dbl (16325/65536) (6057092207293/6250000000000) (48456738004317/50000000000000) (6163289430633/25000000000000) (2465315778299/10000000000000) (46961108489791/50000000000000) (93922218320761/100000000000000) (21961108489791/25000000000000) (43922218320761/50000000000000) (2389223192421/5000000000000) (23892232153389/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/65536) = (16325/32768) by norm_num] at h9
  have h10 := trig_dbl (16325/32768) (21961108489791/25000000000000) (43922218320761/50000000000000) (2389223192421/5000000000000) (23892232153389/50000000000000) (77166445776059/100000000000000) (9645806311083/12500000000000) (27166445776059/50000000000000) (3395806311083/6250000000000) (83951983576131/100000000000000) (83951986944917/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/32768) = (16325/16384) by norm_num] at h10
  have h11 := trig_dbl (16325/16384) (27166445776059/50000000000000) (3395806311083/6250000000000) (83951983576131/100000000000000) (83951986944917/100000000000000) (14760315522071/50000000000000) (14760320643061/50000000000000) (-10239684477929/25000000000000) (-10239679356939/25000000000000) (45613540192271/50000000000000) (91227099870563/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/16384) = (16325/8192) by norm_num] at h11
  have h12 := trig_dbl (16325/8192) (-10239684477929/25000000000000) (-10239679356939/25000000000000) (45613540192271/50000000000000) (91227099870563/100000000000000) (16776165333267/100000000000000) (16776182113207/100000000000000) (-33223834666733/50000000000000) (-33223817886793/50000000000000) (-74730937480887/100000000000000) (-4670680259037/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(16325/8192) = (16325/4096) by norm_num] at h12
  exact h12
theorem cs_1_11_0 : ((12492795297277/12500000000000) ≤ Real.cos (25875/4096) ∧ Real.cos (25875/4096) ≤ (4997118221097/5000000000000)) ∧ ((1697335549789/50000000000000) ≤ Real.sin (25875/4096) ∧ Real.sin (25875/4096) ≤ (3394731635161/100000000000000)) := by
  have h0 := trig_base (25875/33554432) (99999970267531/100000000000000) (6249998141721/6250000000000) (77113501533/100000000000000) (38556750769/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (25875/33554432) (99999970267531/100000000000000) (6249998141721/6250000000000) (77113501533/100000000000000) (38556750769/50000000000000) (9999994053507/10000000000000) (99999940535081/100000000000000) (4999994053507/5000000000000) (49999940535081/50000000000000) (15422695721/10000000000000) (154226957221/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/33554432) = (25875/16777216) by norm_num] at h1
  have h2 := trig_dbl (25875/16777216) (4999994053507/5000000000000) (49999940535081/50000000000000) (15422695721/10000000000000) (154226957221/100000000000000) (99999762140421/100000000000000) (49999881070233/50000000000000) (49999762140421/50000000000000) (24999881070233/25000000000000) (38556693447/12500000000000) (308453547599/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/16777216) = (25875/8388608) by norm_num] at h2
  have h3 := trig_dbl (25875/8388608) (49999762140421/50000000000000) (24999881070233/25000000000000) (38556693447/12500000000000) (308453547599/100000000000000) (99999048563947/100000000000000) (3124970267629/3125000000000) (49999048563947/50000000000000) (1562470267629/1562500000000) (308452080203/50000000000000) (308452080227/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/8388608) = (25875/4194304) by norm_num] at h3
  have h4 := trig_dbl (25875/4194304) (49999048563947/50000000000000) (1562470267629/1562500000000) (308452080203/50000000000000) (308452080227/50000000000000) (99996194291997/100000000000000) (49998097146361/50000000000000) (49996194291997/50000000000000) (24998097146361/25000000000000) (1233784843017/100000000000000) (1233784843119/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/4194304) = (25875/2097152) by norm_num] at h4
  have h5 := trig_dbl (25875/2097152) (49996194291997/50000000000000) (24998097146361/25000000000000) (1233784843017/100000000000000) (1233784843119/100000000000000) (24996194436831/25000000000000) (3999391110009/4000000000000) (12496194436831/12500000000000) (1999391110009/2000000000000) (2467381869039/100000000000000) (15421136683/625000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/2097152) = (25875/1048576) by norm_num] at h5
  have h6 := trig_dbl (25875/1048576) (12496194436831/12500000000000) (1999391110009/2000000000000) (2467381869039/100000000000000) (15421136683/625000000000) (3997564810319/4000000000000) (12492390033697/12500000000000) (1997564810319/2000000000000) (6242390033697/6250000000000) (4933261373667/100000000000000) (1233315343609/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/1048576) = (25875/524288) by norm_num] at h6
  have h7 := trig_dbl (25875/524288) (1997564810319/2000000000000) (6242390033697/6250000000000) (4933261373667/100000000000000) (1233315343609/25000000000000) (99756629285619/100000000000000) (24354645833/24414062500) (49756629285619/50000000000000) (12147614583/12207031250) (9854509320143/100000000000000) (9854509323969/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/524288) = (25875/262144) by norm_num] at h7
  have h8 := trig_dbl (25875/262144) (49756629285619/50000000000000) (12147614583/12207031250) (9854509320143/100000000000000) (9854509323969/100000000000000) (4951444315733/5000000000000) (19805777299831/20000000000000) (2451444315733/2500000000000) (9805777299831/10000000000000) (19613086681361/100000000000000) (9806543353623/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/262144) = (25875/131072) by norm_num] at h8
  have h9 := trig_dbl (25875/131072) (2451444315733/2500000000000) (9805777299831/10000000000000) (19613086681361/100000000000000) (9806543353623/50000000000000) (48076633865117/50000000000000) (96153268453881/100000000000000) (23076633865117/25000000000000) (46153268453881/50000000000000) (48080389859/125000000000) (19232156041353/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/131072) = (25875/65536) by norm_num] at h9
  have h10 := trig_dbl (25875/65536) (23076633865117/25000000000000) (46153268453881/50000000000000) (48080389859/125000000000) (19232156041353/50000000000000) (42602482443573/50000000000000) (85204967559041/100000000000000) (17602482443573/25000000000000) (35204967559041/50000000000000) (35505073691783/50000000000000) (1775253721447/2500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/65536) = (25875/32768) by norm_num] at h10
  have h11 := trig_dbl (25875/32768) (17602482443573/25000000000000) (35204967559041/50000000000000) (35505073691783/50000000000000) (1775253721447/2500000000000) (49575582108207/100000000000000) (24787794816663/50000000000000) (-424417891793/50000000000000) (-212205183337/25000000000000) (4999819490539/5000000000000) (49998199738087/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/32768) = (25875/16384) by norm_num] at h11
  have h12 := trig_dbl (25875/16384) (-424417891793/50000000000000) (-212205183337/25000000000000) (4999819490539/5000000000000) (49998199738087/50000000000000) (7204966373/100000000000000) (2305671/32000000000) (-49992795033627/50000000000000) (-15997694329/16000000000) (-1697610442103/100000000000000) (-848790089313/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/16384) = (25875/8192) by norm_num] at h12
  have h13 := trig_dbl (25875/8192) (-49992795033627/50000000000000) (-15997694329/16000000000) (-1697610442103/100000000000000) (-848790089313/50000000000000) (24992795297277/25000000000000) (9997118221097/10000000000000) (12492795297277/12500000000000) (4997118221097/5000000000000) (1697335549789/50000000000000) (3394731635161/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25875/8192) = (25875/4096) by norm_num] at h13
  exact h13
theorem rcbox_11_0 : CERT4 2 (-363259/1000000) (931581/1000000) (75960304557/31250000000) (1/2) (1) (11/2) (6) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (11/2) (6) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (11/2) (6) (16325/4096) (6931495267/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (16325/4096) _ _ _ _ (6931495267/40000000000) cs_0_11_0.1 cs_0_11_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-363259/1000000) (931581/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (10247391/2000000) (11542231/2000000) (-1089777/500000) (-766067/500000) (-604354154829/125000000000) (219869448811/250000000000) (-699214665799/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (11/2) (6) (25875/4096) (10990843449/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (25875/4096) _ _ _ _ (10990843449/40000000000) cs_1_11_0.1 cs_1_11_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-363259/1000000) (931581/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (1777309215277/1000000000000) (463365176389/200000000000) (-3162276354167/1000000000000) (-8392831/3200000) (643965816437/500000000000) (-195250580913/200000000000) (5194645451/50000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (6) (577350271/1000000000) (75960304557/31250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_12_0 : ((-231891310967/625000000000) ≤ Real.cos (17745/4096) ∧ Real.cos (17745/4096) ≤ (-2318910711801/6250000000000)) ∧ ((-46431137790677/50000000000000) ≤ Real.sin (17745/4096) ∧ Real.sin (17745/4096) ≤ (-11607778175673/12500000000000)) := by
  have h0 := trig_base (17745/33554432) (19999997203259/20000000000000) (99999986016297/100000000000000) (52884218611/100000000000000) (52884218613/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (17745/33554432) (19999997203259/20000000000000) (99999986016297/100000000000000) (52884218611/100000000000000) (52884218613/100000000000000) (99999972032591/100000000000000) (24999993008149/25000000000000) (49999972032591/50000000000000) (12499993008149/12500000000000) (105768422431/100000000000000) (26442105609/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/33554432) = (17745/16777216) by norm_num] at h1
  have h2 := trig_dbl (17745/16777216) (49999972032591/50000000000000) (12499993008149/12500000000000) (105768422431/100000000000000) (26442105609/25000000000000) (19999977626079/20000000000000) (6249993008151/6250000000000) (9999977626079/10000000000000) (3124993008151/3125000000000) (211536726539/100000000000000) (4230734531/2000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/16777216) = (17745/8388608) by norm_num] at h2
  have h3 := trig_dbl (17745/8388608) (9999977626079/10000000000000) (3124993008151/3125000000000) (211536726539/100000000000000) (4230734531/2000000000000) (624997203263/625000000000) (19999910504433/20000000000000) (312497203263/312500000000) (9999910504433/10000000000000) (3305253957/781250000000) (423072506519/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/8388608) = (17745/4194304) by norm_num] at h3
  have h4 := trig_dbl (17745/4194304) (312497203263/312500000000) (9999910504433/10000000000000) (3305253957/781250000000) (423072506519/100000000000000) (99998210096329/100000000000000) (9999821009667/10000000000000) (49998210096329/50000000000000) (4999821009667/5000000000000) (846137440367/100000000000000) (26441795013/3125000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/4194304) = (17745/2097152) by norm_num] at h4
  have h5 := trig_dbl (17745/2097152) (49998210096329/50000000000000) (4999821009667/5000000000000) (846137440367/100000000000000) (26441795013/3125000000000) (49996420256733/50000000000000) (99992840514831/100000000000000) (24996420256733/25000000000000) (49992840514831/50000000000000) (1692214300553/100000000000000) (211526787583/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/2097152) = (17745/1048576) by norm_num] at h5
  have h6 := trig_dbl (17745/1048576) (24996420256733/25000000000000) (49992840514831/50000000000000) (1692214300553/100000000000000) (211526787583/12500000000000) (99971364104193/100000000000000) (49985682054827/50000000000000) (49971364104193/50000000000000) (24985682054827/25000000000000) (1691971992843/50000000000000) (3383943986001/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/1048576) = (17745/524288) by norm_num] at h6
  have h7 := trig_dbl (17745/524288) (49971364104193/50000000000000) (24985682054827/25000000000000) (1691971992843/50000000000000) (3383943986001/100000000000000) (99885489217353/100000000000000) (19977097847837/20000000000000) (49885489217353/50000000000000) (9977097847837/10000000000000) (1691002970169/25000000000000) (3382005941023/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/524288) = (17745/262144) by norm_num] at h7
  have h8 := trig_dbl (17745/262144) (49885489217353/50000000000000) (9977097847837/10000000000000) (1691002970169/25000000000000) (3382005941023/50000000000000) (19908496275637/20000000000000) (49771240732657/50000000000000) (9908496275637/10000000000000) (24771240732657/25000000000000) (674852083479/5000000000000) (6748520839111/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/262144) = (17745/131072) by norm_num] at h8
  have h9 := trig_dbl (17745/131072) (9908496275637/10000000000000) (24771240732657/25000000000000) (674852083479/5000000000000) (6748520839111/50000000000000) (12272287305539/12500000000000) (2454457469741/2500000000000) (6022287305539/6250000000000) (1204457469741/1250000000000) (2674707742303/10000000000000) (6686769371799/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/131072) = (17745/65536) by norm_num] at h9
  have h10 := trig_dbl (17745/65536) (6022287305539/6250000000000) (1204457469741/1250000000000) (2674707742303/10000000000000) (6686769371799/25000000000000) (92845937639567/100000000000000) (46422969485277/50000000000000) (42845937639567/50000000000000) (21422969485277/25000000000000) (25772573571997/50000000000000) (6443143454639/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/65536) = (17745/32768) by norm_num] at h10
  have h11 := trig_dbl (17745/32768) (42845937639567/50000000000000) (21422969485277/25000000000000) (25772573571997/50000000000000) (6443143454639/12500000000000) (36715487444273/50000000000000) (36715489725369/50000000000000) (11715487444273/25000000000000) (11715489725369/25000000000000) (44170003203077/50000000000000) (22085002498879/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/32768) = (17745/16384) by norm_num] at h11
  have h12 := trig_dbl (17745/16384) (11715487444273/25000000000000) (11715489725369/25000000000000) (44170003203077/50000000000000) (22085002498879/25000000000000) (10980211684553/50000000000000) (21960431920837/100000000000000) (-14019788315447/25000000000000) (-28039568079163/50000000000000) (82795698870263/100000000000000) (82795718355317/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/16384) = (17745/8192) by norm_num] at h12
  have h13 := trig_dbl (17745/8192) (-14019788315447/25000000000000) (-28039568079163/50000000000000) (82795698870263/100000000000000) (82795718355317/100000000000000) (393108689033/1250000000000) (3931089288199/12500000000000) (-231891310967/625000000000) (-2318910711801/6250000000000) (-46431137790677/50000000000000) (-11607778175673/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17745/8192) = (17745/4096) by norm_num] at h13
  exact h13
theorem cs_1_12_0 : ((20870009753583/25000000000000) ≤ Real.cos (7031/1024) ∧ Real.cos (7031/1024) ≤ (41740040136367/50000000000000)) ∧ ((27527599071917/50000000000000) ≤ Real.sin (7031/1024) ∧ Real.sin (7031/1024) ≤ (3440955132893/6250000000000)) := by
  have h0 := trig_base (7031/8388608) (12499995609293/12500000000000) (99999964874351/100000000000000) (41908020833/50000000000000) (83816041673/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7031/8388608) (12499995609293/12500000000000) (99999964874351/100000000000000) (41908020833/50000000000000) (83816041673/100000000000000) (999999297487/1000000000000) (19999985949743/20000000000000) (499999297487/500000000000) (9999985949743/10000000000000) (3352640489/2000000000000) (33526404893/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/8388608) = (7031/4194304) by norm_num] at h1
  have h2 := trig_dbl (7031/4194304) (499999297487/500000000000) (9999985949743/10000000000000) (3352640489/2000000000000) (33526404893/20000000000000) (99999718994997/100000000000000) (49999859497529/50000000000000) (49999718994997/50000000000000) (24999859497529/25000000000000) (67052715569/20000000000000) (83815894469/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/4194304) = (7031/2097152) by norm_num] at h2
  have h3 := trig_dbl (7031/2097152) (49999718994997/50000000000000) (24999859497529/25000000000000) (67052715569/20000000000000) (83815894469/25000000000000) (49999437991573/50000000000000) (99998875983391/100000000000000) (24999437991573/25000000000000) (49998875983391/50000000000000) (33526169363/5000000000000) (167630846831/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/2097152) = (7031/1048576) by norm_num] at h3
  have h4 := trig_dbl (7031/1048576) (24999437991573/25000000000000) (49998875983391/50000000000000) (33526169363/5000000000000) (167630846831/25000000000000) (1249943799789/1250000000000) (99995503984101/100000000000000) (624943799789/625000000000) (49995503984101/50000000000000) (167627078417/12500000000000) (83813539217/6250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/1048576) = (7031/524288) by norm_num] at h4
  have h5 := trig_dbl (7031/524288) (624943799789/625000000000) (49995503984101/50000000000000) (167627078417/12500000000000) (83813539217/6250000000000) (49991008370523/50000000000000) (99982016744971/100000000000000) (24991008370523/25000000000000) (49982016744971/50000000000000) (335224010667/12500000000000) (2681792085661/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/524288) = (7031/262144) by norm_num] at h5
  have h6 := trig_dbl (7031/262144) (24991008370523/25000000000000) (49982016744971/50000000000000) (335224010667/12500000000000) (2681792085661/100000000000000) (12491009987511/12500000000000) (99928079915783/100000000000000) (6241009987511/6250000000000) (49928079915783/50000000000000) (536165507621/10000000000000) (2680827538641/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/262144) = (7031/131072) by norm_num] at h6
  have h7 := trig_dbl (7031/131072) (6241009987511/6250000000000) (49928079915783/50000000000000) (536165507621/10000000000000) (2680827538641/50000000000000) (49856263250191/50000000000000) (99712526563073/100000000000000) (24856263250191/25000000000000) (49712526563073/50000000000000) (10707885721669/100000000000000) (1338485715897/12500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/131072) = (7031/65536) by norm_num] at h7
  have h8 := trig_dbl (7031/65536) (24856263250191/25000000000000) (49712526563073/50000000000000) (10707885721669/100000000000000) (1338485715897/12500000000000) (98853411642047/100000000000000) (9885341189137/10000000000000) (48853411642047/50000000000000) (4885341189137/5000000000000) (21292642108061/100000000000000) (2661580268233/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/65536) = (7031/32768) by norm_num] at h8
  have h9 := trig_dbl (7031/32768) (48853411642047/50000000000000) (4885341189137/5000000000000) (21292642108061/100000000000000) (2661580268233/12500000000000) (95466233162691/100000000000000) (19093246827423/20000000000000) (45466233162691/50000000000000) (9093246827423/10000000000000) (1664349135763/4000000000000) (20804364340149/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/32768) = (7031/16384) by norm_num] at h9
  have h10 := trig_dbl (7031/16384) (45466233162691/50000000000000) (9093246827423/10000000000000) (1664349135763/4000000000000) (20804364340149/50000000000000) (82687134320167/100000000000000) (82687137864439/100000000000000) (32687134320167/50000000000000) (32687137864439/50000000000000) (75671685870723/100000000000000) (15134337602609/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/16384) = (7031/8192) by norm_num] at h10
  have h11 := trig_dbl (7031/8192) (32687134320167/50000000000000) (32687137864439/50000000000000) (75671685870723/100000000000000) (15134337602609/20000000000000) (8547590000517/20000000000000) (21368979635377/50000000000000) (-1452409999483/10000000000000) (-3631020364623/25000000000000) (12367452801449/12500000000000) (98939635940689/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/8192) = (7031/4096) by norm_num] at h11
  have h12 := trig_dbl (7031/4096) (-1452409999483/10000000000000) (-3631020364623/25000000000000) (12367452801449/12500000000000) (98939635940689/100000000000000) (2109489422129/100000000000000) (2109494806599/100000000000000) (-47890510577871/50000000000000) (-47890505193401/50000000000000) (-28740183317093/100000000000000) (-1796258919223/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/4096) = (7031/2048) by norm_num] at h12
  have h13 := trig_dbl (7031/2048) (-47890510577871/50000000000000) (-47890505193401/50000000000000) (-28740183317093/100000000000000) (-1796258919223/6250000000000) (45870009753583/50000000000000) (91740040136367/100000000000000) (20870009753583/25000000000000) (41740040136367/50000000000000) (27527599071917/50000000000000) (3440955132893/6250000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7031/2048) = (7031/1024) by norm_num] at h13
  exact h13
theorem rcbox_12_0 : CERT4 2 (-23439/62500) (926907/1000000) (3284252708661/1000000000000) (1/2) (1) (6) (13/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (6) (13/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (6) (13/2) (17745/4096) (6935692353/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (17745/4096) _ _ _ _ (6935692353/40000000000) cs_0_12_0.1 cs_0_12_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-23439/62500) (926907/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (2780721/500000) (2484963/400000) (-304707/125000) (-3573381/2000000) (-676429798177/200000000000) (269872433691/200000000000) (-718698675267/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (6) (13/2) (7031/1024) (274768941/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (7031/1024) _ _ _ _ (274768941/1000000000) cs_1_12_0.1 cs_1_12_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-23439/62500) (926907/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (2030673/1000000) (20729813/8000000) (-3140354666667/1000000000000) (-1289900520833/500000000000) (568620371463/500000000000) (-20734424381/8000000000) (-167958388161/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (13/2) (577350271/1000000000) (3284252708661/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_13_0 : ((-1683591598353/50000000000000) ≤ Real.cos (4791/1024) ∧ Real.cos (4791/1024) ≤ (-1683572484197/50000000000000)) ∧ ((-9994331739517/10000000000000) ≤ Real.sin (4791/1024) ∧ Real.sin (4791/1024) ≤ (-24985817742313/25000000000000)) := by
  have h0 := trig_base (4791/8388608) (24999995922607/25000000000000) (9999998369043/10000000000000) (28556583759/50000000000000) (356957297/625000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (4791/8388608) (24999995922607/25000000000000) (9999998369043/10000000000000) (28556583759/50000000000000) (356957297/625000000000) (49999983690429/50000000000000) (99999967380863/100000000000000) (24999983690429/25000000000000) (49999967380863/50000000000000) (57113158203/50000000000000) (114226316411/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/8388608) = (4791/4194304) by norm_num] at h1
  have h2 := trig_dbl (4791/4194304) (24999983690429/25000000000000) (49999967380863/50000000000000) (57113158203/50000000000000) (114226316411/100000000000000) (49999934761737/50000000000000) (19999973904699/20000000000000) (24999934761737/25000000000000) (9999973904699/10000000000000) (228452483773/100000000000000) (28556560473/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/4194304) = (4791/2097152) by norm_num] at h2
  have h3 := trig_dbl (4791/2097152) (24999934761737/25000000000000) (9999973904699/10000000000000) (228452483773/100000000000000) (28556560473/12500000000000) (6249967380911/6250000000000) (99999478094661/100000000000000) (3124967380911/3125000000000) (49999478094661/50000000000000) (228451887619/50000000000000) (456903775261/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/2097152) = (4791/1048576) by norm_num] at h3
  have h4 := trig_dbl (4791/1048576) (3124967380911/3125000000000) (49999478094661/50000000000000) (228451887619/50000000000000) (456903775261/100000000000000) (99997912389199/100000000000000) (4999895619477/5000000000000) (49997912389199/50000000000000) (2499895619477/2500000000000) (913798012053/100000000000000) (456899006051/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/1048576) = (4791/524288) by norm_num] at h4
  have h5 := trig_dbl (4791/524288) (49997912389199/50000000000000) (2499895619477/2500000000000) (913798012053/100000000000000) (456899006051/50000000000000) (1249895621639/1250000000000) (19998329946497/20000000000000) (624895621639/625000000000) (9998329946497/10000000000000) (913759858961/50000000000000) (1827519718033/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/524288) = (4791/262144) by norm_num] at h5
  have h6 := trig_dbl (4791/262144) (624895621639/625000000000) (9998329946497/10000000000000) (913759858961/50000000000000) (1827519718033/100000000000000) (99966601713559/100000000000000) (99966601719019/100000000000000) (49966601713559/50000000000000) (49966601719019/50000000000000) (1827214512301/50000000000000) (146177160997/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/262144) = (4791/131072) by norm_num] at h6
  have h7 := trig_dbl (4791/131072) (49966601713559/50000000000000) (49966601719019/50000000000000) (1827214512301/50000000000000) (146177160997/4000000000000) (99866451472057/100000000000000) (99866451493883/100000000000000) (49866451472057/50000000000000) (49866451493883/50000000000000) (730397598251/10000000000000) (1460795196791/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/131072) = (4791/65536) by norm_num] at h7
  have h8 := trig_dbl (4791/65536) (49866451472057/50000000000000) (49866451493883/50000000000000) (730397598251/10000000000000) (1460795196791/20000000000000) (497332596483/500000000000) (12433314922959/12500000000000) (247332596483/250000000000) (6183314922959/6250000000000) (3642233638849/25000000000000) (910558410291/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/65536) = (4791/32768) by norm_num] at h8
  have h9 := trig_dbl (4791/32768) (247332596483/250000000000) (6183314922959/6250000000000) (3642233638849/25000000000000) (910558410291/6250000000000) (24469365313209/25000000000000) (3058670674919/3125000000000) (11969365313209/12500000000000) (1496170674919/1562500000000) (5765395858523/20000000000000) (28826979361681/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/32768) = (4791/16384) by norm_num] at h9
  have h10 := trig_dbl (4791/16384) (11969365313209/12500000000000) (1496170674919/1562500000000) (5765395858523/20000000000000) (28826979361681/100000000000000) (2865314120021/3125000000000) (22922513290113/25000000000000) (1302814120021/1562500000000) (10422513290113/12500000000000) (55206503364739/100000000000000) (55206503894327/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/16384) = (4791/8192) by norm_num] at h10
  have h11 := trig_dbl (4791/8192) (1302814120021/1562500000000) (10422513290113/12500000000000) (55206503364739/100000000000000) (55206503894327/100000000000000) (17380604224779/25000000000000) (69522421300853/100000000000000) (4880604224779/12500000000000) (19522421300853/50000000000000) (11507809936091/12500000000000) (5753905205393/6250000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/8192) = (4791/4096) by norm_num] at h11
  have h12 := trig_dbl (4791/4096) (4880604224779/12500000000000) (19522421300853/50000000000000) (11507809936091/12500000000000) (5753905205393/6250000000000) (3048998092663/20000000000000) (47640616681/312500000000) (-6951001907337/10000000000000) (-108609383319/156250000000) (7189128421381/10000000000000) (71891303388707/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/4096) = (4791/2048) by norm_num] at h12
  have h13 := trig_dbl (4791/2048) (-6951001907337/10000000000000) (-108609383319/156250000000) (7189128421381/10000000000000) (71891303388707/100000000000000) (48316408401647/100000000000000) (48316427515803/100000000000000) (-1683591598353/50000000000000) (-1683572484197/50000000000000) (-9994331739517/10000000000000) (-24985817742313/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(4791/2048) = (4791/1024) by norm_num] at h13
  exact h13
theorem cs_1_13_0 : ((2122699312183/5000000000000) ≤ Real.cos (15187/2048) ∧ Real.cos (15187/2048) ≤ (4245405725187/10000000000000)) ∧ ((45270427734517/50000000000000) ≤ Real.sin (15187/2048) ∧ Real.sin (15187/2048) ≤ (90540953808323/100000000000000)) := by
  have h0 := trig_base (15187/16777216) (99999959029219/100000000000000) (99999959029227/100000000000000) (45260780827/50000000000000) (45260780831/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (15187/16777216) (99999959029219/100000000000000) (99999959029227/100000000000000) (45260780827/50000000000000) (45260780831/50000000000000) (49999959029227/50000000000000) (99999918058471/100000000000000) (24999959029227/25000000000000) (49999918058471/50000000000000) (181043049133/100000000000000) (3620860983/2000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/16777216) = (15187/8388608) by norm_num] at h1
  have h2 := trig_dbl (15187/8388608) (24999959029227/25000000000000) (49999918058471/50000000000000) (181043049133/100000000000000) (3620860983/2000000000000) (24999918058521/25000000000000) (99999672234153/100000000000000) (12499918058521/12500000000000) (49999672234153/50000000000000) (90521376217/25000000000000) (362085504903/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/8388608) = (15187/4194304) by norm_num] at h2
  have h3 := trig_dbl (15187/4194304) (12499918058521/12500000000000) (49999672234153/50000000000000) (90521376217/25000000000000) (362085504903/100000000000000) (99998688940633/100000000000000) (9999868894091/10000000000000) (49998688940633/50000000000000) (4999868894091/5000000000000) (181041565641/25000000000000) (181041565659/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/4194304) = (15187/2097152) by norm_num] at h3
  have h4 := trig_dbl (15187/2097152) (49998688940633/50000000000000) (4999868894091/5000000000000) (181041565641/25000000000000) (181041565659/25000000000000) (99994755831287/100000000000000) (24998688958099/25000000000000) (49994755831287/50000000000000) (12498688958099/12500000000000) (1448294548129/100000000000000) (724147274141/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/2097152) = (15187/1048576) by norm_num] at h4
  have h5 := trig_dbl (15187/1048576) (49994755831287/50000000000000) (12498688958099/12500000000000) (1448294548129/100000000000000) (724147274141/50000000000000) (249947561063/250000000000) (24994756107409/25000000000000) (124947561063/125000000000) (12494756107409/12500000000000) (2896285292219/100000000000000) (289628529259/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/1048576) = (15187/524288) by norm_num] at h5
  have h6 := trig_dbl (15187/524288) (124947561063/125000000000) (12494756107409/12500000000000) (2896285292219/100000000000000) (289628529259/10000000000000) (99916115299789/100000000000000) (99916115317527/100000000000000) (49916115299789/50000000000000) (49916115317527/50000000000000) (2895070267243/50000000000000) (5790140535743/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/524288) = (15187/262144) by norm_num] at h6
  have h7 := trig_dbl (15187/262144) (49916115299789/50000000000000) (49916115317527/50000000000000) (2895070267243/50000000000000) (5790140535743/100000000000000) (99664742664873/100000000000000) (99664742735707/100000000000000) (49664742664873/50000000000000) (49664742735707/50000000000000) (2312170580171/20000000000000) (5780426453737/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/262144) = (15187/131072) by norm_num] at h7
  have h8 := trig_dbl (15187/131072) (49664742664873/50000000000000) (49664742735707/50000000000000) (2312170580171/20000000000000) (5780426453737/50000000000000) (49331733279361/50000000000000) (98663466840159/100000000000000) (24331733279361/25000000000000) (48663466840159/50000000000000) (2870833921537/12500000000000) (11483335709101/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/131072) = (15187/65536) by norm_num] at h8
  have h9 := trig_dbl (15187/65536) (24331733279361/25000000000000) (48663466840159/50000000000000) (2870833921537/12500000000000) (11483335709101/50000000000000) (47362659550237/50000000000000) (94725320196131/100000000000000) (22362659550237/25000000000000) (44725320196131/50000000000000) (8941102754327/20000000000000) (44705514119541/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/65536) = (15187/32768) by norm_num] at h9
  have h10 := trig_dbl (15187/32768) (22362659550237/25000000000000) (44725320196131/50000000000000) (8941102754327/20000000000000) (44705514119541/100000000000000) (2500442710799/3125000000000) (40007085332929/50000000000000) (937942710799/1562500000000) (15007085332929/25000000000000) (1999468368987/2500000000000) (39989368670583/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/32768) = (15187/16384) by norm_num] at h10
  have h11 := trig_dbl (15187/16384) (937942710799/1562500000000) (15007085332929/25000000000000) (1999468368987/2500000000000) (39989368670583/50000000000000) (3603400821723/10000000000000) (36034017630371/100000000000000) (-1396599178277/5000000000000) (-13965982369629/50000000000000) (96019803246823/100000000000000) (3000619340247/3125000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/16384) = (15187/8192) by norm_num] at h11
  have h12 := trig_dbl (15187/8192) (-1396599178277/5000000000000) (-13965982369629/50000000000000) (96019803246823/100000000000000) (3000619340247/3125000000000) (7801946541951/100000000000000) (487622316191/6250000000000) (-42198053458049/50000000000000) (-2637377683809/3125000000000) (-26820240031431/50000000000000) (-10728087034243/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/8192) = (15187/4096) by norm_num] at h12
  have h13 := trig_dbl (15187/4096) (-42198053458049/50000000000000) (-2637377683809/3125000000000) (-26820240031431/50000000000000) (-10728087034243/20000000000000) (7122699312183/10000000000000) (14245405725187/20000000000000) (2122699312183/5000000000000) (4245405725187/10000000000000) (45270427734517/50000000000000) (90540953808323/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(15187/4096) = (15187/2048) by norm_num] at h13
  exact h13
theorem rcbox_13_0 : CERT4 2 (-370083/1000000) (928891/1000000) (2131260589889/500000000000) (1/2) (1) (13/2) (7) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (13/2) (7) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (13/2) (7) (4791/1024) (1733193281/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (4791/1024) _ _ _ _ (1733193281/10000000000) cs_0_13_0.1 cs_0_13_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-370083/1000000) (928891/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (12075583/2000000) (13374557/2000000) (-2590581/1000000) (-970547/500000) (-1384207534407/1000000000000) (200445466041/125000000000) (109678096741/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (13/2) (7) (15187/2048) (1099034717/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15187/2048) _ _ _ _ (1099034717/4000000000) cs_1_13_0.1 cs_1_13_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-370083/1000000) (928891/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (2342980270833/1000000000000) (730075512153/250000000000) (-3063767284723/1000000000000) (-19425355523/7812500000) (87733589287/250000000000) (-225985048421/62500000000) (-1884948416963/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (7) (577350271/1000000000) (2131260589889/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_11_0
#print axioms EM.rcbox_12_0
#print axioms EM.rcbox_13_0
