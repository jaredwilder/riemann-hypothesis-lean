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
theorem cs_2_25_1 : ((-43868073043407/50000000000000) ≤ Real.cos (18277/2048) ∧ Real.cos (18277/2048) ≤ (-43868053810387/50000000000000)) ∧ ((47982988519757/100000000000000) ≤ Real.sin (18277/2048) ∧ Real.sin (18277/2048) ≤ (47983087933229/100000000000000)) := by
  have h0 := trig_base (18277/33554432) (19999997033051/20000000000000) (99999985165257/100000000000000) (27234850967/50000000000000) (10893940387/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (18277/33554432) (19999997033051/20000000000000) (99999985165257/100000000000000) (27234850967/50000000000000) (10893940387/20000000000000) (6249998145657/6250000000000) (99999970330517/100000000000000) (3124998145657/3125000000000) (49999970330517/50000000000000) (108939387707/100000000000000) (10893938771/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/33554432) = (18277/16777216) by norm_num] at h1
  have h2 := trig_dbl (18277/16777216) (3124998145657/3125000000000) (49999970330517/50000000000000) (108939387707/100000000000000) (10893938771/10000000000000) (99999881322083/100000000000000) (12499985165263/12500000000000) (49999881322083/50000000000000) (6249985165263/6250000000000) (108939323063/50000000000000) (217878646133/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/16777216) = (18277/8388608) by norm_num] at h2
  have h3 := trig_dbl (18277/8388608) (49999881322083/50000000000000) (6249985165263/6250000000000) (108939323063/50000000000000) (217878646133/100000000000000) (19999905057779/20000000000000) (4999976264449/5000000000000) (9999905057779/10000000000000) (2499976264449/2500000000000) (108939064489/25000000000000) (435756257971/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/8388608) = (18277/4194304) by norm_num] at h3
  have h4 := trig_dbl (18277/4194304) (9999905057779/10000000000000) (2499976264449/2500000000000) (108939064489/25000000000000) (435756257971/100000000000000) (49999050582297/50000000000000) (19999620232987/20000000000000) (24999050582297/25000000000000) (9999620232987/10000000000000) (435752120789/50000000000000) (871504241611/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/4194304) = (18277/2097152) by norm_num] at h4
  have h5 := trig_dbl (18277/2097152) (24999050582297/25000000000000) (9999620232987/10000000000000) (435752120789/50000000000000) (871504241611/100000000000000) (99992404802599/100000000000000) (99992404803963/100000000000000) (49992404802599/50000000000000) (49992404803963/50000000000000) (1742942289431/100000000000000) (174294228951/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/2097152) = (18277/1048576) by norm_num] at h5
  have h6 := trig_dbl (18277/1048576) (49992404802599/50000000000000) (49992404803963/50000000000000) (1742942289431/100000000000000) (174294228951/10000000000000) (24992405379469/25000000000000) (99969621523333/100000000000000) (12492405379469/12500000000000) (49969621523333/50000000000000) (108917345601/3125000000000) (1742677529743/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/1048576) = (18277/524288) by norm_num] at h6
  have h7 := trig_dbl (18277/524288) (12492405379469/12500000000000) (49969621523333/50000000000000) (108917345601/3125000000000) (1742677529743/50000000000000) (99878522985591/100000000000000) (49939261503703/50000000000000) (49878522985591/50000000000000) (24939261503703/25000000000000) (6966474926609/100000000000000) (3483237463939/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/524288) = (18277/262144) by norm_num] at h7
  have h8 := trig_dbl (18277/262144) (49878522985591/50000000000000) (24939261503703/25000000000000) (6966474926609/100000000000000) (3483237463939/50000000000000) (19902936441793/20000000000000) (49757341148007/50000000000000) (9902936441793/10000000000000) (24757341148007/25000000000000) (1737387398777/12500000000000) (3474774799707/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/262144) = (18277/131072) by norm_num] at h8
  have h9 := trig_dbl (18277/131072) (9902936441793/10000000000000) (24757341148007/25000000000000) (1737387398777/12500000000000) (3474774799707/25000000000000) (98068150170191/100000000000000) (98068150515009/100000000000000) (48068150170191/50000000000000) (48068150515009/50000000000000) (27528379175777/100000000000000) (27528379241231/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/131072) = (18277/65536) by norm_num] at h9
  have h10 := trig_dbl (18277/65536) (48068150170191/50000000000000) (48068150515009/50000000000000) (27528379175777/100000000000000) (27528379241231/100000000000000) (92421882431361/100000000000000) (92421883757343/100000000000000) (42421882431361/50000000000000) (42421883757343/50000000000000) (413511957551/781250000000) (5292953107207/10000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/65536) = (18277/32768) by norm_num] at h10
  have h11 := trig_dbl (18277/32768) (42421882431361/50000000000000) (42421883757343/50000000000000) (413511957551/781250000000) (5292953107207/10000000000000) (8998080545101/12500000000000) (71984648860861/100000000000000) (2748080545101/6250000000000) (21984648860861/50000000000000) (17962962582723/20000000000000) (44907408289401/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/32768) = (18277/16384) by norm_num] at h11
  have h12 := trig_dbl (18277/16384) (2748080545101/6250000000000) (21984648860861/50000000000000) (17962962582723/20000000000000) (44907408289401/50000000000000) (604155734589/3125000000000) (3866598284283/20000000000000) (-958344265411/1562500000000) (-6133401715717/10000000000000) (78981868809533/100000000000000) (4936368012469/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/16384) = (18277/8192) by norm_num] at h12
  have h13 := trig_dbl (18277/8192) (-958344265411/1562500000000) (-6133401715717/10000000000000) (78981868809533/100000000000000) (4936368012469/6250000000000) (940465415159/2500000000000) (37618636023651/100000000000000) (-309534584841/1250000000000) (-12381363976349/50000000000000) (-4844277736149/5000000000000) (-12110688241673/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/8192) = (18277/4096) by norm_num] at h13
  have h14 := trig_dbl (18277/4096) (-309534584841/1250000000000) (-12381363976349/50000000000000) (-4844277736149/5000000000000) (-12110688241673/12500000000000) (6131926956593/100000000000000) (6131946189613/100000000000000) (-43868073043407/50000000000000) (-43868053810387/50000000000000) (47982988519757/100000000000000) (47983087933229/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(18277/4096) = (18277/2048) by norm_num] at h14
  exact h14
theorem cs_3_25_1 : ((-368266441729/50000000000000) ≤ Real.cos (3621/256) ∧ Real.cos (3621/256) ≤ (-368203173919/50000000000000)) ∧ ((99997200736759/100000000000000) ≤ Real.sin (3621/256) ∧ Real.sin (3621/256) ≤ (24999342224143/25000000000000)) := by
  have h0 := trig_base (3621/4194304) (12499995341809/12500000000000) (49999981367239/50000000000000) (17266271353/20000000000000) (21582839193/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3621/4194304) (12499995341809/12500000000000) (49999981367239/50000000000000) (17266271353/20000000000000) (21582839193/25000000000000) (99999925468957/100000000000000) (9999992546897/10000000000000) (49999925468957/50000000000000) (4999992546897/5000000000000) (86331324593/50000000000000) (172662649201/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/4194304) = (3621/2097152) by norm_num] at h1
  have h2 := trig_dbl (3621/2097152) (49999925468957/50000000000000) (4999992546897/5000000000000) (86331324593/50000000000000) (172662649201/100000000000000) (1999994037521/2000000000000) (99999701876103/100000000000000) (999994037521/1000000000000) (49999701876103/50000000000000) (172662391811/50000000000000) (345324783653/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/2097152) = (3621/1048576) by norm_num] at h2
  have h3 := trig_dbl (3621/1048576) (999994037521/1000000000000) (49999701876103/50000000000000) (172662391811/50000000000000) (345324783653/100000000000000) (19999761501551/20000000000000) (97655085457/97656250000) (9999761501551/10000000000000) (48826960457/48828125000) (34532272463/5000000000000) (172661362331/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/1048576) = (3621/524288) by norm_num] at h3
  have h4 := trig_dbl (3621/524288) (9999761501551/10000000000000) (48826960457/48828125000) (34532272463/5000000000000) (172661362331/25000000000000) (99995230087901/100000000000000) (49997615044377/50000000000000) (49995230087901/50000000000000) (24997615044377/25000000000000) (690628977473/50000000000000) (1381257955081/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/524288) = (3621/262144) by norm_num] at h4
  have h5 := trig_dbl (3621/262144) (49995230087901/50000000000000) (24997615044377/25000000000000) (690628977473/50000000000000) (1381257955081/100000000000000) (49990460630843/50000000000000) (99980921265099/100000000000000) (24990460630843/25000000000000) (49980921265099/50000000000000) (276225237073/10000000000000) (345281546381/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/262144) = (3621/131072) by norm_num] at h5
  have h6 := trig_dbl (3621/131072) (24990460630843/25000000000000) (49980921265099/50000000000000) (276225237073/10000000000000) (345281546381/12500000000000) (49961849803337/50000000000000) (49961849810161/50000000000000) (24961849803337/25000000000000) (24961849810161/25000000000000) (2761198364927/50000000000000) (1380599182717/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/131072) = (3621/65536) by norm_num] at h6
  have h7 := trig_dbl (3621/65536) (24961849803337/25000000000000) (24961849810161/25000000000000) (2761198364927/50000000000000) (1380599182717/25000000000000) (12461878912087/12500000000000) (49847515675603/50000000000000) (6211878912087/6250000000000) (24847515675603/25000000000000) (2756984754501/25000000000000) (2205587804609/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/65536) = (3621/32768) by norm_num] at h7
  have h8 := trig_dbl (3621/32768) (6211878912087/6250000000000) (24847515675603/25000000000000) (2756984754501/25000000000000) (2205587804609/20000000000000) (98783845423183/100000000000000) (49391922819947/50000000000000) (48783845423183/50000000000000) (24391922819947/25000000000000) (2192135098551/10000000000000) (21921351019577/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/32768) = (3621/16384) by norm_num] at h8
  have h9 := trig_dbl (3621/16384) (48783845423183/50000000000000) (24391922819947/25000000000000) (2192135098551/10000000000000) (21921351019577/100000000000000) (2379863574273/2500000000000) (95194543816681/100000000000000) (1129863574273/1250000000000) (45194543816681/50000000000000) (21388155958889/50000000000000) (1069407804357/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/16384) = (3621/8192) by norm_num] at h9
  have h10 := trig_dbl (3621/8192) (1129863574273/1250000000000) (45194543816681/50000000000000) (21388155958889/50000000000000) (1069407804357/2500000000000) (81701868574013/100000000000000) (20425467907979/25000000000000) (31701868574013/50000000000000) (7925467907979/12500000000000) (77330234684219/100000000000000) (77330236595061/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/8192) = (3621/4096) by norm_num] at h10
  have h11 := trig_dbl (3621/4096) (31701868574013/50000000000000) (7925467907979/12500000000000) (77330234684219/100000000000000) (77330236595061/100000000000000) (40200338843359/100000000000000) (2010017329933/5000000000000) (-9799661156641/50000000000000) (-489982670067/2500000000000) (98060517470267/100000000000000) (98060529352093/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/4096) = (3621/2048) by norm_num] at h11
  have h12 := trig_dbl (3621/2048) (-9799661156641/50000000000000) (-489982670067/2500000000000) (98060517470267/100000000000000) (98060529352093/100000000000000) (768265654291/20000000000000) (19206671757/500000000000) (-9231734345709/10000000000000) (-230793328243/250000000000) (-7687679683931/20000000000000) (-19219181671293/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/2048) = (3621/1024) by norm_num] at h12
  have h13 := trig_dbl (3621/1024) (-9231734345709/10000000000000) (-230793328243/250000000000) (-7687679683931/20000000000000) (-19219181671293/50000000000000) (85224896578369/100000000000000) (5326557439359/6250000000000) (35224896578369/50000000000000) (2201557439359/3125000000000) (70970542464393/100000000000000) (17742654144239/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/1024) = (3621/512) by norm_num] at h13
  have h14 := trig_dbl (3621/512) (35224896578369/50000000000000) (2201557439359/3125000000000) (70970542464393/100000000000000) (17742654144239/25000000000000) (49631733558271/100000000000000) (49631796826081/100000000000000) (-368266441729/50000000000000) (-368203173919/50000000000000) (99997200736759/100000000000000) (24999342224143/25000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3621/512) = (3621/256) by norm_num] at h14
  exact h14
theorem rcbox_25_1 : CERT4 2 (382243/500000) (161121/250000) (1495084769589/200000000000) (1/2) (5/8) (51/4) (13) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (5/8) (51/4) (13) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (51/4) (13) (18277/2048) (3467594297/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (18277/2048) _ _ _ _ (3467594297/40000000000) cs_2_25_1.1 cs_2_25_1.2 hx2.1 hx2.2
  have t2 := tproj_lb (382243/500000) (161121/250000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (489683/62500) (32366439/4000000) (4994439/500000) (128257/12500) (-3900363523301/500000000000) (30679904487/7812500000) (-1369559515361/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (51/4) (13) (3621/256) (137428507/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (3621/256) _ _ _ _ (137428507/1000000000) cs_3_25_1.1 cs_3_25_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (382243/500000) (161121/250000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (40887125217/15625000000) (735084060547/250000000000) (382427579/64000000) (6295814013889/1000000000000) (-8514851263/20000000000) (2577034551779/500000000000) (2379614878667/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (13) (577350271/1000000000) (1495084769589/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_4_25_2 : ((-10406668570713/12500000000000) ≤ Real.cos (36199/4096) ∧ Real.cos (36199/4096) ≤ (-41626651847123/50000000000000)) ∧ ((55397454015313/100000000000000) ≤ Real.sin (36199/4096) ∧ Real.sin (36199/4096) ≤ (27698778375449/50000000000000)) := by
  have h0 := trig_base (36199/67108864) (24999996362999/25000000000000) (49999992725999/50000000000000) (53940710789/100000000000000) (53940710791/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (36199/67108864) (24999996362999/25000000000000) (49999992725999/50000000000000) (53940710789/100000000000000) (53940710791/100000000000000) (49999985451997/50000000000000) (99999970903999/100000000000000) (24999985451997/25000000000000) (49999970903999/50000000000000) (107881405883/100000000000000) (1685646967/1562500000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/67108864) = (36199/33554432) by norm_num] at h1
  have h2 := trig_dbl (36199/33554432) (24999985451997/25000000000000) (49999970903999/50000000000000) (107881405883/100000000000000) (1685646967/1562500000000) (99999883616009/100000000000000) (9999988361603/10000000000000) (49999883616009/50000000000000) (4999988361603/5000000000000) (215762686209/100000000000000) (10788134311/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/33554432) = (36199/16777216) by norm_num] at h2
  have h3 := trig_dbl (36199/16777216) (49999883616009/50000000000000) (4999988361603/5000000000000) (215762686209/100000000000000) (10788134311/5000000000000) (99999534464577/100000000000000) (49999767232331/50000000000000) (49999534464577/50000000000000) (24999767232331/25000000000000) (86304873593/20000000000000) (107881091997/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/16777216) = (36199/8388608) by norm_num] at h3
  have h4 := trig_dbl (36199/8388608) (49999534464577/50000000000000) (24999767232331/25000000000000) (86304873593/20000000000000) (107881091997/25000000000000) (3124941808343/3125000000000) (99998137867317/100000000000000) (1562441808343/1562500000000) (49998137867317/50000000000000) (431520350167/50000000000000) (863040700383/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/8388608) = (36199/4194304) by norm_num] at h4
  have h5 := trig_dbl (36199/4194304) (1562441808343/1562500000000) (49998137867317/50000000000000) (431520350167/50000000000000) (863040700383/100000000000000) (19998510321321/20000000000000) (9999255160797/10000000000000) (9998510321321/10000000000000) (4999255160797/5000000000000) (431504279201/25000000000000) (345203423383/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/4194304) = (36199/2097152) by norm_num] at h5
  have h6 := trig_dbl (36199/2097152) (9998510321321/10000000000000) (4999255160797/5000000000000) (431504279201/25000000000000) (345203423383/20000000000000) (49985104322781/50000000000000) (49985104325511/50000000000000) (24985104322781/25000000000000) (24985104325511/25000000000000) (862879997857/25000000000000) (690303998349/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/2097152) = (36199/1048576) by norm_num] at h6
  have h7 := trig_dbl (36199/1048576) (24985104322781/25000000000000) (24985104325511/25000000000000) (862879997857/25000000000000) (690303998349/20000000000000) (99880870083239/100000000000000) (99880870105067/100000000000000) (49880870083239/50000000000000) (49880870105067/50000000000000) (6898926964639/100000000000000) (6898926966027/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/1048576) = (36199/524288) by norm_num] at h7
  have h8 := trig_dbl (36199/524288) (49880870083239/50000000000000) (49880870105067/50000000000000) (6898926964639/100000000000000) (6898926966027/100000000000000) (49762024005219/50000000000000) (99524048097543/100000000000000) (24762024005219/25000000000000) (49524048097543/50000000000000) (3441244796369/25000000000000) (1376497919427/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/524288) = (36199/262144) by norm_num] at h8
  have h9 := trig_dbl (36199/262144) (24762024005219/25000000000000) (49524048097543/50000000000000) (3441244796369/25000000000000) (1376497919427/10000000000000) (49052626626803/50000000000000) (98105253598711/100000000000000) (24052626626803/25000000000000) (48105253598711/50000000000000) (27267899601767/100000000000000) (27267899667149/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/262144) = (36199/131072) by norm_num] at h9
  have h10 := trig_dbl (36199/131072) (24052626626803/25000000000000) (48105253598711/50000000000000) (27267899601767/100000000000000) (27267899667149/100000000000000) (46282307811871/50000000000000) (23141154237963/25000000000000) (21282307811871/25000000000000) (10641154237963/12500000000000) (13117292160369/25000000000000) (52469169143697/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/131072) = (36199/65536) by norm_num] at h10
  have h11 := trig_dbl (36199/65536) (21282307811871/25000000000000) (10641154237963/12500000000000) (13117292160369/25000000000000) (52469169143697/100000000000000) (18117465031969/25000000000000) (18117466162579/25000000000000) (5617465031969/12500000000000) (5617466162579/12500000000000) (22333299953217/25000000000000) (11166650431917/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/65536) = (36199/32768) by norm_num] at h11
  have h12 := trig_dbl (36199/32768) (5617465031969/12500000000000) (5617466162579/12500000000000) (22333299953217/25000000000000) (11166650431917/12500000000000) (5048946141663/25000000000000) (20195792696141/100000000000000) (-7451053858337/12500000000000) (-29804207303859/50000000000000) (80292180182829/100000000000000) (40146099808411/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/32768) = (36199/16384) by norm_num] at h12
  have h13 := trig_dbl (36199/16384) (-7451053858337/12500000000000) (-29804207303859/50000000000000) (80292180182829/100000000000000) (40146099808411/50000000000000) (4441453865057/12500000000000) (35531650303897/100000000000000) (-1808546134943/6250000000000) (-14468349696103/50000000000000) (-47860920299943/50000000000000) (-95721791321913/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/16384) = (36199/8192) by norm_num] at h13
  have h14 := trig_dbl (36199/8192) (-1808546134943/6250000000000) (-14468349696103/50000000000000) (-47860920299943/50000000000000) (-95721791321913/100000000000000) (2093331429287/25000000000000) (8373348152877/100000000000000) (-10406668570713/12500000000000) (-41626651847123/50000000000000) (55397454015313/100000000000000) (27698778375449/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/8192) = (36199/4096) by norm_num] at h14
  exact h14
theorem cs_5_25_2 : ((6473854350117/50000000000000) ≤ Real.cos (28687/2048) ∧ Real.cos (28687/2048) ≤ (6473927202003/50000000000000)) ∧ ((49579066752901/50000000000000) ≤ Real.sin (28687/2048) ∧ Real.sin (28687/2048) ≤ (12394790616513/12500000000000)) := by
  have h0 := trig_base (28687/33554432) (99999963453943/100000000000000) (1999999269079/2000000000000) (17098782363/20000000000000) (42746955911/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (28687/33554432) (99999963453943/100000000000000) (1999999269079/2000000000000) (17098782363/20000000000000) (42746955911/50000000000000) (99999926907899/100000000000000) (49999963453957/50000000000000) (49999926907899/50000000000000) (24999963453957/25000000000000) (8549388057/5000000000000) (34197552231/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/33554432) = (28687/16777216) by norm_num] at h1
  have h2 := trig_dbl (28687/16777216) (49999926907899/50000000000000) (24999963453957/25000000000000) (8549388057/5000000000000) (34197552231/20000000000000) (99999707631809/100000000000000) (9999970763187/10000000000000) (49999707631809/50000000000000) (4999970763187/5000000000000) (68395004473/20000000000000) (85493755599/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/16777216) = (28687/8388608) by norm_num] at h2
  have h3 := trig_dbl (28687/8388608) (49999707631809/50000000000000) (4999970763187/5000000000000) (68395004473/20000000000000) (85493755599/25000000000000) (19999766106131/20000000000000) (999988305309/1000000000000) (9999766106131/10000000000000) (499988305309/500000000000) (27357841817/4000000000000) (683946045489/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/8388608) = (28687/4194304) by norm_num] at h3
  have h4 := trig_dbl (28687/4194304) (9999766106131/10000000000000) (499988305309/500000000000) (27357841817/4000000000000) (683946045489/100000000000000) (49997661088663/50000000000000) (99995322178307/100000000000000) (24997661088663/25000000000000) (49995322178307/50000000000000) (341965024173/25000000000000) (341965024207/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/4194304) = (28687/2097152) by norm_num] at h4
  have h5 := trig_dbl (28687/2097152) (24997661088663/25000000000000) (49995322178307/50000000000000) (341965024173/25000000000000) (341965024207/25000000000000) (12497661198073/12500000000000) (99981289588509/100000000000000) (6247661198073/6250000000000) (49981289588509/50000000000000) (170966515569/6250000000000) (2735464249431/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/2097152) = (28687/1048576) by norm_num] at h5
  have h6 := trig_dbl (28687/1048576) (6247661198073/6250000000000) (49981289588509/50000000000000) (170966515569/6250000000000) (2735464249431/100000000000000) (99925172341521/100000000000000) (3122661636163/3125000000000) (49925172341521/50000000000000) (1560161636163/1562500000000) (5468881231309/100000000000000) (5468881232393/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/1048576) = (28687/524288) by norm_num] at h6
  have h7 := trig_dbl (28687/524288) (49925172341521/50000000000000) (1560161636163/1562500000000) (5468881231309/100000000000000) (5468881232393/100000000000000) (49850456666611/50000000000000) (99700913395909/100000000000000) (24850456666611/25000000000000) (49700913395909/50000000000000) (682587094971/6250000000000) (2184278705027/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/524288) = (28687/262144) by norm_num] at h7
  have h8 := trig_dbl (28687/262144) (24850456666611/25000000000000) (49700913395909/50000000000000) (682587094971/6250000000000) (2184278705027/20000000000000) (98807231446257/100000000000000) (49403615847753/50000000000000) (48807231446257/50000000000000) (24403615847753/25000000000000) (10856064655849/50000000000000) (2714016168777/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/262144) = (28687/131072) by norm_num] at h8
  have h9 := trig_dbl (28687/131072) (48807231446257/50000000000000) (24403615847753/25000000000000) (10856064655849/50000000000000) (2714016168777/12500000000000) (95285833657939/100000000000000) (95285834631153/100000000000000) (45285833657939/50000000000000) (45285834631153/50000000000000) (10597089205071/25000000000000) (2649272319497/6250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/131072) = (28687/65536) by norm_num] at h9
  have h10 := trig_dbl (28687/65536) (45285833657939/50000000000000) (45285834631153/50000000000000) (10597089205071/25000000000000) (2649272319497/6250000000000) (4101613460189/5000000000000) (41016136364803/50000000000000) (1601613460189/2500000000000) (16016136364803/25000000000000) (76783683039869/100000000000000) (3071347408733/4000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/65536) = (28687/32768) by norm_num] at h10
  have h11 := trig_dbl (28687/32768) (1601613460189/2500000000000) (16016136364803/25000000000000) (76783683039869/100000000000000) (3071347408733/4000000000000) (41042650813737/100000000000000) (8208531969791/20000000000000) (-8957349186263/50000000000000) (-1791468030209/10000000000000) (6148889013977/6250000000000) (19676447568781/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/32768) = (28687/16384) by norm_num] at h11
  have h12 := trig_dbl (28687/16384) (-8957349186263/50000000000000) (-1791468030209/10000000000000) (6148889013977/6250000000000) (19676447568781/20000000000000) (160467885163/5000000000000) (1604682088893/50000000000000) (-2339532114837/2500000000000) (-23395317911107/25000000000000) (-17624881161877/50000000000000) (-17624860943749/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/16384) = (28687/8192) by norm_num] at h12
  have h13 := trig_dbl (28687/8192) (-2339532114837/2500000000000) (-23395317911107/25000000000000) (-17624881161877/50000000000000) (-17624860943749/50000000000000) (43787272012941/50000000000000) (87574568261659/100000000000000) (18787272012941/25000000000000) (37574568261659/50000000000000) (65974275986889/100000000000000) (16493590199359/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/8192) = (28687/4096) by norm_num] at h13
  have h14 := trig_dbl (28687/4096) (18787272012941/25000000000000) (37574568261659/50000000000000) (65974275986889/100000000000000) (16493590199359/25000000000000) (56473854350117/100000000000000) (56473927202003/100000000000000) (6473854350117/50000000000000) (6473927202003/50000000000000) (49579066752901/50000000000000) (12394790616513/12500000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/4096) = (28687/2048) by norm_num] at h14
  exact h14
theorem rcbox_25_2 : CERT4 2 (693389/1000000) (90053/125000) (800922600973/125000000000) (5/8) (3/4) (25/2) (13) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (5/8) (3/4) (25/2) (13) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (25/2) (13) (36199/4096) (277290769/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (36199/4096) _ _ _ _ (277290769/1600000000) cs_4_25_2.1 cs_4_25_2.2 hx2.1 hx2.2
  have t2 := tproj_lb (693389/1000000) (90053/125000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (69962233/8000000) (36768659/4000000) (17694937/2000000) (1160527/125000) (-9245848980241/1000000000000) (841986613441/250000000000) (-1905674128601/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (25/2) (13) (28687/2048) (54934123/200000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (28687/2048) _ _ _ _ (54934123/200000000) cs_5_25_2.1 cs_5_25_2.2 hx3.1 hx3.2
  have t3 := tproj_lb (693389/1000000) (90053/125000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (406969122233/125000000000) (3793213661459/1000000000000) (85206949273/15625000000) (5992711940973/1000000000000) (-550750073957/1000000000000) (244343101429/62500000000) (736724969993/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (13) (125816971/250000000) (800922600973/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_4_25_3 : ((-10406668570713/12500000000000) ≤ Real.cos (36199/4096) ∧ Real.cos (36199/4096) ≤ (-41626651847123/50000000000000)) ∧ ((55397454015313/100000000000000) ≤ Real.sin (36199/4096) ∧ Real.sin (36199/4096) ≤ (27698778375449/50000000000000)) := by
  have h0 := trig_base (36199/67108864) (24999996362999/25000000000000) (49999992725999/50000000000000) (53940710789/100000000000000) (53940710791/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (36199/67108864) (24999996362999/25000000000000) (49999992725999/50000000000000) (53940710789/100000000000000) (53940710791/100000000000000) (49999985451997/50000000000000) (99999970903999/100000000000000) (24999985451997/25000000000000) (49999970903999/50000000000000) (107881405883/100000000000000) (1685646967/1562500000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/67108864) = (36199/33554432) by norm_num] at h1
  have h2 := trig_dbl (36199/33554432) (24999985451997/25000000000000) (49999970903999/50000000000000) (107881405883/100000000000000) (1685646967/1562500000000) (99999883616009/100000000000000) (9999988361603/10000000000000) (49999883616009/50000000000000) (4999988361603/5000000000000) (215762686209/100000000000000) (10788134311/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/33554432) = (36199/16777216) by norm_num] at h2
  have h3 := trig_dbl (36199/16777216) (49999883616009/50000000000000) (4999988361603/5000000000000) (215762686209/100000000000000) (10788134311/5000000000000) (99999534464577/100000000000000) (49999767232331/50000000000000) (49999534464577/50000000000000) (24999767232331/25000000000000) (86304873593/20000000000000) (107881091997/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/16777216) = (36199/8388608) by norm_num] at h3
  have h4 := trig_dbl (36199/8388608) (49999534464577/50000000000000) (24999767232331/25000000000000) (86304873593/20000000000000) (107881091997/25000000000000) (3124941808343/3125000000000) (99998137867317/100000000000000) (1562441808343/1562500000000) (49998137867317/50000000000000) (431520350167/50000000000000) (863040700383/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/8388608) = (36199/4194304) by norm_num] at h4
  have h5 := trig_dbl (36199/4194304) (1562441808343/1562500000000) (49998137867317/50000000000000) (431520350167/50000000000000) (863040700383/100000000000000) (19998510321321/20000000000000) (9999255160797/10000000000000) (9998510321321/10000000000000) (4999255160797/5000000000000) (431504279201/25000000000000) (345203423383/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/4194304) = (36199/2097152) by norm_num] at h5
  have h6 := trig_dbl (36199/2097152) (9998510321321/10000000000000) (4999255160797/5000000000000) (431504279201/25000000000000) (345203423383/20000000000000) (49985104322781/50000000000000) (49985104325511/50000000000000) (24985104322781/25000000000000) (24985104325511/25000000000000) (862879997857/25000000000000) (690303998349/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/2097152) = (36199/1048576) by norm_num] at h6
  have h7 := trig_dbl (36199/1048576) (24985104322781/25000000000000) (24985104325511/25000000000000) (862879997857/25000000000000) (690303998349/20000000000000) (99880870083239/100000000000000) (99880870105067/100000000000000) (49880870083239/50000000000000) (49880870105067/50000000000000) (6898926964639/100000000000000) (6898926966027/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/1048576) = (36199/524288) by norm_num] at h7
  have h8 := trig_dbl (36199/524288) (49880870083239/50000000000000) (49880870105067/50000000000000) (6898926964639/100000000000000) (6898926966027/100000000000000) (49762024005219/50000000000000) (99524048097543/100000000000000) (24762024005219/25000000000000) (49524048097543/50000000000000) (3441244796369/25000000000000) (1376497919427/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/524288) = (36199/262144) by norm_num] at h8
  have h9 := trig_dbl (36199/262144) (24762024005219/25000000000000) (49524048097543/50000000000000) (3441244796369/25000000000000) (1376497919427/10000000000000) (49052626626803/50000000000000) (98105253598711/100000000000000) (24052626626803/25000000000000) (48105253598711/50000000000000) (27267899601767/100000000000000) (27267899667149/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/262144) = (36199/131072) by norm_num] at h9
  have h10 := trig_dbl (36199/131072) (24052626626803/25000000000000) (48105253598711/50000000000000) (27267899601767/100000000000000) (27267899667149/100000000000000) (46282307811871/50000000000000) (23141154237963/25000000000000) (21282307811871/25000000000000) (10641154237963/12500000000000) (13117292160369/25000000000000) (52469169143697/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/131072) = (36199/65536) by norm_num] at h10
  have h11 := trig_dbl (36199/65536) (21282307811871/25000000000000) (10641154237963/12500000000000) (13117292160369/25000000000000) (52469169143697/100000000000000) (18117465031969/25000000000000) (18117466162579/25000000000000) (5617465031969/12500000000000) (5617466162579/12500000000000) (22333299953217/25000000000000) (11166650431917/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/65536) = (36199/32768) by norm_num] at h11
  have h12 := trig_dbl (36199/32768) (5617465031969/12500000000000) (5617466162579/12500000000000) (22333299953217/25000000000000) (11166650431917/12500000000000) (5048946141663/25000000000000) (20195792696141/100000000000000) (-7451053858337/12500000000000) (-29804207303859/50000000000000) (80292180182829/100000000000000) (40146099808411/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/32768) = (36199/16384) by norm_num] at h12
  have h13 := trig_dbl (36199/16384) (-7451053858337/12500000000000) (-29804207303859/50000000000000) (80292180182829/100000000000000) (40146099808411/50000000000000) (4441453865057/12500000000000) (35531650303897/100000000000000) (-1808546134943/6250000000000) (-14468349696103/50000000000000) (-47860920299943/50000000000000) (-95721791321913/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/16384) = (36199/8192) by norm_num] at h13
  have h14 := trig_dbl (36199/8192) (-1808546134943/6250000000000) (-14468349696103/50000000000000) (-47860920299943/50000000000000) (-95721791321913/100000000000000) (2093331429287/25000000000000) (8373348152877/100000000000000) (-10406668570713/12500000000000) (-41626651847123/50000000000000) (55397454015313/100000000000000) (27698778375449/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(36199/8192) = (36199/4096) by norm_num] at h14
  exact h14
theorem cs_5_25_3 : ((6473854350117/50000000000000) ≤ Real.cos (28687/2048) ∧ Real.cos (28687/2048) ≤ (6473927202003/50000000000000)) ∧ ((49579066752901/50000000000000) ≤ Real.sin (28687/2048) ∧ Real.sin (28687/2048) ≤ (12394790616513/12500000000000)) := by
  have h0 := trig_base (28687/33554432) (99999963453943/100000000000000) (1999999269079/2000000000000) (17098782363/20000000000000) (42746955911/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (28687/33554432) (99999963453943/100000000000000) (1999999269079/2000000000000) (17098782363/20000000000000) (42746955911/50000000000000) (99999926907899/100000000000000) (49999963453957/50000000000000) (49999926907899/50000000000000) (24999963453957/25000000000000) (8549388057/5000000000000) (34197552231/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/33554432) = (28687/16777216) by norm_num] at h1
  have h2 := trig_dbl (28687/16777216) (49999926907899/50000000000000) (24999963453957/25000000000000) (8549388057/5000000000000) (34197552231/20000000000000) (99999707631809/100000000000000) (9999970763187/10000000000000) (49999707631809/50000000000000) (4999970763187/5000000000000) (68395004473/20000000000000) (85493755599/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/16777216) = (28687/8388608) by norm_num] at h2
  have h3 := trig_dbl (28687/8388608) (49999707631809/50000000000000) (4999970763187/5000000000000) (68395004473/20000000000000) (85493755599/25000000000000) (19999766106131/20000000000000) (999988305309/1000000000000) (9999766106131/10000000000000) (499988305309/500000000000) (27357841817/4000000000000) (683946045489/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/8388608) = (28687/4194304) by norm_num] at h3
  have h4 := trig_dbl (28687/4194304) (9999766106131/10000000000000) (499988305309/500000000000) (27357841817/4000000000000) (683946045489/100000000000000) (49997661088663/50000000000000) (99995322178307/100000000000000) (24997661088663/25000000000000) (49995322178307/50000000000000) (341965024173/25000000000000) (341965024207/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/4194304) = (28687/2097152) by norm_num] at h4
  have h5 := trig_dbl (28687/2097152) (24997661088663/25000000000000) (49995322178307/50000000000000) (341965024173/25000000000000) (341965024207/25000000000000) (12497661198073/12500000000000) (99981289588509/100000000000000) (6247661198073/6250000000000) (49981289588509/50000000000000) (170966515569/6250000000000) (2735464249431/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/2097152) = (28687/1048576) by norm_num] at h5
  have h6 := trig_dbl (28687/1048576) (6247661198073/6250000000000) (49981289588509/50000000000000) (170966515569/6250000000000) (2735464249431/100000000000000) (99925172341521/100000000000000) (3122661636163/3125000000000) (49925172341521/50000000000000) (1560161636163/1562500000000) (5468881231309/100000000000000) (5468881232393/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/1048576) = (28687/524288) by norm_num] at h6
  have h7 := trig_dbl (28687/524288) (49925172341521/50000000000000) (1560161636163/1562500000000) (5468881231309/100000000000000) (5468881232393/100000000000000) (49850456666611/50000000000000) (99700913395909/100000000000000) (24850456666611/25000000000000) (49700913395909/50000000000000) (682587094971/6250000000000) (2184278705027/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/524288) = (28687/262144) by norm_num] at h7
  have h8 := trig_dbl (28687/262144) (24850456666611/25000000000000) (49700913395909/50000000000000) (682587094971/6250000000000) (2184278705027/20000000000000) (98807231446257/100000000000000) (49403615847753/50000000000000) (48807231446257/50000000000000) (24403615847753/25000000000000) (10856064655849/50000000000000) (2714016168777/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/262144) = (28687/131072) by norm_num] at h8
  have h9 := trig_dbl (28687/131072) (48807231446257/50000000000000) (24403615847753/25000000000000) (10856064655849/50000000000000) (2714016168777/12500000000000) (95285833657939/100000000000000) (95285834631153/100000000000000) (45285833657939/50000000000000) (45285834631153/50000000000000) (10597089205071/25000000000000) (2649272319497/6250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/131072) = (28687/65536) by norm_num] at h9
  have h10 := trig_dbl (28687/65536) (45285833657939/50000000000000) (45285834631153/50000000000000) (10597089205071/25000000000000) (2649272319497/6250000000000) (4101613460189/5000000000000) (41016136364803/50000000000000) (1601613460189/2500000000000) (16016136364803/25000000000000) (76783683039869/100000000000000) (3071347408733/4000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/65536) = (28687/32768) by norm_num] at h10
  have h11 := trig_dbl (28687/32768) (1601613460189/2500000000000) (16016136364803/25000000000000) (76783683039869/100000000000000) (3071347408733/4000000000000) (41042650813737/100000000000000) (8208531969791/20000000000000) (-8957349186263/50000000000000) (-1791468030209/10000000000000) (6148889013977/6250000000000) (19676447568781/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/32768) = (28687/16384) by norm_num] at h11
  have h12 := trig_dbl (28687/16384) (-8957349186263/50000000000000) (-1791468030209/10000000000000) (6148889013977/6250000000000) (19676447568781/20000000000000) (160467885163/5000000000000) (1604682088893/50000000000000) (-2339532114837/2500000000000) (-23395317911107/25000000000000) (-17624881161877/50000000000000) (-17624860943749/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/16384) = (28687/8192) by norm_num] at h12
  have h13 := trig_dbl (28687/8192) (-2339532114837/2500000000000) (-23395317911107/25000000000000) (-17624881161877/50000000000000) (-17624860943749/50000000000000) (43787272012941/50000000000000) (87574568261659/100000000000000) (18787272012941/25000000000000) (37574568261659/50000000000000) (65974275986889/100000000000000) (16493590199359/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/8192) = (28687/4096) by norm_num] at h13
  have h14 := trig_dbl (28687/4096) (18787272012941/25000000000000) (37574568261659/50000000000000) (65974275986889/100000000000000) (16493590199359/25000000000000) (56473854350117/100000000000000) (56473927202003/100000000000000) (6473854350117/50000000000000) (6473927202003/50000000000000) (49579066752901/50000000000000) (12394790616513/12500000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(28687/4096) = (28687/2048) by norm_num] at h14
  exact h14
theorem rcbox_25_3 : CERT4 2 (617347/1000000) (786563/1000000) (628730166151/100000000000) (3/4) (1) (25/2) (13) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (3/4) (1) (25/2) (13) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (25/2) (13) (36199/4096) (277290769/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (36199/4096) _ _ _ _ (277290769/1600000000) cs_4_25_3.1 cs_4_25_3.2 hx2.1 hx2.2
  have t2 := tproj_lb (617347/1000000) (786563/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (38710803/4000000) (10225319/1000000) (617347/80000) (32888607/4000000) (-10285037074513/1000000000000) (2937551627609/1000000000000) (-436884099643/100000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (25/2) (13) (28687/2048) (54934123/200000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (28687/2048) _ _ _ _ (54934123/200000000) cs_5_25_3.1 cs_5_25_3.2 hx3.1 hx3.2
  have t3 := tproj_lb (617347/1000000) (786563/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (1963065453993/500000000000) (1142319918403/250000000000) (5019809958333/1000000000000) (5670890723959/1000000000000) (-33171491811/50000000000) (1799377785891/500000000000) (48922095397/50000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (13) (438691339/1000000000) (628730166151/100000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_25_1
#print axioms EM.rcbox_25_2
#print axioms EM.rcbox_25_3
