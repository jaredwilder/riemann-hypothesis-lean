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
theorem cs_0_35_3 : ((-48713678789841/50000000000000) ≤ Real.cos (39535/4096) ∧ Real.cos (39535/4096) ≤ (-48713670432541/50000000000000)) ∧ ((-5634234063493/25000000000000) ≤ Real.sin (39535/4096) ∧ Real.sin (39535/4096) ≤ (-11268426449033/50000000000000)) := by
  have h0 := trig_base (39535/67108864) (99999982647033/100000000000000) (19999996529407/20000000000000) (58911737371/100000000000000) (58911737373/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (39535/67108864) (99999982647033/100000000000000) (19999996529407/20000000000000) (58911737371/100000000000000) (58911737373/100000000000000) (99999965294069/100000000000000) (49999982647037/50000000000000) (49999965294069/50000000000000) (24999982647037/25000000000000) (14727931787/12500000000000) (117823454301/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/67108864) = (39535/33554432) by norm_num] at h1
  have h2 := trig_dbl (39535/33554432) (49999965294069/50000000000000) (24999982647037/25000000000000) (14727931787/12500000000000) (117823454301/100000000000000) (24999965294081/25000000000000) (19999972235269/20000000000000) (12499965294081/12500000000000) (9999972235269/10000000000000) (9425869801/4000000000000) (58911686259/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/33554432) = (39535/16777216) by norm_num] at h2
  have h3 := trig_dbl (39535/16777216) (12499965294081/12500000000000) (9999972235269/10000000000000) (9425869801/4000000000000) (58911686259/25000000000000) (49999722353033/50000000000000) (99999444706151/100000000000000) (24999722353033/25000000000000) (49999444706151/50000000000000) (117823045379/25000000000000) (471292181539/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/16777216) = (39535/8388608) by norm_num] at h3
  have h4 := trig_dbl (39535/8388608) (24999722353033/25000000000000) (49999444706151/50000000000000) (117823045379/25000000000000) (471292181539/100000000000000) (49998889418299/50000000000000) (99997778836939/100000000000000) (24998889418299/25000000000000) (49997778836939/50000000000000) (235643473701/25000000000000) (942573894853/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/8388608) = (39535/4194304) by norm_num] at h4
  have h5 := trig_dbl (39535/4194304) (24998889418299/25000000000000) (49997778836939/50000000000000) (235643473701/25000000000000) (942573894853/100000000000000) (49995557771867/50000000000000) (99991115545099/100000000000000) (24995557771867/25000000000000) (49991115545099/50000000000000) (942532022591/50000000000000) (942532022647/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/4194304) = (39535/2097152) by norm_num] at h5
  have h6 := trig_dbl (39535/2097152) (24995557771867/25000000000000) (49991115545099/50000000000000) (942532022591/50000000000000) (942532022647/50000000000000) (49982232666139/50000000000000) (49982232668869/50000000000000) (24982232666139/25000000000000) (24982232668869/25000000000000) (3769458179601/100000000000000) (3769458179929/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/2097152) = (39535/1048576) by norm_num] at h6
  have h7 := trig_dbl (39535/1048576) (24982232666139/25000000000000) (24982232668869/25000000000000) (3769458179601/100000000000000) (3769458179929/100000000000000) (6241119489851/6250000000000) (99857911859441/100000000000000) (3116119489851/3125000000000) (49857911859441/50000000000000) (1506711700289/20000000000000) (301342340117/4000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/1048576) = (39535/524288) by norm_num] at h7
  have h8 := trig_dbl (39535/524288) (3116119489851/3125000000000) (49857911859441/50000000000000) (1506711700289/20000000000000) (301342340117/4000000000000) (99432454912299/100000000000000) (12429056874919/12500000000000) (49432454912299/50000000000000) (6179056874919/6250000000000) (7512149911771/50000000000000) (939018739567/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/524288) = (39535/262144) by norm_num] at h8
  have h9 := trig_dbl (39535/262144) (49432454912299/50000000000000) (6179056874919/6250000000000) (7512149911771/50000000000000) (939018739567/6250000000000) (48871351973129/50000000000000) (97742704290519/100000000000000) (23871351973129/25000000000000) (47742704290519/50000000000000) (7426880236161/25000000000000) (5941504203161/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/262144) = (39535/131072) by norm_num] at h9
  have h10 := trig_dbl (39535/131072) (23871351973129/25000000000000) (47742704290519/50000000000000) (7426880236161/25000000000000) (5941504203161/20000000000000) (91174631204001/100000000000000) (45587316259439/50000000000000) (41174631204001/50000000000000) (20587316259439/25000000000000) (11346539019499/20000000000000) (56732695642479/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/131072) = (39535/65536) by norm_num] at h10
  have h11 := trig_dbl (39535/65536) (41174631204001/50000000000000) (20587316259439/25000000000000) (11346539019499/20000000000000) (56732695642479/100000000000000) (67814010191419/100000000000000) (33907007261293/50000000000000) (17814010191419/50000000000000) (8907007261293/25000000000000) (18687582382787/20000000000000) (93437915795377/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/65536) = (39535/32768) by norm_num] at h11
  have h12 := trig_dbl (39535/32768) (17814010191419/50000000000000) (8907007261293/25000000000000) (18687582382787/20000000000000) (93437915795377/100000000000000) (12693558363999/100000000000000) (12693564536437/100000000000000) (-37306441636001/50000000000000) (-37306435463563/50000000000000) (66580156603989/100000000000000) (66580175557561/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/32768) = (39535/16384) by norm_num] at h12
  have h13 := trig_dbl (39535/16384) (-37306441636001/50000000000000) (-37306435463563/50000000000000) (66580156603989/100000000000000) (66580175557561/100000000000000) (55670805079879/100000000000000) (27835411750807/50000000000000) (5670805079879/50000000000000) (2835411750807/25000000000000) (-49677388671057/50000000000000) (-3974189304801/4000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/16384) = (39535/8192) by norm_num] at h13
  have h14 := trig_dbl (39535/8192) (5670805079879/50000000000000) (2835411750807/25000000000000) (-49677388671057/50000000000000) (-3974189304801/4000000000000) (1286321210159/100000000000000) (1286329567459/100000000000000) (-48713678789841/50000000000000) (-48713670432541/50000000000000) (-5634234063493/25000000000000) (-11268426449033/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/8192) = (39535/4096) by norm_num] at h14
  exact h14
theorem cs_1_35_3 : ((-45858708664083/50000000000000) ≤ Real.cos (62661/4096) ∧ Real.cos (62661/4096) ≤ (-45858674870137/50000000000000)) ∧ ((4981078522221/12500000000000) ≤ Real.sin (62661/4096) ∧ Real.sin (62661/4096) ≤ (39848835708241/100000000000000)) := by
  have h0 := trig_base (62661/67108864) (24999989102047/25000000000000) (99999956408197/100000000000000) (18674430517/20000000000000) (46686076297/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (62661/67108864) (24999989102047/25000000000000) (99999956408197/100000000000000) (18674430517/20000000000000) (46686076297/50000000000000) (19999982563279/20000000000000) (49999956408207/50000000000000) (9999982563279/10000000000000) (24999956408207/25000000000000) (46686055941/25000000000000) (186744223783/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/67108864) = (62661/33554432) by norm_num] at h1
  have h2 := trig_dbl (62661/33554432) (9999982563279/10000000000000) (24999956408207/25000000000000) (46686055941/25000000000000) (186744223783/100000000000000) (24999912816471/25000000000000) (99999651265961/100000000000000) (12499912816471/12500000000000) (49999651265961/50000000000000) (186743898143/50000000000000) (14939511853/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/33554432) = (62661/16777216) by norm_num] at h2
  have h3 := trig_dbl (62661/16777216) (12499912816471/12500000000000) (49999651265961/50000000000000) (186743898143/50000000000000) (14939511853/4000000000000) (249996512671/250000000000) (99998605068709/100000000000000) (124996512671/125000000000) (49998605068709/50000000000000) (373485191327/50000000000000) (373485191367/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/16777216) = (62661/8388608) by norm_num] at h3
  have h4 := trig_dbl (62661/8388608) (124996512671/125000000000) (49998605068709/50000000000000) (373485191327/50000000000000) (373485191367/50000000000000) (99994420351433/100000000000000) (9999442035267/10000000000000) (49994420351433/50000000000000) (4999442035267/5000000000000) (373474771601/25000000000000) (746949543287/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/8388608) = (62661/4194304) by norm_num] at h4
  have h5 := trig_dbl (62661/4194304) (49994420351433/50000000000000) (4999442035267/5000000000000) (373474771601/25000000000000) (746949543287/50000000000000) (99977682651031/100000000000000) (99977682655979/100000000000000) (49977682651031/50000000000000) (49977682655979/50000000000000) (746866188883/25000000000000) (2987464755947/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/4194304) = (62661/2097152) by norm_num] at h5
  have h6 := trig_dbl (62661/2097152) (49977682651031/50000000000000) (49977682655979/50000000000000) (746866188883/25000000000000) (2987464755947/100000000000000) (49955375263343/50000000000000) (9991075054647/10000000000000) (24955375263343/25000000000000) (4991075054647/5000000000000) (1493065654831/25000000000000) (2986131310373/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/2097152) = (62661/1048576) by norm_num] at h6
  have h7 := trig_dbl (62661/1048576) (24955375263343/25000000000000) (4991075054647/5000000000000) (1493065654831/25000000000000) (2986131310373/50000000000000) (99643320725483/100000000000000) (99643320804479/100000000000000) (49643320725483/50000000000000) (49643320804479/50000000000000) (11923204386917/100000000000000) (11923204394483/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/1048576) = (62661/524288) by norm_num] at h7
  have h8 := trig_dbl (62661/524288) (49643320725483/50000000000000) (49643320804479/50000000000000) (11923204386917/100000000000000) (11923204394483/100000000000000) (49289185853063/50000000000000) (98578372019857/100000000000000) (24289185853063/25000000000000) (48578372019857/50000000000000) (739884324319/3125000000000) (5919074607727/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/524288) = (62661/262144) by norm_num] at h8
  have h9 := trig_dbl (62661/262144) (24289185853063/25000000000000) (48578372019857/50000000000000) (739884324319/3125000000000) (5919074607727/25000000000000) (94394327904741/100000000000000) (47197164561993/50000000000000) (44394327904741/50000000000000) (22197164561993/25000000000000) (46006240929669/100000000000000) (46006241329193/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/262144) = (62661/131072) by norm_num] at h9
  have h10 := trig_dbl (62661/131072) (44394327904741/50000000000000) (22197164561993/25000000000000) (46006240929669/100000000000000) (46006241329193/100000000000000) (39417127002273/50000000000000) (2463570572961/3125000000000) (14417127002273/25000000000000) (901070572961/1562500000000) (81696645819849/100000000000000) (81696648773029/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/131072) = (62661/65536) by norm_num] at h10
  have h11 := trig_dbl (62661/65536) (14417127002273/25000000000000) (901070572961/1562500000000) (81696645819849/100000000000000) (81696648773029/100000000000000) (33256568159947/100000000000000) (33256578148609/100000000000000) (-16743431840053/50000000000000) (-16743421851391/50000000000000) (47113236737779/50000000000000) (94226491032201/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/65536) = (62661/32768) by norm_num] at h11
  have h12 := trig_dbl (62661/32768) (-16743431840053/50000000000000) (-16743421851391/50000000000000) (47113236737779/50000000000000) (94226491032201/100000000000000) (2242737402349/20000000000000) (11213700391301/100000000000000) (-7757262597651/10000000000000) (-38786299608699/50000000000000) (-63106993205001/100000000000000) (-31553471899403/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/32768) = (62661/16384) by norm_num] at h12
  have h13 := trig_dbl (62661/16384) (-7757262597651/10000000000000) (-38786299608699/50000000000000) (-63106993205001/100000000000000) (-31553471899403/50000000000000) (6017508149343/10000000000000) (15043780752229/25000000000000) (1017508149343/5000000000000) (2543780752229/12500000000000) (12238424147849/12500000000000) (783260028863/800000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/16384) = (62661/8192) by norm_num] at h13
  have h14 := trig_dbl (62661/8192) (1017508149343/5000000000000) (2543780752229/12500000000000) (12238424147849/12500000000000) (783260028863/800000000000) (4141291335917/100000000000000) (4141325129863/100000000000000) (-45858708664083/50000000000000) (-45858674870137/50000000000000) (4981078522221/12500000000000) (39848835708241/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(62661/8192) = (62661/4096) by norm_num] at h14
  exact h14
theorem cs_2_35_3 : ((5615108435051/6250000000000) ≤ Real.cos (39535/2048) ∧ Real.cos (39535/2048) ≤ (44920900049593/50000000000000)) ∧ ((43914112986521/100000000000000) ≤ Real.sin (39535/2048) ∧ Real.sin (39535/2048) ≤ (1756571317733/4000000000000)) := by
  have h := trig_dbl (39535/4096) (-48713678789841/50000000000000) (-48713670432541/50000000000000) (-5634234063493/25000000000000) (-11268426449033/50000000000000) (11865108435051/12500000000000) (94920900049593/100000000000000) (5615108435051/6250000000000) (44920900049593/50000000000000) (43914112986521/100000000000000) (1756571317733/4000000000000) cs_0_35_3.1 cs_0_35_3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39535/4096) = (39535/2048) by norm_num] at h
  exact h
theorem cs_3_35_3 : ((-22824901621311/25000000000000) ≤ Real.cos (91797/4096) ∧ Real.cos (91797/4096) ≤ (-1426554925957/1562500000000)) ∧ ((-4079707392649/10000000000000) ≤ Real.sin (91797/4096) ∧ Real.sin (91797/4096) ≤ (-40796801266657/100000000000000)) := by
  have h0 := trig_base (91797/134217728) (99999976611237/100000000000000) (99999976611241/100000000000000) (17098522343/25000000000000) (109430543/160000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (91797/134217728) (99999976611237/100000000000000) (99999976611241/100000000000000) (17098522343/25000000000000) (109430543/160000000000) (99999953222479/100000000000000) (12499994152811/12500000000000) (49999953222479/50000000000000) (6249994152811/6250000000000) (547152587/400000000000) (136788146757/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/134217728) = (91797/67108864) by norm_num] at h1
  have h2 := trig_dbl (91797/67108864) (49999953222479/50000000000000) (6249994152811/6250000000000) (547152587/400000000000) (136788146757/100000000000000) (99999812890003/100000000000000) (2499995322251/2500000000000) (49999812890003/50000000000000) (1249995322251/1250000000000) (54715207511/20000000000000) (27357603757/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/67108864) = (91797/33554432) by norm_num] at h2
  have h3 := trig_dbl (91797/33554432) (49999812890003/50000000000000) (1249995322251/1250000000000) (54715207511/20000000000000) (27357603757/10000000000000) (24999812890353/25000000000000) (99999251561561/100000000000000) (12499812890353/12500000000000) (49999251561561/50000000000000) (547150027557/100000000000000) (136787506897/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/33554432) = (91797/16777216) by norm_num] at h3
  have h4 := trig_dbl (91797/16777216) (12499812890353/12500000000000) (49999251561561/50000000000000) (547150027557/100000000000000) (136787506897/25000000000000) (49998503134027/50000000000000) (99997006268651/100000000000000) (24998503134027/25000000000000) (49997006268651/50000000000000) (547141837393/50000000000000) (273570918713/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/16777216) = (91797/8388608) by norm_num] at h4
  have h5 := trig_dbl (91797/8388608) (24998503134027/25000000000000) (49997006268651/50000000000000) (547141837393/50000000000000) (273570918713/25000000000000) (99988025430713/100000000000000) (49994012716551/50000000000000) (49988025430713/50000000000000) (24994012716551/25000000000000) (547109077473/25000000000000) (2188436310051/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/8388608) = (91797/4194304) by norm_num] at h5
  have h6 := trig_dbl (91797/4194304) (49988025430713/50000000000000) (24994012716551/25000000000000) (547109077473/25000000000000) (2188436310051/100000000000000) (3123503358077/3125000000000) (99952107468019/100000000000000) (1561003358077/1562500000000) (49952107468019/50000000000000) (875164879299/20000000000000) (4375824397023/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/4194304) = (91797/2097152) by norm_num] at h6
  have h7 := trig_dbl (91797/2097152) (1561003358077/1562500000000) (49952107468019/50000000000000) (875164879299/20000000000000) (4375824397023/100000000000000) (99808521581677/100000000000000) (99808521619861/100000000000000) (49808521581677/50000000000000) (49808521619861/50000000000000) (8743266018923/100000000000000) (8743266021651/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/2097152) = (91797/1048576) by norm_num] at h7
  have h8 := trig_dbl (91797/1048576) (49808521581677/50000000000000) (49808521619861/50000000000000) (8743266018923/100000000000000) (8743266021651/100000000000000) (19847110577219/20000000000000) (99235553038247/100000000000000) (9847110577219/10000000000000) (49235553038247/50000000000000) (8709783083957/50000000000000) (1088722886669/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/1048576) = (91797/524288) by norm_num] at h8
  have h9 := trig_dbl (91797/524288) (9847110577219/10000000000000) (49235553038247/50000000000000) (8709783083957/50000000000000) (1088722886669/6250000000000) (48482793359989/50000000000000) (48482793659641/50000000000000) (23482793359989/25000000000000) (23482793659641/25000000000000) (17153239426263/50000000000000) (34306478995549/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/524288) = (91797/262144) by norm_num] at h9
  have h10 := trig_dbl (91797/262144) (23482793359989/25000000000000) (23482793659641/25000000000000) (17153239426263/50000000000000) (34306478995549/100000000000000) (8823065343807/10000000000000) (17646131137961/20000000000000) (3823065343807/5000000000000) (7646131137961/10000000000000) (8056119538027/12500000000000) (64448957395303/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/262144) = (91797/131072) by norm_num] at h10
  have h11 := trig_dbl (91797/131072) (3823065343807/5000000000000) (7646131137961/10000000000000) (8056119538027/12500000000000) (64448957395303/100000000000000) (7307914311509/12500000000000) (58463321378897/100000000000000) (1057914311509/6250000000000) (8463321378897/50000000000000) (98557028516471/100000000000000) (9855703598987/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/131072) = (91797/65536) by norm_num] at h11
  have h12 := trig_dbl (91797/65536) (1057914311509/6250000000000) (8463321378897/50000000000000) (98557028516471/100000000000000) (9855703598987/10000000000000) (716276921917/25000000000000) (5730224701/200000000000) (-11783723078083/12500000000000) (-94269775299/100000000000) (834119127739/2500000000000) (4170599348669/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/65536) = (91797/32768) by norm_num] at h12
  have h13 := trig_dbl (91797/32768) (-11783723078083/12500000000000) (-94269775299/100000000000) (834119127739/2500000000000) (4170599348669/12500000000000) (88867905349239/100000000000000) (44433961465903/50000000000000) (38867905349239/50000000000000) (19433961465903/25000000000000) (-62905840376767/100000000000000) (-31452889097821/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/32768) = (91797/16384) by norm_num] at h13
  have h14 := trig_dbl (91797/16384) (38867905349239/50000000000000) (19433961465903/25000000000000) (-62905840376767/100000000000000) (-31452889097821/50000000000000) (7553570331187/12500000000000) (60428617321313/100000000000000) (1303570331187/6250000000000) (10428617321313/50000000000000) (-97800774228987/100000000000000) (-97800633313137/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/16384) = (91797/8192) by norm_num] at h14
  have h15 := trig_dbl (91797/8192) (1303570331187/6250000000000) (10428617321313/50000000000000) (-97800774228987/100000000000000) (-97800633313137/100000000000000) (2175098378689/50000000000000) (135945074043/3125000000000) (-22824901621311/25000000000000) (-1426554925957/1562500000000) (-4079707392649/10000000000000) (-40796801266657/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(91797/8192) = (91797/4096) by norm_num] at h15
  exact h15
theorem cs_4_35_3 : ((24584615053141/25000000000000) ≤ Real.cos (25549/1024) ∧ Real.cos (25549/1024) ≤ (12292313061113/12500000000000)) ∧ ((-18153439214213/100000000000000) ≤ Real.sin (25549/1024) ∧ Real.sin (25549/1024) ≤ (-18153192273737/100000000000000)) := by
  have h0 := trig_base (25549/33554432) (24999992753003/25000000000000) (99999971012017/100000000000000) (76141946109/100000000000000) (76141946113/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (25549/33554432) (24999992753003/25000000000000) (99999971012017/100000000000000) (76141946109/100000000000000) (76141946113/100000000000000) (3124998188251/3125000000000) (99999942024043/100000000000000) (1562498188251/1562500000000) (49999942024043/50000000000000) (152283848073/100000000000000) (76141924041/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/33554432) = (25549/16777216) by norm_num] at h1
  have h2 := trig_dbl (25549/16777216) (1562498188251/1562500000000) (49999942024043/50000000000000) (152283848073/100000000000000) (76141924041/50000000000000) (49999884048131/50000000000000) (99999768096307/100000000000000) (24999884048131/25000000000000) (49999768096307/50000000000000) (304567342993/100000000000000) (76141835753/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/16777216) = (25549/8388608) by norm_num] at h2
  have h3 := trig_dbl (25549/8388608) (24999884048131/25000000000000) (49999768096307/50000000000000) (304567342993/100000000000000) (76141835753/25000000000000) (99999072387199/100000000000000) (4999953619369/5000000000000) (49999072387199/50000000000000) (2499953619369/2500000000000) (609131860773/100000000000000) (609131860813/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/8388608) = (25549/4194304) by norm_num] at h3
  have h4 := trig_dbl (25549/4194304) (49999072387199/50000000000000) (2499953619369/2500000000000) (609131860773/100000000000000) (609131860813/100000000000000) (49998144791607/50000000000000) (99996289583939/100000000000000) (24998144791607/25000000000000) (49996289583939/50000000000000) (243648224001/20000000000000) (121824112009/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/4194304) = (25549/2097152) by norm_num] at h4
  have h5 := trig_dbl (25549/2097152) (24998144791607/25000000000000) (49996289583939/50000000000000) (243648224001/20000000000000) (121824112009/10000000000000) (99985158883543/100000000000000) (24996289721611/25000000000000) (49985158883543/50000000000000) (12496289721611/12500000000000) (2436301432717/100000000000000) (609075358231/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/2097152) = (25549/1048576) by norm_num] at h5
  have h6 := trig_dbl (25549/1048576) (49985158883543/50000000000000) (12496289721611/12500000000000) (2436301432717/100000000000000) (609075358231/25000000000000) (99940644344521/100000000000000) (99940644356123/100000000000000) (49940644344521/50000000000000) (49940644356123/50000000000000) (2435578284051/50000000000000) (6088945711/125000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/1048576) = (25549/524288) by norm_num] at h6
  have h7 := trig_dbl (25549/524288) (49940644344521/50000000000000) (49940644356123/50000000000000) (2435578284051/50000000000000) (6088945711/125000000000) (99762718301837/100000000000000) (99762718348191/100000000000000) (49762718301837/50000000000000) (49762718348191/50000000000000) (4865373954281/50000000000000) (4865373956109/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/524288) = (25549/262144) by norm_num] at h7
  have h8 := trig_dbl (25549/262144) (49762718301837/50000000000000) (49762718348191/50000000000000) (4865373954281/50000000000000) (4865373956109/50000000000000) (99053125311519/100000000000000) (12381640687007/12500000000000) (49053125311519/50000000000000) (6131640687007/6250000000000) (9684569340799/50000000000000) (19369138706919/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/262144) = (25549/131072) by norm_num] at h8
  have h9 := trig_dbl (25549/131072) (49053125311519/50000000000000) (6131640687007/6250000000000) (9684569340799/50000000000000) (19369138706919/100000000000000) (96248364113103/100000000000000) (96248364837273/100000000000000) (46248364113103/50000000000000) (46248364837273/50000000000000) (4750583934623/12500000000000) (38004671669641/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/131072) = (25549/65536) by norm_num] at h9
  have h10 := trig_dbl (25549/65536) (46248364113103/50000000000000) (46248364837273/50000000000000) (4750583934623/12500000000000) (38004671669641/100000000000000) (42778223662763/50000000000000) (85556450004861/100000000000000) (17778223662763/25000000000000) (35556450004861/50000000000000) (2197067355583/3125000000000) (35153078417967/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/65536) = (25549/32768) by norm_num] at h10
  have h11 := trig_dbl (25549/32768) (17778223662763/25000000000000) (35556450004861/50000000000000) (2197067355583/3125000000000) (35153078417967/50000000000000) (12642609464129/25000000000000) (6321305684741/12500000000000) (142609464129/12500000000000) (71305684741/6250000000000) (99993484415257/100000000000000) (99993494022833/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/32768) = (25549/16384) by norm_num] at h11
  have h12 := trig_dbl (25549/16384) (142609464129/12500000000000) (71305684741/6250000000000) (99993484415257/100000000000000) (99993494022833/100000000000000) (520638957/4000000000000) (3254080433/25000000000000) (-1999479361043/2000000000000) (-12496745919567/12500000000000) (285200344577/12500000000000) (1140816729751/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/16384) = (25549/8192) by norm_num] at h12
  have h13 := trig_dbl (25549/8192) (-1999479361043/2000000000000) (-12496745919567/12500000000000) (285200344577/12500000000000) (1140816729751/50000000000000) (99947941490057/100000000000000) (24986985720231/25000000000000) (49947941490057/50000000000000) (12486985720231/12500000000000) (-228103950587/5000000000000) (-456201759021/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/8192) = (25549/4096) by norm_num] at h13
  have h14 := trig_dbl (25549/4096) (49947941490057/50000000000000) (12486985720231/12500000000000) (-228103950587/5000000000000) (-456201759021/10000000000000) (49895937181883/50000000000000) (49895939960721/50000000000000) (24895937181883/25000000000000) (24895939960721/25000000000000) (-9114658475867/100000000000000) (-569658469181/6250000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/4096) = (25549/2048) by norm_num] at h14
  have h15 := trig_dbl (25549/2048) (24895937181883/25000000000000) (24895939960721/25000000000000) (-9114658475867/100000000000000) (-569658469181/6250000000000) (49584615053141/50000000000000) (24792313061113/25000000000000) (24584615053141/25000000000000) (12292313061113/12500000000000) (-18153439214213/100000000000000) (-18153192273737/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(25549/2048) = (25549/1024) by norm_num] at h15
  exact h15
set_option maxHeartbeats 4000000 in
theorem rcbox_35_3 : CERT4 5 (116973/125000) (352289/1000000) (847957835093/1000000000000) (33/64) (17/32) (139/10) (279/20) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (33/64) (17/32) (139/10) (279/20) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 33 34 (691954939/1000000000) (349744919/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (139/10) (279/20) (39535/4096) (3470760641/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39535/4096) _ _ _ _ (3470760641/200000000000) cs_0_35_3.1 cs_0_35_3.2 hx2.1 hx2.2
  have t2 := tproj_lb (116973/125000) (352289/1000000) 2 (s.re - 1) s.im s.re s.im (691954939/1000000000) (349744919/500000000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (-2219154383473/500000000000) (-320997182353/100000000000) (-5349894551211/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 33 34 (557865279/1000000000) (1773513/3125000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (139/10) (279/20) (62661/4096) (1101829137/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (62661/4096) _ _ _ _ (1101829137/40000000000) cs_1_35_3.1 cs_1_35_3.2 hx3.1 hx3.2
  have t3 := tproj_lb (116973/125000) (352289/1000000) 3 (s.re - 1) s.im s.re s.im (557865279/1000000000) (1773513/3125000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (-4228361086877/1000000000000) (2443113352789/500000000000) (367000386921/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 33 34 (478801639/1000000000) (489286033/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (13862943606/10000000000) (13862943616/10000000000) log4_encl s.im (139/10) (279/20) (39535/2048) (3470760641/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39535/2048) _ _ _ _ (3470760641/100000000000) cs_2_35_3.1 cs_2_35_3.2 hx4.1 hx4.2
  have t4 := tproj_lb (116973/125000) (352289/1000000) 4 (s.re - 1) s.im s.re s.im (478801639/1000000000) (489286033/1000000000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (1918967300369/500000000000) (166481686307/31250000000) (27427399461/6250000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 33 34 (212638641/500000000) (218053769/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (16094379118/10000000000) (16094379131/10000000000) log5n_encl s.im (139/10) (279/20) (91797/4096) (2014096731/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (91797/4096) _ _ _ _ (2014096731/50000000000) cs_3_35_3.1 cs_3_35_3.2 hx5.1 hx5.2
  have t5 := tproj_lb (116973/125000) (352289/1000000) 5 (s.re - 1) s.im s.re s.im (212638641/500000000) (218053769/500000000) _ _ _ _ (177741869/40000000) (11189457/2500000) (2107605291/160000000) (4231944571/320000000) (-2133332636829/500000000000) (-5928063967761/1000000000000) (-1111499567513/250000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 33 34 (96504409/250000000) (198488691/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (17917594686/10000000000) (17917594698/10000000000) log6_encl s.im (139/10) (279/20) (25549/1024) (4484929121/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (25549/1024) _ _ _ _ (4484929121/100000000000) cs_4_35_3.1 cs_4_35_3.2 hx6.1 hx6.2
  have t6 := tproj_lb (116973/125000) (352289/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (96504409/250000000) (198488691/500000000) _ _ _ _ (5306107947739/1000000000000) (5342474471993/1000000000000) (5424754299413/1000000000000) (2731702147757/500000000000) (4979969672483/1000000000000) (-1236825588061/1000000000000) (57796785227/40000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (33/64) (17/32) (279/20) (198488691/500000000) (847957835093/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

end EM

#print axioms EM.rcbox_35_3
