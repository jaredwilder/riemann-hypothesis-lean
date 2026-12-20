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
theorem cs_0_0_0 : ((6226540701769/6250000000000) ≤ Real.cos (355/4096) ∧ Real.cos (355/4096) ≤ (49812325652337/50000000000000)) ∧ ((1731229131017/20000000000000) ≤ Real.sin (355/4096) ∧ Real.sin (355/4096) ≤ (8656145657793/100000000000000)) := by
  have h0 := trig_base (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (99999954152373/100000000000000) (49999977076191/50000000000000) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/524288) = (355/262144) by norm_num] at h1
  have h2 := trig_dbl (355/262144) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) (12499977076197/12500000000000) (99999816609613/100000000000000) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/262144) = (355/131072) by norm_num] at h2
  have h3 := trig_dbl (355/131072) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) (99999266439649/100000000000000) (49999633219899/50000000000000) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/131072) = (355/65536) by norm_num] at h3
  have h4 := trig_dbl (355/65536) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) (2499926644503/2500000000000) (99997065780717/100000000000000) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/65536) = (355/32768) by norm_num] at h4
  have h5 := trig_dbl (355/32768) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) (19997652692973/20000000000000) (49994131733627/50000000000000) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/32768) = (355/16384) by norm_num] at h5
  have h6 := trig_dbl (355/16384) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) (9995305936931/10000000000000) (19990611875773/20000000000000) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/16384) = (355/8192) by norm_num] at h6
  have h7 := trig_dbl (355/8192) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) (12476540701769/12500000000000) (99812325652337/100000000000000) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/8192) = (355/4096) by norm_num] at h7
  exact h7
theorem cs_1_0_0 : ((3095630851043/3125000000000) ≤ Real.cos (281/2048) ∧ Real.cos (281/2048) ≤ (247650468519/250000000000)) ∧ ((13677693160267/100000000000000) ≤ Real.sin (281/2048) ∧ Real.sin (281/2048) ≤ (13677693169013/100000000000000)) := by
  have h0 := trig_base (281/524288) (99999985637077/100000000000000) (99999985637079/100000000000000) (10719298803/20000000000000) (53596494017/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (281/524288) (99999985637077/100000000000000) (99999985637079/100000000000000) (10719298803/20000000000000) (53596494017/100000000000000) (24999992818539/25000000000000) (99999971274161/100000000000000) (12499992818539/12500000000000) (49999971274161/50000000000000) (107192972633/100000000000000) (53596486319/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/524288) = (281/262144) by norm_num] at h1
  have h2 := trig_dbl (281/262144) (12499992818539/12500000000000) (49999971274161/50000000000000) (107192972633/100000000000000) (53596486319/50000000000000) (99999885096657/100000000000000) (49999942548339/50000000000000) (49999885096657/50000000000000) (24999942548339/25000000000000) (214385822097/100000000000000) (53596455527/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/262144) = (281/131072) by norm_num] at h2
  have h3 := trig_dbl (281/131072) (49999885096657/50000000000000) (24999942548339/25000000000000) (214385822097/100000000000000) (53596455527/25000000000000) (24999885096789/25000000000000) (99999540387241/100000000000000) (12499885096789/12500000000000) (49999540387241/50000000000000) (13399083089/3125000000000) (428770658871/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/131072) = (281/65536) by norm_num] at h3
  have h4 := trig_dbl (281/65536) (12499885096789/12500000000000) (49999540387241/50000000000000) (13399083089/3125000000000) (428770658871/100000000000000) (99998161557073/100000000000000) (49999080778707/50000000000000) (49998161557073/50000000000000) (24999080778707/25000000000000) (171506686991/20000000000000) (214383358751/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/65536) = (281/32768) by norm_num] at h4
  have h5 := trig_dbl (281/32768) (49998161557073/50000000000000) (24999080778707/25000000000000) (171506686991/20000000000000) (214383358751/25000000000000) (49996323181743/50000000000000) (99992646364851/100000000000000) (24996323181743/25000000000000) (49992646364851/50000000000000) (857501904429/50000000000000) (1715003808969/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/32768) = (281/16384) by norm_num] at h5
  have h6 := trig_dbl (281/16384) (24996323181743/25000000000000) (49992646364851/50000000000000) (857501904429/50000000000000) (1715003808969/100000000000000) (49985293808491/50000000000000) (49985293811221/50000000000000) (24985293808491/25000000000000) (24985293811221/25000000000000) (342950315713/10000000000000) (3429503157447/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/16384) = (281/8192) by norm_num] at h6
  have h7 := trig_dbl (281/8192) (24985293808491/25000000000000) (24985293811221/25000000000000) (342950315713/10000000000000) (3429503157447/100000000000000) (49941192535729/50000000000000) (99882385093287/100000000000000) (24941192535729/25000000000000) (49882385093287/50000000000000) (6854971519843/100000000000000) (3427485760613/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/8192) = (281/4096) by norm_num] at h7
  have h8 := trig_dbl (281/4096) (24941192535729/25000000000000) (49882385093287/50000000000000) (6854971519843/100000000000000) (3427485760613/50000000000000) (6220630851043/6250000000000) (497650468519/500000000000) (3095630851043/3125000000000) (247650468519/250000000000) (13677693160267/100000000000000) (13677693169013/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(281/4096) = (281/2048) by norm_num] at h8
  exact h8
theorem rcbox_0_0 : CERT4 2 (124549/125000) (10459/125000) (260674934297/1000000000000) (1/2) (5/8) (0) (1/4) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (5/8) (0) (1/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (0) (1/4) (355/4096) (355/4096) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (355/4096) _ _ _ _ (355/4096) cs_0_0_0.1 cs_0_0_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (124549/125000) (10459/125000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (-124549/250000) (-352729/1000000) (31377/1000000) (145467/500000) (-539504636213/1000000000000) (-31556251/1000000000000) (-190754850683/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (0) (1/4) (281/2048) (137446041/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (281/2048) _ _ _ _ (137446041/1000000000) cs_1_0_0.1 cs_1_0_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (124549/125000) (10459/125000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (170714297743/62500000000) (1403234918403/500000000000) (-234782760417/1000000000000) (-103092833333/1000000000000) (2330334377783/1000000000000) (-32191413249/500000000000) (1140380635663/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (1/4) (577350271/1000000000) (260674934297/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_2_0_1 : ((48319373200743/50000000000000) ≤ Real.cos (1065/4096) ∧ Real.cos (1065/4096) ≤ (24159686708391/25000000000000)) ∧ ((25708998896953/100000000000000) ≤ Real.sin (1065/4096) ∧ Real.sin (1065/4096) ≤ (25708998936079/100000000000000)) := by
  have h0 := trig_base (1065/2097152) (49999993552677/50000000000000) (19999997421071/20000000000000) (10156631033/20000000000000) (50783155167/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1065/2097152) (49999993552677/50000000000000) (19999997421071/20000000000000) (10156631033/20000000000000) (50783155167/100000000000000) (99999974210709/100000000000000) (12499996776339/12500000000000) (49999974210709/50000000000000) (6249996776339/6250000000000) (101566297233/100000000000000) (50783148619/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/2097152) = (1065/1048576) by norm_num] at h1
  have h2 := trig_dbl (1065/1048576) (49999974210709/50000000000000) (6249996776339/6250000000000) (101566297233/100000000000000) (50783148619/50000000000000) (49999948421431/50000000000000) (799999174743/800000000000) (24999948421431/25000000000000) (399999174743/400000000000) (203132489693/100000000000000) (25391561213/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/1048576) = (1065/524288) by norm_num] at h2
  have h3 := trig_dbl (1065/524288) (24999948421431/25000000000000) (399999174743/400000000000) (203132489693/100000000000000) (25391561213/12500000000000) (99999587371873/100000000000000) (49999793685963/50000000000000) (49999587371873/50000000000000) (24999793685963/25000000000000) (406264141203/100000000000000) (203132070613/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/524288) = (1065/262144) by norm_num] at h3
  have h4 := trig_dbl (1065/262144) (49999587371873/50000000000000) (24999793685963/25000000000000) (406264141203/100000000000000) (203132070613/50000000000000) (49999174747151/50000000000000) (19999669898903/20000000000000) (24999174747151/25000000000000) (9999669898903/10000000000000) (162504315393/20000000000000) (812521577013/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/262144) = (1065/131072) by norm_num] at h4
  have h5 := trig_dbl (1065/131072) (24999174747151/25000000000000) (9999669898903/10000000000000) (162504315393/20000000000000) (812521577013/100000000000000) (49996699043087/50000000000000) (99993398087027/100000000000000) (24996699043087/25000000000000) (49993398087027/50000000000000) (162498951107/10000000000000) (812494755587/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/131072) = (1065/65536) by norm_num] at h5
  have h6 := trig_dbl (1065/65536) (24996699043087/25000000000000) (49993398087027/50000000000000) (162498951107/10000000000000) (812494755587/50000000000000) (49986797044053/50000000000000) (99973594091519/100000000000000) (24986797044053/25000000000000) (49973594091519/50000000000000) (3249549900511/100000000000000) (129981996031/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/65536) = (1065/32768) by norm_num] at h6
  have h7 := trig_dbl (1065/32768) (24986797044053/25000000000000) (49973594091519/50000000000000) (3249549900511/100000000000000) (129981996031/4000000000000) (99894404243311/100000000000000) (99894404256957/100000000000000) (49894404243311/50000000000000) (49894404256957/50000000000000) (6495667507887/100000000000000) (6495667508859/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/32768) = (1065/16384) by norm_num] at h7
  have h8 := trig_dbl (1065/16384) (49894404243311/50000000000000) (49894404256957/50000000000000) (6495667507887/100000000000000) (6495667508859/100000000000000) (99578062991797/100000000000000) (49789031523133/50000000000000) (49578062991797/50000000000000) (24789031523133/25000000000000) (6481949209373/50000000000000) (1620487303029/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/16384) = (1065/8192) by norm_num] at h8
  have h9 := trig_dbl (1065/8192) (49578062991797/50000000000000) (24789031523133/25000000000000) (6481949209373/50000000000000) (1620487303029/12500000000000) (98319373200743/100000000000000) (49159686708391/50000000000000) (48319373200743/50000000000000) (24159686708391/25000000000000) (25708998896953/100000000000000) (25708998936079/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1065/8192) = (1065/4096) by norm_num] at h9
  exact h9
theorem cs_3_0_1 : ((45818785830807/50000000000000) ≤ Real.cos (1687/4096) ∧ Real.cos (1687/4096) ≤ (11454696638197/12500000000000)) ∧ ((10007981931737/25000000000000) ≤ Real.sin (1687/4096) ∧ Real.sin (1687/4096) ≤ (8006385586181/20000000000000)) := by
  have h0 := trig_base (1687/2097152) (24999991911269/25000000000000) (99999967645081/100000000000000) (8044241991/10000000000000) (20110604979/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1687/2097152) (24999991911269/25000000000000) (99999967645081/100000000000000) (8044241991/10000000000000) (20110604979/25000000000000) (49999967645081/50000000000000) (99999935290173/100000000000000) (24999967645081/25000000000000) (49999935290173/50000000000000) (32176957553/20000000000000) (80442393889/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/2097152) = (1687/1048576) by norm_num] at h1
  have h2 := trig_dbl (1687/1048576) (24999967645081/25000000000000) (49999935290173/50000000000000) (32176957553/20000000000000) (80442393889/50000000000000) (19999948232163/20000000000000) (4999987058043/5000000000000) (9999948232163/10000000000000) (2499987058043/2500000000000) (40221144887/12500000000000) (321769159123/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/1048576) = (1687/524288) by norm_num] at h2
  have h3 := trig_dbl (1687/524288) (9999948232163/10000000000000) (2499987058043/2500000000000) (40221144887/12500000000000) (321769159123/100000000000000) (99998964645939/100000000000000) (2499974116153/2500000000000) (49998964645939/50000000000000) (1249974116153/1250000000000) (643534986733/100000000000000) (160883746697/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/524288) = (1687/262144) by norm_num] at h3
  have h4 := trig_dbl (1687/262144) (49998964645939/50000000000000) (1249974116153/1250000000000) (643534986733/100000000000000) (160883746697/25000000000000) (49997929313317/50000000000000) (99995858627359/100000000000000) (24997929313317/25000000000000) (49995858627359/50000000000000) (1287043322003/100000000000000) (1287043322119/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/262144) = (1687/131072) by norm_num] at h4
  have h5 := trig_dbl (1687/131072) (24997929313317/25000000000000) (49995858627359/50000000000000) (1287043322003/100000000000000) (1287043322119/100000000000000) (49991717596287/50000000000000) (3999337407819/4000000000000) (24991717596287/25000000000000) (1999337407819/2000000000000) (160867089933/6250000000000) (1286936719599/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/131072) = (1687/65536) by norm_num] at h5
  have h6 := trig_dbl (1687/65536) (24991717596287/25000000000000) (1999337407819/2000000000000) (160867089933/6250000000000) (1286936719599/50000000000000) (99933751746009/100000000000000) (9993375175761/10000000000000) (49933751746009/50000000000000) (4993375175761/5000000000000) (5146041449141/100000000000000) (5146041449981/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/65536) = (1687/32768) by norm_num] at h6
  have h7 := trig_dbl (1687/32768) (49933751746009/50000000000000) (4993375175761/5000000000000) (5146041449141/100000000000000) (5146041449981/100000000000000) (49867591268641/50000000000000) (797881460669/800000000000) (24867591268641/25000000000000) (397881460669/400000000000) (10278446247843/100000000000000) (10278446251909/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/32768) = (1687/16384) by norm_num] at h7
  have h8 := trig_dbl (1687/16384) (24867591268641/25000000000000) (397881460669/400000000000) (10278446247843/100000000000000) (10278446251909/100000000000000) (9894353528067/10000000000000) (98943535465061/100000000000000) (4894353528067/5000000000000) (48943535465061/50000000000000) (5112004003361/25000000000000) (20448016040587/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/16384) = (1687/8192) by norm_num] at h8
  have h9 := trig_dbl (1687/8192) (4894353528067/5000000000000) (48943535465061/50000000000000) (5112004003361/25000000000000) (20448016040587/100000000000000) (95818785830807/100000000000000) (23954696638197/25000000000000) (45818785830807/50000000000000) (11454696638197/12500000000000) (10007981931737/25000000000000) (8006385586181/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1687/8192) = (1687/4096) by norm_num] at h9
  exact h9
theorem rcbox_0_1 : CERT4 2 (48439/50000) (123757/500000) (199377955399/1000000000000) (1/2) (5/8) (1/4) (1/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (5/8) (1/4) (1/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (1/4) (1/2) (1065/4096) (1734459411/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1065/4096) _ _ _ _ (1734459411/20000000000) cs_2_0_1.1 cs_2_0_1.2 hx2.1 hx2.2
  have t2 := tproj_lb (48439/50000) (123757/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (-845023/2000000) (-479071/2000000) (1340051/4000000) (608147/1000000) (-556189089/1250000000) (1141502467/20000000000) (-274269855109/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (1/4) (1/2) (1687/4096) (1099527281/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (1687/4096) _ _ _ _ (1099527281/8000000000) cs_3_0_1.1 cs_3_0_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (48439/50000) (123757/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (1340814486111/500000000000) (2779442602431/1000000000000) (-143248623481/250000000000) (-431666986111/1000000000000) (1044407072279/500000000000) (-154066813799/500000000000) (224039827627/250000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (1/2) (577350271/1000000000) (199377955399/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_0_2 : ((6226540701769/6250000000000) ≤ Real.cos (355/4096) ∧ Real.cos (355/4096) ≤ (49812325652337/50000000000000)) ∧ ((1731229131017/20000000000000) ≤ Real.sin (355/4096) ∧ Real.sin (355/4096) ≤ (8656145657793/100000000000000)) := by
  have h0 := trig_base (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (99999954152373/100000000000000) (49999977076191/50000000000000) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/524288) = (355/262144) by norm_num] at h1
  have h2 := trig_dbl (355/262144) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) (12499977076197/12500000000000) (99999816609613/100000000000000) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/262144) = (355/131072) by norm_num] at h2
  have h3 := trig_dbl (355/131072) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) (99999266439649/100000000000000) (49999633219899/50000000000000) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/131072) = (355/65536) by norm_num] at h3
  have h4 := trig_dbl (355/65536) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) (2499926644503/2500000000000) (99997065780717/100000000000000) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/65536) = (355/32768) by norm_num] at h4
  have h5 := trig_dbl (355/32768) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) (19997652692973/20000000000000) (49994131733627/50000000000000) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/32768) = (355/16384) by norm_num] at h5
  have h6 := trig_dbl (355/16384) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) (9995305936931/10000000000000) (19990611875773/20000000000000) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/16384) = (355/8192) by norm_num] at h6
  have h7 := trig_dbl (355/8192) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) (12476540701769/12500000000000) (99812325652337/100000000000000) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/8192) = (355/4096) by norm_num] at h7
  exact h7
theorem cs_4_0_2 : ((12312677830903/12500000000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (49250711475779/50000000000000)) ∧ ((2155913729673/12500000000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (8623654928001/50000000000000)) := by
  have h := trig_dbl (355/4096) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) (24812677830903/25000000000000) (99250711475779/100000000000000) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) cs_0_0_2.1 cs_0_0_2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/4096) = (355/2048) by norm_num] at h
  exact h
theorem cs_5_0_2 : ((9625179526211/10000000000000) ≤ Real.cos (1125/4096) ∧ Real.cos (1125/4096) ≤ (1503934311757/1562500000000)) ∧ ((27121796692021/100000000000000) ≤ Real.sin (1125/4096) ∧ Real.sin (1125/4096) ≤ (1695112297319/6250000000000)) := by
  have h0 := trig_base (1125/2097152) (99999985611509/100000000000000) (99999985611511/100000000000000) (13411044431/25000000000000) (26822088863/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1125/2097152) (99999985611509/100000000000000) (99999985611511/100000000000000) (13411044431/25000000000000) (26822088863/50000000000000) (4999998561151/5000000000000) (3999998848921/4000000000000) (2499998561151/2500000000000) (1999998848921/2000000000000) (10728834001/10000000000000) (21457668003/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/2097152) = (1125/1048576) by norm_num] at h1
  have h2 := trig_dbl (1125/1048576) (2499998561151/2500000000000) (1999998848921/2000000000000) (10728834001/10000000000000) (21457668003/20000000000000) (99999884892113/100000000000000) (49999942446067/50000000000000) (49999884892113/50000000000000) (24999942446067/25000000000000) (107288278261/50000000000000) (214576556533/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/1048576) = (1125/524288) by norm_num] at h2
  have h3 := trig_dbl (1125/524288) (49999884892113/50000000000000) (24999942446067/25000000000000) (107288278261/50000000000000) (214576556533/100000000000000) (99999539568981/100000000000000) (49999769784533/50000000000000) (49999539568981/50000000000000) (24999769784533/25000000000000) (85830425013/20000000000000) (429152125089/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/524288) = (1125/262144) by norm_num] at h3
  have h4 := trig_dbl (1125/262144) (49999539568981/50000000000000) (24999769784533/25000000000000) (85830425013/20000000000000) (429152125089/100000000000000) (99998158284403/100000000000000) (12499769785593/12500000000000) (49998158284403/50000000000000) (6249769785593/6250000000000) (858296346331/100000000000000) (429148173191/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/262144) = (1125/131072) by norm_num] at h4
  have h5 := trig_dbl (1125/131072) (49998158284403/50000000000000) (6249769785593/6250000000000) (858296346331/100000000000000) (429148173191/50000000000000) (12499079159161/12500000000000) (99992633274653/100000000000000) (6249079159161/6250000000000) (49992633274653/50000000000000) (1716529463151/100000000000000) (343305892653/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/131072) = (1125/65536) by norm_num] at h5
  have h6 := trig_dbl (1125/65536) (6249079159161/6250000000000) (49992633274653/50000000000000) (1716529463151/100000000000000) (343305892653/20000000000000) (49985267631949/50000000000000) (49985267634679/50000000000000) (24985267631949/25000000000000) (24985267634679/25000000000000) (858138279541/25000000000000) (1716276559243/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/65536) = (1125/32768) by norm_num] at h6
  have h7 := trig_dbl (1125/32768) (24985267631949/25000000000000) (24985267634679/25000000000000) (858138279541/25000000000000) (1716276559243/50000000000000) (49941087891209/50000000000000) (99882175804247/100000000000000) (24941087891209/25000000000000) (49882175804247/50000000000000) (428816291591/6250000000000) (137221213337/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/32768) = (1125/16384) by norm_num] at h7
  have h8 := trig_dbl (1125/16384) (24941087891209/25000000000000) (49882175804247/50000000000000) (428816291591/6250000000000) (137221213337/2000000000000) (99529258431521/100000000000000) (99529258518633/100000000000000) (49529258431521/50000000000000) (49529258518633/50000000000000) (3422446341681/25000000000000) (13689785375497/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/16384) = (1125/8192) by norm_num] at h8
  have h9 := trig_dbl (1125/8192) (49529258431521/50000000000000) (49529258518633/50000000000000) (3422446341681/25000000000000) (13689785375497/100000000000000) (19625179526211/20000000000000) (3066434311757/3125000000000) (9625179526211/10000000000000) (1503934311757/1562500000000) (27121796692021/100000000000000) (1695112297319/6250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/8192) = (1125/4096) by norm_num] at h9
  exact h9
theorem rcbox_0_2 : CERT4 2 (987127/1000000) (159307/1000000) (75760546239/1000000000000) (5/8) (3/4) (0) (1/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (5/8) (3/4) (0) (1/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (0) (1/2) (355/2048) (355/2048) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (355/2048) _ _ _ _ (355/2048) cs_4_0_2.1 cs_4_0_2.2 hx2.1 hx2.2
  have t2 := tproj_lb (987127/1000000) (159307/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (-2961381/8000000) (-668513/4000000) (159307/4000000) (4426429/8000000) (-428790967981/1000000000000) (-479573359/1000000000000) (-278347509547/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (0) (1/2) (1125/4096) (1125/4096) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (1125/4096) _ _ _ _ (1125/4096) cs_5_0_2.1 cs_5_0_2.2 hx3.1 hx3.2
  have t3 := tproj_lb (987127/1000000) (159307/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (552602606163/200000000000) (2873781887153/1000000000000) (-228588950521/500000000000) (-192270685329/1000000000000) (190056545123/100000000000) (-62390630487/250000000000) (362140340393/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (1/2) (125816971/250000000) (75760546239/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_0_3 : ((6226540701769/6250000000000) ≤ Real.cos (355/4096) ∧ Real.cos (355/4096) ≤ (49812325652337/50000000000000)) ∧ ((1731229131017/20000000000000) ≤ Real.sin (355/4096) ∧ Real.sin (355/4096) ≤ (8656145657793/100000000000000)) := by
  have h0 := trig_base (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (355/524288) (12499997134523/12500000000000) (24999994269047/25000000000000) (67710871289/100000000000000) (16927717823/25000000000000) (99999954152373/100000000000000) (49999977076191/50000000000000) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/524288) = (355/262144) by norm_num] at h1
  have h2 := trig_dbl (355/262144) (49999954152373/50000000000000) (24999977076191/25000000000000) (67710855767/50000000000000) (135421711541/100000000000000) (12499977076197/12500000000000) (99999816609613/100000000000000) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/262144) = (355/131072) by norm_num] at h2
  have h3 := trig_dbl (355/131072) (6249977076197/6250000000000) (49999816609613/50000000000000) (270843174717/100000000000000) (67710793683/25000000000000) (99999266439649/100000000000000) (49999633219899/50000000000000) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/131072) = (355/65536) by norm_num] at h3
  have h4 := trig_dbl (355/65536) (49999266439649/50000000000000) (24999633219899/25000000000000) (67710545329/12500000000000) (541684362663/100000000000000) (2499926644503/2500000000000) (99997065780717/100000000000000) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/65536) = (355/32768) by norm_num] at h4
  have h5 := trig_dbl (355/32768) (1249926644503/1250000000000) (49997065780717/50000000000000) (1083352830937/100000000000000) (1083352831003/100000000000000) (19997652692973/20000000000000) (49994131733627/50000000000000) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/32768) = (355/16384) by norm_num] at h5
  have h6 := trig_dbl (355/16384) (9997652692973/10000000000000) (24994131733627/25000000000000) (2166578510057/100000000000000) (270822313777/12500000000000) (9995305936931/10000000000000) (19990611875773/20000000000000) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/16384) = (355/8192) by norm_num] at h6
  have h7 := trig_dbl (355/8192) (4995305936931/5000000000000) (9990611875773/10000000000000) (4332139895121/100000000000000) (4332139895647/100000000000000) (12476540701769/12500000000000) (99812325652337/100000000000000) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/8192) = (355/4096) by norm_num] at h7
  exact h7
theorem cs_4_0_3 : ((12312677830903/12500000000000) ≤ Real.cos (355/2048) ∧ Real.cos (355/2048) ≤ (49250711475779/50000000000000)) ∧ ((2155913729673/12500000000000) ≤ Real.sin (355/2048) ∧ Real.sin (355/2048) ≤ (8623654928001/50000000000000)) := by
  have h := trig_dbl (355/4096) (6226540701769/6250000000000) (49812325652337/50000000000000) (1731229131017/20000000000000) (8656145657793/100000000000000) (24812677830903/25000000000000) (99250711475779/100000000000000) (12312677830903/12500000000000) (49250711475779/50000000000000) (2155913729673/12500000000000) (8623654928001/50000000000000) cs_0_0_3.1 cs_0_0_3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(355/4096) = (355/2048) by norm_num] at h
  exact h
theorem cs_5_0_3 : ((9625179526211/10000000000000) ≤ Real.cos (1125/4096) ∧ Real.cos (1125/4096) ≤ (1503934311757/1562500000000)) ∧ ((27121796692021/100000000000000) ≤ Real.sin (1125/4096) ∧ Real.sin (1125/4096) ≤ (1695112297319/6250000000000)) := by
  have h0 := trig_base (1125/2097152) (99999985611509/100000000000000) (99999985611511/100000000000000) (13411044431/25000000000000) (26822088863/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1125/2097152) (99999985611509/100000000000000) (99999985611511/100000000000000) (13411044431/25000000000000) (26822088863/50000000000000) (4999998561151/5000000000000) (3999998848921/4000000000000) (2499998561151/2500000000000) (1999998848921/2000000000000) (10728834001/10000000000000) (21457668003/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/2097152) = (1125/1048576) by norm_num] at h1
  have h2 := trig_dbl (1125/1048576) (2499998561151/2500000000000) (1999998848921/2000000000000) (10728834001/10000000000000) (21457668003/20000000000000) (99999884892113/100000000000000) (49999942446067/50000000000000) (49999884892113/50000000000000) (24999942446067/25000000000000) (107288278261/50000000000000) (214576556533/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/1048576) = (1125/524288) by norm_num] at h2
  have h3 := trig_dbl (1125/524288) (49999884892113/50000000000000) (24999942446067/25000000000000) (107288278261/50000000000000) (214576556533/100000000000000) (99999539568981/100000000000000) (49999769784533/50000000000000) (49999539568981/50000000000000) (24999769784533/25000000000000) (85830425013/20000000000000) (429152125089/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/524288) = (1125/262144) by norm_num] at h3
  have h4 := trig_dbl (1125/262144) (49999539568981/50000000000000) (24999769784533/25000000000000) (85830425013/20000000000000) (429152125089/100000000000000) (99998158284403/100000000000000) (12499769785593/12500000000000) (49998158284403/50000000000000) (6249769785593/6250000000000) (858296346331/100000000000000) (429148173191/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/262144) = (1125/131072) by norm_num] at h4
  have h5 := trig_dbl (1125/131072) (49998158284403/50000000000000) (6249769785593/6250000000000) (858296346331/100000000000000) (429148173191/50000000000000) (12499079159161/12500000000000) (99992633274653/100000000000000) (6249079159161/6250000000000) (49992633274653/50000000000000) (1716529463151/100000000000000) (343305892653/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/131072) = (1125/65536) by norm_num] at h5
  have h6 := trig_dbl (1125/65536) (6249079159161/6250000000000) (49992633274653/50000000000000) (1716529463151/100000000000000) (343305892653/20000000000000) (49985267631949/50000000000000) (49985267634679/50000000000000) (24985267631949/25000000000000) (24985267634679/25000000000000) (858138279541/25000000000000) (1716276559243/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/65536) = (1125/32768) by norm_num] at h6
  have h7 := trig_dbl (1125/32768) (24985267631949/25000000000000) (24985267634679/25000000000000) (858138279541/25000000000000) (1716276559243/50000000000000) (49941087891209/50000000000000) (99882175804247/100000000000000) (24941087891209/25000000000000) (49882175804247/50000000000000) (428816291591/6250000000000) (137221213337/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/32768) = (1125/16384) by norm_num] at h7
  have h8 := trig_dbl (1125/16384) (24941087891209/25000000000000) (49882175804247/50000000000000) (428816291591/6250000000000) (137221213337/2000000000000) (99529258431521/100000000000000) (99529258518633/100000000000000) (49529258431521/50000000000000) (49529258518633/50000000000000) (3422446341681/25000000000000) (13689785375497/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/16384) = (1125/8192) by norm_num] at h8
  have h9 := trig_dbl (1125/8192) (49529258431521/50000000000000) (49529258518633/50000000000000) (3422446341681/25000000000000) (13689785375497/100000000000000) (19625179526211/20000000000000) (3066434311757/3125000000000) (9625179526211/10000000000000) (1503934311757/1562500000000) (27121796692021/100000000000000) (1695112297319/6250000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1125/8192) = (1125/4096) by norm_num] at h9
  exact h9
theorem rcbox_0_3 : CERT4 2 (988657/1000000) (1869/12500) (29934375799/200000000000) (3/4) (1) (0) (1/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (3/4) (1) (0) (1/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (0) (1/2) (355/2048) (355/2048) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (355/2048) _ _ _ _ (355/2048) cs_4_0_3.1 cs_4_0_3.2 hx2.1 hx2.2
  have t2 := tproj_lb (988657/1000000) (1869/12500) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (-988657/4000000) (1869/25000) (0) (1063417/2000000) (-143151857877/500000000000) (-115213971/250000000000) (-42627808723/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (0) (1/2) (1125/4096) (1125/4096) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (1125/4096) _ _ _ _ (1125/4096) cs_5_0_3.1 cs_5_0_3.2 hx3.1 hx3.2
  have t3 := tproj_lb (988657/1000000) (1869/12500) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (141518697309/50000000000) (3005427666667/1000000000000) (-5607/12500) (-41789329861/250000000000) (1946900313599/1000000000000) (-30607276891/125000000000) (567347363887/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (1/2) (438691339/1000000000) (29934375799/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_0_0
#print axioms EM.rcbox_0_1
#print axioms EM.rcbox_0_2
#print axioms EM.rcbox_0_3
