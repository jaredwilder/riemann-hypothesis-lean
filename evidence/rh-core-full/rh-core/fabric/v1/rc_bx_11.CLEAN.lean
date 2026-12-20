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
theorem cs_0_8_0 : ((-49044697996139/50000000000000) ≤ Real.cos (6033/2048) ∧ Real.cos (6033/2048) ≤ (-49044695414831/50000000000000)) ∧ ((4863578581479/25000000000000) ≤ Real.sin (6033/2048) ∧ Real.sin (6033/2048) ≤ (19454342109867/100000000000000)) := by
  have h0 := trig_base (6033/8388608) (99999974138311/100000000000000) (19999994827663/20000000000000) (8989869773/12500000000000) (17979739547/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6033/8388608) (99999974138311/100000000000000) (19999994827663/20000000000000) (8989869773/12500000000000) (17979739547/25000000000000) (24999987069157/25000000000000) (99999948276637/100000000000000) (12499987069157/12500000000000) (49999948276637/50000000000000) (143837879169/100000000000000) (71918939589/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/8388608) = (6033/4194304) by norm_num] at h1
  have h2 := trig_dbl (6033/4194304) (12499987069157/12500000000000) (49999948276637/50000000000000) (143837879169/100000000000000) (71918939589/50000000000000) (99999793106619/100000000000000) (3124993534583/3125000000000) (49999793106619/50000000000000) (1562493534583/1562500000000) (143837730373/50000000000000) (57535092153/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/4194304) = (6033/2097152) by norm_num] at h2
  have h3 := trig_dbl (6033/2097152) (49999793106619/50000000000000) (1562493534583/1562500000000) (143837730373/50000000000000) (57535092153/20000000000000) (24999793107047/25000000000000) (99999172428337/100000000000000) (12499793107047/12500000000000) (49999172428337/50000000000000) (287674270383/50000000000000) (115069708161/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/2097152) = (6033/1048576) by norm_num] at h3
  have h4 := trig_dbl (6033/1048576) (12499793107047/12500000000000) (49999172428337/50000000000000) (287674270383/50000000000000) (115069708161/20000000000000) (99996689740147/100000000000000) (99996689740743/100000000000000) (49996689740147/50000000000000) (49996689740743/50000000000000) (575339017921/50000000000000) (46027121437/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/1048576) = (6033/524288) by norm_num] at h4
  have h5 := trig_dbl (6033/524288) (49996689740147/50000000000000) (49996689740743/50000000000000) (575339017921/50000000000000) (46027121437/4000000000000) (999867593989/1000000000000) (19997351880257/20000000000000) (499867593989/500000000000) (9997351880257/10000000000000) (2301203709951/100000000000000) (1150601855073/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/524288) = (6033/262144) by norm_num] at h5
  have h6 := trig_dbl (6033/262144) (499867593989/500000000000) (9997351880257/10000000000000) (2301203709951/100000000000000) (1150601855073/50000000000000) (4997352230407/5000000000000) (99947044617679/100000000000000) (2497352230407/2500000000000) (49947044617679/50000000000000) (4601188647087/100000000000000) (4601188647697/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/262144) = (6033/131072) by norm_num] at h6
  have h7 := trig_dbl (6033/131072) (2497352230407/2500000000000) (49947044617679/50000000000000) (4601188647087/100000000000000) (4601188647697/100000000000000) (99788290603501/100000000000000) (99788290641617/100000000000000) (49788290603501/50000000000000) (49788290641617/50000000000000) (459631549213/5000000000000) (2298157746809/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/131072) = (6033/65536) by norm_num] at h7
  have h8 := trig_dbl (6033/65536) (49788290603501/50000000000000) (49788290641617/50000000000000) (459631549213/5000000000000) (2298157746809/25000000000000) (49577477624373/50000000000000) (49577477700283/50000000000000) (24577477624373/25000000000000) (24577477700283/25000000000000) (18307415314203/100000000000000) (9153707667073/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/65536) = (6033/32768) by norm_num] at h8
  have h9 := trig_dbl (6033/32768) (24577477624373/25000000000000) (24577477700283/25000000000000) (18307415314203/100000000000000) (9153707667073/50000000000000) (12081048127531/12500000000000) (48324192808633/50000000000000) (5831048127531/6250000000000) (23324192808633/25000000000000) (17998003609797/50000000000000) (140609403789/390625000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/32768) = (6033/16384) by norm_num] at h9
  have h10 := trig_dbl (6033/16384) (5831048127531/6250000000000) (23324192808633/25000000000000) (17998003609797/50000000000000) (140609403789/390625000000) (87042872999891/100000000000000) (43521437613943/50000000000000) (37042872999891/50000000000000) (18521437613943/25000000000000) (67166224158849/100000000000000) (67166225299079/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/16384) = (6033/8192) by norm_num] at h10
  have h11 := trig_dbl (6033/8192) (37042872999891/50000000000000) (18521437613943/25000000000000) (67166224158849/100000000000000) (67166225299079/100000000000000) (27443488801721/50000000000000) (1097739684119/2000000000000) (2443488801721/25000000000000) (97739684119/1000000000000) (49760598227969/50000000000000) (3980848165251/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/8192) = (6033/4096) by norm_num] at h11
  have h12 := trig_dbl (6033/4096) (2443488801721/25000000000000) (97739684119/1000000000000) (49760598227969/50000000000000) (3980848165251/4000000000000) (955302003861/100000000000000) (955304585169/100000000000000) (-49044697996139/50000000000000) (-49044695414831/50000000000000) (4863578581479/25000000000000) (19454342109867/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6033/4096) = (6033/2048) by norm_num] at h12
  exact h12
theorem cs_1_8_0 : ((-107965444263/2500000000000) ≤ Real.cos (19125/4096) ∧ Real.cos (19125/4096) ≤ (-431857950477/10000000000000)) ∧ ((-4995336299841/5000000000000) ≤ Real.sin (19125/4096) ∧ Real.sin (19125/4096) ≤ (-9990667949451/10000000000000)) := by
  have h0 := trig_base (19125/33554432) (49999991878371/50000000000000) (12499997969593/12500000000000) (56996938479/100000000000000) (56996938481/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (19125/33554432) (49999991878371/50000000000000) (12499997969593/12500000000000) (56996938479/100000000000000) (56996938481/100000000000000) (49999983756743/50000000000000) (99999967513491/100000000000000) (24999983756743/25000000000000) (49999967513491/50000000000000) (113993858441/100000000000000) (56996929223/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/33554432) = (19125/16777216) by norm_num] at h1
  have h2 := trig_dbl (19125/16777216) (24999983756743/25000000000000) (49999967513491/50000000000000) (113993858441/100000000000000) (56996929223/50000000000000) (49999935026993/50000000000000) (99999870054007/100000000000000) (24999935026993/25000000000000) (49999870054007/50000000000000) (227987568751/100000000000000) (113993784381/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/16777216) = (19125/8388608) by norm_num] at h2
  have h3 := trig_dbl (19125/8388608) (24999935026993/25000000000000) (49999870054007/50000000000000) (227987568751/100000000000000) (113993784381/50000000000000) (99999480216619/100000000000000) (781245939193/781250000000) (49999480216619/50000000000000) (390620939193/390625000000) (227986976229/50000000000000) (227986976241/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/8388608) = (19125/4194304) by norm_num] at h3
  have h4 := trig_dbl (19125/4194304) (49999480216619/50000000000000) (390620939193/390625000000) (227986976229/50000000000000) (227986976241/50000000000000) (49998960438641/50000000000000) (99997920877623/100000000000000) (24998960438641/25000000000000) (49997920877623/50000000000000) (28498075769/3125000000000) (911938424659/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/4194304) = (19125/2097152) by norm_num] at h4
  have h5 := trig_dbl (19125/2097152) (24998960438641/25000000000000) (49997920877623/50000000000000) (28498075769/3125000000000) (911938424659/100000000000000) (49995841841019/50000000000000) (49995841841701/50000000000000) (24995841841019/25000000000000) (24995841841701/25000000000000) (91190050397/5000000000000) (364760201611/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/2097152) = (19125/1048576) by norm_num] at h5
  have h6 := trig_dbl (19125/1048576) (24995841841019/25000000000000) (24995841841701/25000000000000) (91190050397/5000000000000) (364760201611/20000000000000) (99966737494597/100000000000000) (99966737500053/100000000000000) (49966737494597/50000000000000) (49966737500053/50000000000000) (911748830879/25000000000000) (3646995323847/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/1048576) = (19125/524288) by norm_num] at h6
  have h7 := trig_dbl (19125/524288) (49966737494597/50000000000000) (49966737500053/50000000000000) (911748830879/25000000000000) (3646995323847/100000000000000) (49933497117079/50000000000000) (99866994255969/100000000000000) (24933497117079/25000000000000) (49866994255969/50000000000000) (1457827663793/20000000000000) (911142290053/12500000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/524288) = (19125/262144) by norm_num] at h7
  have h8 := trig_dbl (19125/262144) (24933497117079/25000000000000) (49866994255969/50000000000000) (1457827663793/20000000000000) (911142290053/12500000000000) (99468684557981/100000000000000) (49734342322497/50000000000000) (49468684557981/50000000000000) (24734342322497/25000000000000) (1817437092619/12500000000000) (7269748375111/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/262144) = (19125/131072) by norm_num] at h8
  have h9 := trig_dbl (19125/131072) (49468684557981/50000000000000) (24734342322497/25000000000000) (1817437092619/12500000000000) (7269748375111/50000000000000) (97886030075881/100000000000000) (19577206084047/20000000000000) (47886030075881/50000000000000) (9577206084047/10000000000000) (28769991116397/100000000000000) (14384995592673/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/131072) = (19125/65536) by norm_num] at h9
  have h10 := trig_dbl (19125/65536) (47886030075881/50000000000000) (9577206084047/10000000000000) (28769991116397/100000000000000) (14384995592673/50000000000000) (91722875057127/100000000000000) (91722876376307/100000000000000) (41722875057127/50000000000000) (41722876376307/50000000000000) (6888403299413/12500000000000) (11021445384731/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/65536) = (19125/32768) by norm_num] at h10
  have h11 := trig_dbl (19125/32768) (41722875057127/50000000000000) (41722876376307/50000000000000) (6888403299413/12500000000000) (11021445384731/20000000000000) (13926386424261/20000000000000) (8703992065563/12500000000000) (3926386424261/10000000000000) (2453992065563/6250000000000) (91969276865443/100000000000000) (91969280655071/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/32768) = (19125/16384) by norm_num] at h11
  have h12 := trig_dbl (19125/16384) (3926386424261/10000000000000) (2453992065563/6250000000000) (91969276865443/100000000000000) (91969280655071/100000000000000) (15416510352621/100000000000000) (15416517268087/100000000000000) (-34583489647379/50000000000000) (-34583482731913/50000000000000) (14444276805343/20000000000000) (36110701600493/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/16384) = (19125/8192) by norm_num] at h12
  have h13 := trig_dbl (19125/8192) (-34583489647379/50000000000000) (-34583482731913/50000000000000) (14444276805343/20000000000000) (36110701600493/50000000000000) (2392034555737/5000000000000) (9568142049523/20000000000000) (-107965444263/2500000000000) (-431857950477/10000000000000) (-4995336299841/5000000000000) (-9990667949451/10000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19125/8192) = (19125/4096) by norm_num] at h13
  exact h13
theorem rcbox_8_0 : CERT4 2 (-214737/1000000) (976569/1000000) (402161168991/1000000000000) (1/2) (1) (4) (9/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (4) (9/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (4) (9/2) (6033/2048) (3467230647/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6033/2048) _ _ _ _ (3467230647/20000000000) cs_0_8_0.1 cs_0_8_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-214737/1000000) (976569/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (976569/250000) (4501929/1000000) (-1932633/2000000) (-741327/2000000) (-5196376274073/1000000000000) (-7110252539/20000000000) (-490722287547/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (4) (9/2) (19125/4096) (10989611997/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (19125/4096) _ _ _ _ (10989611997/40000000000) cs_1_8_0.1 cs_1_8_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-214737/1000000) (976569/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (702182833333/500000000000) (1851105416667/1000000000000) (-1502838354167/500000000000) (-2558936958333/1000000000000) (-147128856211/250000000000) (926752919003/500000000000) (421663469367/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (9/2) (577350271/1000000000) (402161168991/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_9_0 : ((-2471595065321/2500000000000) ≤ Real.cos (6743/2048) ∧ Real.cos (6743/2048) ≤ (-988637975057/1000000000000)) ∧ ((-15031618638223/100000000000000) ≤ Real.sin (6743/2048) ∧ Real.sin (6743/2048) ≤ (-15031583109953/100000000000000)) := by
  have h0 := trig_base (6743/8388608) (19999993538601/20000000000000) (99999967693011/100000000000000) (16076563057/20000000000000) (8038281529/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6743/8388608) (19999993538601/20000000000000) (99999967693011/100000000000000) (16076563057/20000000000000) (8038281529/10000000000000) (4999996769301/5000000000000) (99999935386033/100000000000000) (2499996769301/2500000000000) (49999935386033/50000000000000) (160765578631/100000000000000) (80382789321/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/8388608) = (6743/4194304) by norm_num] at h1
  have h2 := trig_dbl (6743/4194304) (2499996769301/2500000000000) (49999935386033/50000000000000) (160765578631/100000000000000) (80382789321/50000000000000) (49999870772123/50000000000000) (99999741544299/100000000000000) (24999870772123/25000000000000) (49999741544299/50000000000000) (321530741753/100000000000000) (20095671361/6250000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/4194304) = (6743/2097152) by norm_num] at h2
  have h3 := trig_dbl (6743/2097152) (24999870772123/25000000000000) (49999741544299/50000000000000) (321530741753/100000000000000) (20095671361/6250000000000) (19999793235931/20000000000000) (24999741544967/25000000000000) (9999793235931/10000000000000) (12499741544967/12500000000000) (643058159447/100000000000000) (321529079747/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/2097152) = (6743/1048576) by norm_num] at h3
  have h4 := trig_dbl (6743/1048576) (9999793235931/10000000000000) (12499741544967/12500000000000) (643058159447/100000000000000) (321529079747/50000000000000) (99995864761371/100000000000000) (6249741547639/6250000000000) (49995864761371/50000000000000) (3124741547639/3125000000000) (1286089726629/100000000000000) (128608972673/10000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/1048576) = (6743/524288) by norm_num] at h4
  have h5 := trig_dbl (6743/524288) (49995864761371/50000000000000) (3124741547639/3125000000000) (1286089726629/100000000000000) (128608972673/10000000000000) (99983459729491/100000000000000) (12497932466613/12500000000000) (49983459729491/50000000000000) (6247932466613/6250000000000) (2571966721741/100000000000000) (642991680497/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/524288) = (6743/262144) by norm_num] at h5
  have h6 := trig_dbl (6743/262144) (49983459729491/50000000000000) (6247932466613/6250000000000) (2571966721741/100000000000000) (642991680497/25000000000000) (19986769972237/20000000000000) (49966924937417/50000000000000) (9986769972237/10000000000000) (24966924937417/25000000000000) (5142231802469/100000000000000) (1028446360663/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/262144) = (6743/131072) by norm_num] at h6
  have h7 := trig_dbl (6743/131072) (9986769972237/10000000000000) (24966924937417/25000000000000) (5142231802469/100000000000000) (1028446360663/20000000000000) (49867787239187/50000000000000) (99735574532899/100000000000000) (24867787239187/25000000000000) (49735574532899/50000000000000) (2054171446207/20000000000000) (5135428617767/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/131072) = (6743/65536) by norm_num] at h7
  have h8 := trig_dbl (6743/65536) (24867787239187/25000000000000) (49735574532899/50000000000000) (2054171446207/20000000000000) (5135428617767/50000000000000) (19789018949551/20000000000000) (98945094964703/100000000000000) (9789018949551/10000000000000) (48945094964703/50000000000000) (4086615878167/20000000000000) (20433079422187/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/65536) = (6743/32768) by norm_num] at h8
  have h9 := trig_dbl (6743/32768) (9789018949551/10000000000000) (48945094964703/50000000000000) (4086615878167/20000000000000) (20433079422187/100000000000000) (23956222998667/25000000000000) (11978111605519/12500000000000) (11456222998667/12500000000000) (5728111605519/6250000000000) (625061879233/1562500000000) (40003960509611/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/32768) = (6743/16384) by norm_num] at h9
  have h10 := trig_dbl (6743/16384) (11456222998667/12500000000000) (5728111605519/6250000000000) (625061879233/1562500000000) (40003960509611/100000000000000) (83996829052919/100000000000000) (83996832167121/100000000000000) (33996829052919/50000000000000) (33996832167121/50000000000000) (73327086350941/100000000000000) (14665417629557/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/16384) = (6743/8192) by norm_num] at h10
  have h11 := trig_dbl (6743/8192) (33996829052919/50000000000000) (33996832167121/50000000000000) (73327086350941/100000000000000) (14665417629557/20000000000000) (9246275085227/20000000000000) (5778922986997/12500000000000) (-753724914773/10000000000000) (-471077013003/6250000000000) (49857768392431/50000000000000) (49857774181279/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/8192) = (6743/4096) by norm_num] at h11
  have h12 := trig_dbl (6743/4096) (-753724914773/10000000000000) (-471077013003/6250000000000) (49857768392431/50000000000000) (49857774181279/50000000000000) (28404934679/5000000000000) (11362024943/2000000000000) (-2471595065321/2500000000000) (-988637975057/1000000000000) (-15031618638223/100000000000000) (-15031583109953/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6743/4096) = (6743/2048) by norm_num] at h12
  exact h12
theorem cs_1_9_0 : ((1514951374567/3125000000000) ≤ Real.cos (21375/4096) ∧ Real.cos (21375/4096) ≤ (24239242613839/50000000000000)) ∧ ((-43731690850889/50000000000000) ≤ Real.sin (21375/4096) ∧ Real.sin (21375/4096) ≤ (-4373166332027/5000000000000)) := by
  have h0 := trig_base (21375/33554432) (99999979709979/100000000000000) (49999989854991/50000000000000) (31851229897/50000000000000) (63702459797/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (21375/33554432) (99999979709979/100000000000000) (49999989854991/50000000000000) (31851229897/50000000000000) (63702459797/100000000000000) (49999979709981/50000000000000) (99999959419969/100000000000000) (24999979709981/25000000000000) (49999959419969/50000000000000) (127404893737/100000000000000) (7962805859/6250000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/33554432) = (21375/16777216) by norm_num] at h1
  have h2 := trig_dbl (21375/16777216) (24999979709981/25000000000000) (49999959419969/50000000000000) (127404893737/100000000000000) (7962805859/6250000000000) (99999837679913/100000000000000) (49999918839971/50000000000000) (49999837679913/50000000000000) (24999918839971/25000000000000) (25480958067/10000000000000) (50961916137/20000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/16777216) = (21375/8388608) by norm_num] at h2
  have h3 := trig_dbl (21375/8388608) (49999837679913/50000000000000) (24999918839971/25000000000000) (25480958067/10000000000000) (50961916137/20000000000000) (19999870144141/20000000000000) (49999675360411/50000000000000) (9999870144141/10000000000000) (24999675360411/25000000000000) (509617506911/100000000000000) (254808753471/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/8388608) = (21375/4194304) by norm_num] at h3
  have h4 := trig_dbl (21375/4194304) (9999870144141/10000000000000) (24999675360411/25000000000000) (509617506911/100000000000000) (254808753471/50000000000000) (49998701449841/50000000000000) (99997402900151/100000000000000) (24998701449841/25000000000000) (49997402900151/50000000000000) (509610889229/50000000000000) (1019221778523/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/4194304) = (21375/2097152) by norm_num] at h4
  have h5 := trig_dbl (21375/2097152) (24998701449841/25000000000000) (49997402900151/50000000000000) (509610889229/50000000000000) (1019221778523/100000000000000) (3999584474741/4000000000000) (49994805935201/50000000000000) (1999584474741/2000000000000) (24994805935201/25000000000000) (2038337676067/100000000000000) (2038337676217/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/2097152) = (21375/1048576) by norm_num] at h5
  have h6 := trig_dbl (21375/1048576) (1999584474741/2000000000000) (24994805935201/25000000000000) (2038337676067/100000000000000) (2038337676217/100000000000000) (99958451790631/100000000000000) (49979225899069/50000000000000) (49958451790631/50000000000000) (24979225899069/25000000000000) (4075828371343/100000000000000) (4075828371797/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/1048576) = (21375/524288) by norm_num] at h6
  have h7 := trig_dbl (21375/524288) (49958451790631/50000000000000) (24979225899069/25000000000000) (4075828371343/100000000000000) (4075828371797/100000000000000) (1559904315823/1562500000000) (24958469060669/25000000000000) (778654315823/781250000000) (12458469060669/12500000000000) (1628976601573/20000000000000) (8144883009997/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/524288) = (21375/262144) by norm_num] at h7
  have h8 := trig_dbl (21375/262144) (778654315823/781250000000) (12458469060669/12500000000000) (1628976601573/20000000000000) (8144883009997/100000000000000) (24834152183799/25000000000000) (49668304427407/50000000000000) (12334152183799/12500000000000) (24668304427407/25000000000000) (649425746529/4000000000000) (16235643677251/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/262144) = (21375/131072) by norm_num] at h8
  have h9 := trig_dbl (21375/131072) (12334152183799/12500000000000) (24668304427407/25000000000000) (649425746529/4000000000000) (16235643677251/100000000000000) (12170504807449/12500000000000) (97364038931717/100000000000000) (5920504807449/6250000000000) (47364038931717/50000000000000) (32040463959063/100000000000000) (32040464064427/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/131072) = (21375/65536) by norm_num] at h9
  have h10 := trig_dbl (21375/65536) (5920504807449/6250000000000) (47364038931717/50000000000000) (32040463959063/100000000000000) (32040464064427/100000000000000) (22433521392017/25000000000000) (89734087357009/100000000000000) (9933521392017/12500000000000) (39734087357009/50000000000000) (60702630688809/100000000000000) (7587828936689/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/65536) = (21375/32768) by norm_num] at h10
  have h11 := trig_dbl (21375/32768) (9933521392017/12500000000000) (39734087357009/50000000000000) (60702630688809/100000000000000) (7587828936689/12500000000000) (63151902237221/100000000000000) (63151907923777/100000000000000) (13151902237221/50000000000000) (13151907923777/50000000000000) (48239270439919/50000000000000) (48239273251271/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/32768) = (21375/16384) by norm_num] at h11
  have h12 := trig_dbl (21375/16384) (13151902237221/50000000000000) (13151907923777/50000000000000) (48239270439919/50000000000000) (48239273251271/50000000000000) (864862662287/12500000000000) (6918907281421/100000000000000) (-5385137337713/6250000000000) (-43081092718579/50000000000000) (25377526752827/50000000000000) (50755078408851/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/16384) = (21375/8192) by norm_num] at h12
  have h13 := trig_dbl (21375/8192) (-5385137337713/6250000000000) (-43081092718579/50000000000000) (25377526752827/50000000000000) (50755078408851/100000000000000) (4639951374567/6250000000000) (74239242613839/100000000000000) (1514951374567/3125000000000) (24239242613839/50000000000000) (-43731690850889/50000000000000) (-4373166332027/5000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21375/8192) = (21375/4096) by norm_num] at h13
  exact h13
theorem rcbox_9_0 : CERT4 2 (-71343/250000) (119789/125000) (858302044759/1000000000000) (1/2) (1) (9/2) (5) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (9/2) (5) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (9/2) (5) (6743/2048) (866590787/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (6743/2048) _ _ _ _ (866590787/5000000000) cs_0_9_0.1 cs_0_9_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-71343/250000) (119789/125000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (1078101/250000) (2467123/500000) (-71343/50000) (-402509/500000) (-5733377650751/1000000000000) (-16410549653/500000000000) (-1019329562073/250000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (9/2) (5) (21375/4096) (10990022481/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (21375/4096) _ _ _ _ (10990022481/40000000000) cs_1_9_0.1 cs_1_9_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-71343/250000) (119789/125000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (5842431/4000000) (1944262638889/1000000000000) (-6177901/2000000) (-2605295611111/1000000000000) (30677710973/100000000000) (1562871776903/1000000000000) (623216293051/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (5) (577350271/1000000000) (858302044759/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_10_0 : ((-8788626889961/10000000000000) ≤ Real.cos (14905/4096) ∧ Real.cos (14905/4096) ≤ (-21971563008413/25000000000000)) ∧ ((-47707514818543/100000000000000) ≤ Real.sin (14905/4096) ∧ Real.sin (14905/4096) ≤ (-11926868706497/25000000000000)) := by
  have h0 := trig_base (14905/16777216) (49999980268313/50000000000000) (99999960536633/100000000000000) (88840711347/100000000000000) (17768142271/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14905/16777216) (49999980268313/50000000000000) (99999960536633/100000000000000) (88840711347/100000000000000) (17768142271/20000000000000) (99999921073267/100000000000000) (49999960536641/50000000000000) (49999921073267/50000000000000) (24999960536641/25000000000000) (88840676287/50000000000000) (177681352591/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/16777216) = (14905/8388608) by norm_num] at h1
  have h2 := trig_dbl (14905/8388608) (49999921073267/50000000000000) (24999960536641/25000000000000) (88840676287/50000000000000) (177681352591/100000000000000) (99999684293317/100000000000000) (49999842146689/50000000000000) (49999684293317/50000000000000) (24999842146689/25000000000000) (71072428839/20000000000000) (35536214423/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/8388608) = (14905/4194304) by norm_num] at h2
  have h3 := trig_dbl (14905/4194304) (49999684293317/50000000000000) (24999842146689/25000000000000) (71072428839/20000000000000) (35536214423/10000000000000) (49999368588627/50000000000000) (99998737177499/100000000000000) (24999368588627/25000000000000) (49998737177499/50000000000000) (710719800781/100000000000000) (710719800853/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/4194304) = (14905/2097152) by norm_num] at h3
  have h4 := trig_dbl (14905/2097152) (24999368588627/25000000000000) (49998737177499/50000000000000) (710719800781/100000000000000) (710719800853/100000000000000) (24998737193201/25000000000000) (19998989754757/20000000000000) (12498737193201/12500000000000) (9998989754757/10000000000000) (355350925259/25000000000000) (355350925297/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/2097152) = (14905/1048576) by norm_num] at h4
  have h5 := trig_dbl (14905/1048576) (12498737193201/12500000000000) (9998989754757/10000000000000) (355350925259/25000000000000) (355350925297/25000000000000) (99979796111811/100000000000000) (12497474514467/12500000000000) (49979796111811/50000000000000) (6247474514467/6250000000000) (2274016167/80000000000) (2842520209111/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/1048576) = (14905/524288) by norm_num] at h5
  have h6 := trig_dbl (14905/524288) (49979796111811/50000000000000) (6247474514467/6250000000000) (2274016167/80000000000) (2842520209111/100000000000000) (99919200775127/100000000000000) (49959600395411/50000000000000) (49919200775127/50000000000000) (24959600395411/25000000000000) (5682743219081/100000000000000) (22730972881/400000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/524288) = (14905/262144) by norm_num] at h6
  have h7 := trig_dbl (14905/262144) (49919200775127/50000000000000) (24959600395411/25000000000000) (5682743219081/100000000000000) (22730972881/400000000000) (99677064241097/100000000000000) (99677064303777/100000000000000) (49677064241097/50000000000000) (49677064303777/50000000000000) (11347119988271/100000000000000) (5673559997087/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/262144) = (14905/131072) by norm_num] at h7
  have h8 := trig_dbl (14905/131072) (49677064241097/50000000000000) (49677064303777/50000000000000) (11347119988271/100000000000000) (5673559997087/50000000000000) (98712428464563/100000000000000) (1542381698651/1562500000000) (48712428464563/50000000000000) (761131698651/781250000000) (450953286887/2000000000000) (22547664384531/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/131072) = (14905/65536) by norm_num] at h8
  have h9 := trig_dbl (14905/65536) (48712428464563/50000000000000) (761131698651/781250000000) (450953286887/2000000000000) (22547664384531/100000000000000) (47458013738303/50000000000000) (11864503555919/12500000000000) (22458013738303/25000000000000) (5614503555919/6250000000000) (8786811891337/20000000000000) (10983514939911/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/65536) = (14905/32768) by norm_num] at h9
  have h10 := trig_dbl (14905/32768) (22458013738303/25000000000000) (5614503555919/6250000000000) (8786811891337/20000000000000) (10983514939911/25000000000000) (80697980971169/100000000000000) (40348992229667/50000000000000) (30697980971169/50000000000000) (15348992229667/25000000000000) (19733434217153/25000000000000) (39466869559437/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/32768) = (14905/16384) by norm_num] at h10
  have h11 := trig_dbl (14905/16384) (30697980971169/50000000000000) (15348992229667/25000000000000) (19733434217153/25000000000000) (39466869559437/50000000000000) (150778565713/400000000000) (37694649994621/100000000000000) (-49221434287/200000000000) (-12305350005379/50000000000000) (24231063523759/25000000000000) (96924267871533/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/16384) = (14905/8192) by norm_num] at h11
  have h12 := trig_dbl (14905/8192) (-49221434287/200000000000) (-12305350005379/50000000000000) (24231063523759/25000000000000) (96924267871533/100000000000000) (1211373110039/20000000000000) (3028436991587/50000000000000) (-8788626889961/10000000000000) (-21971563008413/25000000000000) (-47707514818543/100000000000000) (-11926868706497/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14905/8192) = (14905/4096) by norm_num] at h12
  exact h12
theorem cs_1_10_0 : ((1740227545937/2000000000000) ≤ Real.cos (23625/4096) ∧ Real.cos (23625/4096) ≤ (43505702029141/50000000000000)) ∧ ((-49285096202991/100000000000000) ≤ Real.sin (23625/4096) ∧ Real.sin (23625/4096) ≤ (-49285037260467/100000000000000)) := by
  have h0 := trig_base (23625/33554432) (3999999008543/4000000000000) (99999975213579/100000000000000) (35203990411/50000000000000) (35203990413/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (23625/33554432) (3999999008543/4000000000000) (99999975213579/100000000000000) (35203990411/50000000000000) (35203990413/50000000000000) (24999987606789/25000000000000) (19999990085433/20000000000000) (12499987606789/12500000000000) (9999990085433/10000000000000) (7040796337/5000000000000) (140815926749/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/33554432) = (23625/16777216) by norm_num] at h1
  have h2 := trig_dbl (23625/16777216) (12499987606789/12500000000000) (9999990085433/10000000000000) (7040796337/5000000000000) (140815926749/100000000000000) (49999900854361/50000000000000) (99999801708759/100000000000000) (24999900854361/25000000000000) (49999801708759/50000000000000) (140815787127/50000000000000) (281631574273/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/16777216) = (23625/8388608) by norm_num] at h2
  have h3 := trig_dbl (23625/8388608) (24999900854361/25000000000000) (49999801708759/50000000000000) (140815787127/50000000000000) (281631574273/100000000000000) (4999960341823/5000000000000) (99999206836609/100000000000000) (2499960341823/2500000000000) (49999206836609/50000000000000) (35203807169/6250000000000) (70407614343/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/8388608) = (23625/4194304) by norm_num] at h3
  have h4 := trig_dbl (23625/4194304) (2499960341823/2500000000000) (49999206836609/50000000000000) (35203807169/6250000000000) (70407614343/12500000000000) (24999206842751/25000000000000) (99996827371601/100000000000000) (12499206842751/12500000000000) (49996827371601/50000000000000) (1126503959087/100000000000000) (1126503959171/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/4194304) = (23625/2097152) by norm_num] at h4
  have h5 := trig_dbl (23625/2097152) (12499206842751/12500000000000) (49996827371601/50000000000000) (1126503959087/100000000000000) (1126503959171/100000000000000) (49993654943319/50000000000000) (99987309889027/100000000000000) (24993654943319/25000000000000) (49987309889027/50000000000000) (2252864959009/100000000000000) (563216239801/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/2097152) = (23625/1048576) by norm_num] at h5
  have h6 := trig_dbl (23625/1048576) (24993654943319/25000000000000) (49987309889027/50000000000000) (2252864959009/100000000000000) (563216239801/25000000000000) (99949245988111/100000000000000) (19989849199533/20000000000000) (49949245988111/50000000000000) (9989849199533/10000000000000) (4504586353549/100000000000000) (900917270831/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/1048576) = (23625/524288) by norm_num] at h6
  have h7 := trig_dbl (23625/524288) (49949245988111/50000000000000) (9989849199533/10000000000000) (4504586353549/100000000000000) (900917270831/20000000000000) (779664742119/781250000000) (99797087029411/100000000000000) (389039742119/390625000000) (49797087029411/50000000000000) (2250006918481/25000000000000) (9000027676857/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/524288) = (23625/262144) by norm_num] at h7
  have h8 := trig_dbl (23625/262144) (389039742119/390625000000) (49797087029411/50000000000000) (2250006918481/25000000000000) (9000027676857/100000000000000) (99189994912493/100000000000000) (9918999506459/10000000000000) (49189994912493/50000000000000) (4918999506459/5000000000000) (717080257603/4000000000000) (17927006459663/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/262144) = (23625/131072) by norm_num] at h8
  have h9 := trig_dbl (23625/131072) (49189994912493/50000000000000) (4918999506459/5000000000000) (717080257603/4000000000000) (17927006459663/100000000000000) (96786223979643/100000000000000) (756142379517/781250000000) (46786223979643/50000000000000) (365517379517/390625000000) (1763658711167/5000000000000) (8818293592737/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/131072) = (23625/65536) by norm_num] at h9
  have h10 := trig_dbl (23625/65536) (46786223979643/50000000000000) (365517379517/390625000000) (1763658711167/5000000000000) (8818293592737/25000000000000) (21889507542733/25000000000000) (87558032411181/100000000000000) (9389507542733/12500000000000) (37558032411181/50000000000000) (33005972593723/50000000000000) (33005973154087/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/65536) = (23625/32768) by norm_num] at h10
  have h11 := trig_dbl (23625/32768) (9389507542733/12500000000000) (37558032411181/50000000000000) (33005972593723/50000000000000) (33005973154087/50000000000000) (2256969008513/4000000000000) (56424231943973/100000000000000) (256969008513/2000000000000) (6424231943973/50000000000000) (19369364289/19531250000) (49585576379351/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/32768) = (23625/16384) by norm_num] at h11
  have h12 := trig_dbl (23625/16384) (256969008513/2000000000000) (6424231943973/50000000000000) (19369364289/19531250000) (49585576379351/50000000000000) (1650826783403/100000000000000) (1650830242799/100000000000000) (-48349173216597/50000000000000) (-48349169757201/50000000000000) (25483910844781/100000000000000) (6370984874731/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/16384) = (23625/8192) by norm_num] at h12
  have h13 := trig_dbl (23625/8192) (-48349173216597/50000000000000) (-48349169757201/50000000000000) (25483910844781/100000000000000) (6370984874731/25000000000000) (3740227545937/4000000000000) (93505702029141/100000000000000) (1740227545937/2000000000000) (43505702029141/50000000000000) (-49285096202991/100000000000000) (-49285037260467/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23625/8192) = (23625/4096) by norm_num] at h13
  exact h13
theorem rcbox_10_0 : CERT4 2 (-66793/200000) (942479/1000000) (74722908353/50000000000) (1/2) (1) (5) (11/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (5) (11/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (5) (11/2) (14905/4096) (6935739151/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (14905/4096) _ _ _ _ (6935739151/40000000000) cs_0_10_0.1 cs_0_10_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-66793/200000) (942479/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (942479/200000) (5350617/1000000) (-734723/400000) (-2397171/2000000) (-5630219739631/1000000000000) (181993983113/500000000000) (-148951528313/40000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (5) (11/2) (23625/4096) (2198086593/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (23625/4096) _ _ _ _ (2198086593/8000000000) cs_1_10_0.1 cs_1_10_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-66793/200000) (942479/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (198277829861/125000000000) (2100345916667/1000000000000) (-25138911/8000000) (-1314120298611/500000000000) (59022645349/62500000000) (71648975643/125000000000) (101170274977/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (11/2) (577350271/1000000000) (74722908353/50000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_8_0
#print axioms EM.rcbox_9_0
#print axioms EM.rcbox_10_0
