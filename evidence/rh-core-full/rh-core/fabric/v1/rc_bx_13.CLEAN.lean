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
theorem cs_0_14_0 : ((7697891094957/25000000000000) ≤ Real.cos (2573/512) ∧ Real.cos (2573/512) ≤ (240559460713/781250000000)) ∧ ((-47570693376617/50000000000000) ≤ Real.sin (2573/512) ∧ Real.sin (2573/512) ≤ (-95141328506419/100000000000000)) := by
  have h0 := trig_base (2573/4194304) (24999995295973/25000000000000) (19999996236779/20000000000000) (30672548277/50000000000000) (15336274139/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2573/4194304) (24999995295973/25000000000000) (19999996236779/20000000000000) (30672548277/50000000000000) (15336274139/25000000000000) (99999962367787/100000000000000) (49999981183897/50000000000000) (49999962367787/50000000000000) (24999981183897/25000000000000) (61345085011/50000000000000) (122690170027/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/4194304) = (2573/2097152) by norm_num] at h1
  have h2 := trig_dbl (2573/2097152) (49999962367787/50000000000000) (24999981183897/25000000000000) (61345085011/50000000000000) (122690170027/100000000000000) (24999962367801/25000000000000) (99999849471233/100000000000000) (12499962367801/12500000000000) (49999849471233/50000000000000) (245380155359/100000000000000) (24538015537/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/2097152) = (2573/1048576) by norm_num] at h2
  have h3 := trig_dbl (2573/1048576) (12499962367801/12500000000000) (49999849471233/50000000000000) (245380155359/100000000000000) (24538015537/10000000000000) (49999698942861/50000000000000) (99999397885839/100000000000000) (24999698942861/25000000000000) (49999397885839/50000000000000) (245379416623/50000000000000) (49075883327/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/1048576) = (2573/524288) by norm_num] at h3
  have h4 := trig_dbl (2573/524288) (24999698942861/25000000000000) (49999397885839/50000000000000) (245379416623/50000000000000) (49075883327/10000000000000) (99997591557389/100000000000000) (49998795778929/50000000000000) (49997591557389/50000000000000) (24998795778929/25000000000000) (39260233871/4000000000000) (981505846827/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/524288) = (2573/262144) by norm_num] at h4
  have h5 := trig_dbl (2573/262144) (49997591557389/50000000000000) (24998795778929/25000000000000) (39260233871/4000000000000) (981505846827/100000000000000) (99990366461579/100000000000000) (3124698951983/3125000000000) (49990366461579/50000000000000) (1562198951983/1562500000000) (1962917137529/100000000000000) (1962917137653/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/262144) = (2573/131072) by norm_num] at h5
  have h6 := trig_dbl (2573/131072) (49990366461579/50000000000000) (1562198951983/1562500000000) (1962917137529/100000000000000) (1962917137653/100000000000000) (49980734779259/50000000000000) (49980734783013/50000000000000) (24980734779259/25000000000000) (24980734783013/25000000000000) (3925077881551/100000000000000) (3925077881947/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/131072) = (2573/65536) by norm_num] at h6
  have h7 := trig_dbl (2573/65536) (24980734779259/25000000000000) (24980734783013/25000000000000) (3925077881551/100000000000000) (3925077881947/100000000000000) (24961484404467/25000000000000) (49922968823939/50000000000000) (12461484404467/12500000000000) (24922968823939/25000000000000) (1961026590939/25000000000000) (245128323929/3125000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/65536) = (2573/32768) by norm_num] at h7
  have h8 := trig_dbl (2573/32768) (12461484404467/12500000000000) (24922968823939/25000000000000) (1961026590939/25000000000000) (245128323929/3125000000000) (3975387995207/4000000000000) (49692349999923/50000000000000) (1975387995207/2000000000000) (24692349999923/25000000000000) (3909968364757/25000000000000) (15639873472377/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/32768) = (2573/16384) by norm_num] at h8
  have h9 := trig_dbl (2573/16384) (1975387995207/2000000000000) (24692349999923/25000000000000) (3909968364757/25000000000000) (15639873472377/100000000000000) (48776971645099/50000000000000) (6097121485187/6250000000000) (23776971645099/25000000000000) (2972121485187/3125000000000) (386185228469/1250000000000) (7723704594689/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/16384) = (2573/8192) by norm_num] at h9
  have h10 := trig_dbl (2573/8192) (23776971645099/25000000000000) (2972121485187/3125000000000) (386185228469/1250000000000) (7723704594689/25000000000000) (45227550448947/50000000000000) (90455102696553/100000000000000) (20227550448947/25000000000000) (40455102696553/50000000000000) (29383408726603/50000000000000) (58766818230049/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/8192) = (2573/4096) by norm_num] at h10
  have h11 := trig_dbl (2573/4096) (20227550448947/25000000000000) (40455102696553/50000000000000) (29383408726603/50000000000000) (58766818230049/100000000000000) (65464607546351/100000000000000) (32732306683773/50000000000000) (15464607546351/50000000000000) (7732306683773/25000000000000) (47548350590351/50000000000000) (23774176666463/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/4096) = (2573/2048) by norm_num] at h11
  have h12 := trig_dbl (2573/2048) (15464607546351/50000000000000) (7732306683773/25000000000000) (47548350590351/50000000000000) (23774176666463/25000000000000) (4783081731253/50000000000000) (2391542666077/25000000000000) (-20216918268747/25000000000000) (-10108457333923/12500000000000) (29412663254243/50000000000000) (29412676022287/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/2048) = (2573/1024) by norm_num] at h12
  have h13 := trig_dbl (2573/1024) (-20216918268747/25000000000000) (-10108457333923/12500000000000) (29412663254243/50000000000000) (29412676022287/50000000000000) (32697891094957/50000000000000) (1021809460713/1562500000000) (7697891094957/25000000000000) (240559460713/781250000000) (-47570693376617/50000000000000) (-95141328506419/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2573/1024) = (2573/512) by norm_num] at h13
  exact h13
theorem cs_1_14_0 : ((-2765898874459/25000000000000) ≤ Real.cos (2039/256) ∧ Real.cos (2039/256) ≤ (-2765874466371/25000000000000)) ∧ ((49693017696047/50000000000000) ≤ Real.sin (2039/256) ∧ Real.sin (2039/256) ≤ (99386167721069/100000000000000)) := by
  have h0 := trig_base (2039/2097152) (99999952734453/100000000000000) (390624815369/390625000000) (48613540617/50000000000000) (24306770311/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2039/2097152) (99999952734453/100000000000000) (390624815369/390625000000) (48613540617/50000000000000) (24306770311/25000000000000) (195312315369/195312500000) (99999905468951/100000000000000) (97656065369/97656250000) (49999905468951/50000000000000) (97227035279/50000000000000) (194454070579/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/2097152) = (2039/1048576) by norm_num] at h1
  have h2 := trig_dbl (2039/1048576) (97656065369/97656250000) (49999905468951/50000000000000) (97227035279/50000000000000) (194454070579/100000000000000) (99999621876069/100000000000000) (49999810938081/50000000000000) (49999621876069/50000000000000) (24999810938081/25000000000000) (388907405837/100000000000000) (388907405881/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/1048576) = (2039/524288) by norm_num] at h2
  have h3 := trig_dbl (2039/524288) (49999621876069/50000000000000) (24999810938081/25000000000000) (388907405837/100000000000000) (388907405881/100000000000000) (19999697501999/20000000000000) (3124952734699/3125000000000) (9999697501999/10000000000000) (1562452734699/1562500000000) (388904464733/50000000000000) (194452232389/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/524288) = (2039/262144) by norm_num] at h3
  have h4 := trig_dbl (2039/262144) (9999697501999/10000000000000) (1562452734699/1562500000000) (388904464733/50000000000000) (194452232389/25000000000000) (19998790026297/20000000000000) (99993950132977/100000000000000) (9998790026297/10000000000000) (49993950132977/50000000000000) (777785400901/50000000000000) (311114160399/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/262144) = (2039/131072) by norm_num] at h4
  have h5 := trig_dbl (2039/131072) (9998790026297/10000000000000) (49993950132977/50000000000000) (777785400901/50000000000000) (311114160399/20000000000000) (12496975248747/12500000000000) (12496975249493/12500000000000) (6246975248747/6250000000000) (6246975249493/6250000000000) (3110765163651/100000000000000) (3110765164131/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/131072) = (2039/65536) by norm_num] at h5
  have h6 := trig_dbl (2039/65536) (6246975248747/6250000000000) (6246975249493/6250000000000) (3110765163651/100000000000000) (3110765164131/100000000000000) (99903231381651/100000000000000) (99903231405513/100000000000000) (49903231381651/50000000000000) (49903231405513/50000000000000) (6218519354237/100000000000000) (310925967797/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/65536) = (2039/32768) by norm_num] at h6
  have h7 := trig_dbl (2039/32768) (49903231381651/50000000000000) (49903231405513/50000000000000) (6218519354237/100000000000000) (310925967797/5000000000000) (99613300093223/100000000000000) (12451662523561/12500000000000) (49613300093223/50000000000000) (6201662523561/6250000000000) (1241296840743/10000000000000) (6206484208383/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/32768) = (2039/16384) by norm_num] at h7
  have h8 := trig_dbl (2039/16384) (49613300093223/50000000000000) (6201662523561/6250000000000) (1241296840743/10000000000000) (6206484208383/50000000000000) (12307397730701/12500000000000) (98459182223721/100000000000000) (6057397730701/6250000000000) (48459182223721/50000000000000) (1231696653291/5000000000000) (492678662633/2000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/16384) = (2039/8192) by norm_num] at h8
  have h9 := trig_dbl (2039/8192) (6057397730701/6250000000000) (48459182223721/50000000000000) (1231696653291/5000000000000) (492678662633/2000000000000) (23482923051457/25000000000000) (11741461708959/12500000000000) (10982923051457/12500000000000) (5491461708959/6250000000000) (11937402420091/25000000000000) (746087659071/1562500000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/8192) = (2039/4096) by norm_num] at h9
  have h10 := trig_dbl (2039/4096) (10982923051457/12500000000000) (5491461708959/6250000000000) (11937402420091/25000000000000) (746087659071/1562500000000) (4824983950169/6250000000000) (38599874177233/50000000000000) (1699983950169/3125000000000) (13599874177233/25000000000000) (83908846217047/100000000000000) (83908849895737/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/4096) = (2039/2048) by norm_num] at h10
  have h11 := trig_dbl (2039/2048) (1699983950169/3125000000000) (13599874177233/25000000000000) (83908846217047/100000000000000) (83908849895737/100000000000000) (29593041211721/100000000000000) (7398263105463/25000000000000) (-20406958788279/50000000000000) (-5101736894537/12500000000000) (45645981390777/50000000000000) (91291984075069/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/2048) = (2039/1024) by norm_num] at h11
  have h12 := trig_dbl (2039/1024) (-20406958788279/50000000000000) (-5101736894537/12500000000000) (45645981390777/50000000000000) (91291984075069/100000000000000) (16657740378291/100000000000000) (16657758679461/100000000000000) (-33342259621709/50000000000000) (-33342241320539/50000000000000) (-74519670268807/100000000000000) (-9314951493947/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/1024) = (2039/512) by norm_num] at h12
  have h13 := trig_dbl (2039/512) (-33342259621709/50000000000000) (-33342241320539/50000000000000) (-74519670268807/100000000000000) (-9314951493947/12500000000000) (22234101125541/50000000000000) (22234125533629/50000000000000) (-2765898874459/25000000000000) (-2765874466371/25000000000000) (49693017696047/50000000000000) (99386167721069/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2039/512) = (2039/256) by norm_num] at h13
  exact h13
theorem rcbox_14_0 : CERT4 2 (-174273/500000) (187437/200000) (2449588068099/500000000000) (1/2) (1) (7) (15/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (7) (15/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (7) (15/2) (2573/512) (1733603629/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2573/512) _ _ _ _ (1733603629/10000000000) cs_0_14_0.1 cs_0_14_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-174273/500000) (187437/200000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (1312059/200000) (14406321/2000000) (-522819/200000) (-3942459/2000000) (1765444673/2000000000) (1533720872731/1000000000000) (1208221602199/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (7) (15/2) (2039/256) (109899367/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (2039/256) _ _ _ _ (109899367/400000000) cs_1_14_0.1 cs_1_14_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-174273/500000) (187437/200000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (2708919333333/1000000000000) (1649106354167/500000000000) (-1457801666667/500000000000) (-2326309958333/1000000000000) (-635539817451/500000000000) (-92469095521/25000000000) (-2869340466001/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (15/2) (577350271/1000000000) (2449588068099/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_15_0 : ((15316802068493/25000000000000) ≤ Real.cos (22003/4096) ∧ Real.cos (22003/4096) ≤ (15316811119227/25000000000000)) ∧ ((-15806746361049/20000000000000) ≤ Real.sin (22003/4096) ∧ Real.sin (22003/4096) ≤ (-19758419813551/25000000000000)) := by
  have h0 := trig_base (22003/33554432) (49999989250109/50000000000000) (99999978500221/100000000000000) (65574045249/100000000000000) (16393511313/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (22003/33554432) (49999989250109/50000000000000) (99999978500221/100000000000000) (65574045249/100000000000000) (16393511313/25000000000000) (2499998925011/2500000000000) (99999957000447/100000000000000) (1249998925011/1250000000000) (49999957000447/50000000000000) (131148062301/100000000000000) (32787015577/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/33554432) = (22003/16777216) by norm_num] at h1
  have h2 := trig_dbl (22003/16777216) (1249998925011/1250000000000) (49999957000447/50000000000000) (131148062301/100000000000000) (32787015577/25000000000000) (99999828001833/100000000000000) (49999914000931/50000000000000) (49999828001833/50000000000000) (24999914000931/25000000000000) (262295899029/100000000000000) (65573974761/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/16777216) = (22003/8388608) by norm_num] at h2
  have h3 := trig_dbl (22003/8388608) (49999828001833/50000000000000) (24999914000931/25000000000000) (262295899029/100000000000000) (65573974761/25000000000000) (19999862401703/20000000000000) (12499914001079/12500000000000) (9999862401703/10000000000000) (6249914001079/6250000000000) (524589993481/100000000000000) (65573749189/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/8388608) = (22003/4194304) by norm_num] at h3
  have h4 := trig_dbl (22003/4194304) (9999862401703/10000000000000) (6249914001079/6250000000000) (524589993481/100000000000000) (65573749189/12500000000000) (99997248052993/100000000000000) (49998624026731/50000000000000) (49997248052993/50000000000000) (24998624026731/25000000000000) (131145693803/12500000000000) (1049165550489/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/4194304) = (22003/2097152) by norm_num] at h4
  have h5 := trig_dbl (22003/2097152) (49997248052993/50000000000000) (24998624026731/25000000000000) (131145693803/12500000000000) (1049165550489/100000000000000) (999889925149/1000000000000) (99988992516777/100000000000000) (499889925149/500000000000) (49988992516777/50000000000000) (131138475683/6250000000000) (1049107805539/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/2097152) = (22003/1048576) by norm_num] at h5
  have h6 := trig_dbl (22003/1048576) (499889925149/500000000000) (49988992516777/50000000000000) (131138475683/6250000000000) (1049107805539/50000000000000) (99955974906189/100000000000000) (3123624216053/3125000000000) (49955974906189/50000000000000) (1561124216053/1562500000000) (4195507378773/100000000000000) (4195507379231/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/1048576) = (22003/524288) by norm_num] at h6
  have h7 := trig_dbl (22003/524288) (49955974906189/50000000000000) (1561124216053/1562500000000) (4195507378773/100000000000000) (4195507379231/100000000000000) (99823977153111/100000000000000) (99823977183113/100000000000000) (49823977153111/50000000000000) (49823977183113/50000000000000) (2095906613327/25000000000000) (2095906613871/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/524288) = (22003/262144) by norm_num] at h7
  have h8 := trig_dbl (22003/262144) (49823977153111/50000000000000) (49823977183113/50000000000000) (2095906613327/25000000000000) (2095906613871/25000000000000) (99297147974149/100000000000000) (19859429618747/20000000000000) (49297147974149/50000000000000) (9859429618747/10000000000000) (16708224514793/100000000000000) (2088528066149/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/262144) = (22003/131072) by norm_num] at h8
  have h9 := trig_dbl (22003/131072) (49297147974149/50000000000000) (9859429618747/10000000000000) (16708224514793/100000000000000) (2088528066149/12500000000000) (19441670387081/20000000000000) (48604176203513/50000000000000) (9441670387081/10000000000000) (23604176203513/25000000000000) (16473356325821/50000000000000) (32946712759959/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/131072) = (22003/65536) by norm_num] at h9
  have h10 := trig_dbl (22003/65536) (9441670387081/10000000000000) (23604176203513/25000000000000) (16473356325821/50000000000000) (32946712759959/100000000000000) (44572569849141/50000000000000) (89145141479439/100000000000000) (19572569849141/25000000000000) (39145141479439/50000000000000) (12442880047787/20000000000000) (62214401065009/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/65536) = (22003/32768) by norm_num] at h10
  have h11 := trig_dbl (22003/32768) (19572569849141/25000000000000) (39145141479439/50000000000000) (12442880047787/20000000000000) (62214401065009/100000000000000) (766170980999/1250000000000) (15323421014453/25000000000000) (141170980999/625000000000) (2823421014453/12500000000000) (97415655543917/100000000000000) (48707830634967/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/32768) = (22003/16384) by norm_num] at h11
  have h12 := trig_dbl (22003/16384) (141170980999/625000000000) (2823421014453/12500000000000) (97415655543917/100000000000000) (48707830634967/50000000000000) (637735868039/12500000000000) (1275472995977/25000000000000) (-5612264131961/6250000000000) (-11224527004023/12500000000000) (8801448740989/20000000000000) (44007268026619/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/16384) = (22003/8192) by norm_num] at h12
  have h13 := trig_dbl (22003/8192) (-5612264131961/6250000000000) (-11224527004023/12500000000000) (8801448740989/20000000000000) (44007268026619/100000000000000) (40316802068493/50000000000000) (40316811119227/50000000000000) (15316802068493/25000000000000) (15316811119227/25000000000000) (-15806746361049/20000000000000) (-19758419813551/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(22003/8192) = (22003/4096) by norm_num] at h13
  exact h13
theorem cs_1_15_0 : ((-6132584027217/10000000000000) ≤ Real.cos (17437/2048) ∧ Real.cos (17437/2048) ≤ (-3066288695559/5000000000000)) ∧ ((78988202481177/100000000000000) ≤ Real.sin (17437/2048) ∧ Real.sin (17437/2048) ≤ (7898831499041/10000000000000)) := by
  have h0 := trig_base (17437/33554432) (12499998312189/12500000000000) (49999993248757/50000000000000) (6495788401/12500000000000) (51966307209/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (17437/33554432) (12499998312189/12500000000000) (49999993248757/50000000000000) (6495788401/12500000000000) (51966307209/100000000000000) (3999998919801/4000000000000) (9999997299503/10000000000000) (1999998919801/2000000000000) (4999997299503/5000000000000) (51966300191/50000000000000) (20786520077/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/33554432) = (17437/16777216) by norm_num] at h1
  have h2 := trig_dbl (17437/16777216) (1999998919801/2000000000000) (4999997299503/5000000000000) (51966300191/50000000000000) (20786520077/20000000000000) (99999891980129/100000000000000) (1999997839603/2000000000000) (49999891980129/50000000000000) (999997839603/1000000000000) (12991568031/6250000000000) (207865088503/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/16777216) = (17437/8388608) by norm_num] at h2
  have h3 := trig_dbl (17437/8388608) (49999891980129/50000000000000) (999997839603/1000000000000) (12991568031/6250000000000) (207865088503/100000000000000) (49999783960491/50000000000000) (99999567921067/100000000000000) (24999783960491/25000000000000) (49999567921067/50000000000000) (415729278849/100000000000000) (25983079929/6250000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/8388608) = (17437/4194304) by norm_num] at h3
  have h4 := trig_dbl (17437/4194304) (24999783960491/25000000000000) (49999567921067/50000000000000) (415729278849/100000000000000) (25983079929/6250000000000) (19999654338279/20000000000000) (12499783961467/12500000000000) (9999654338279/10000000000000) (6249783961467/6250000000000) (415725686291/50000000000000) (415725686307/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/4194304) = (17437/2097152) by norm_num] at h4
  have h5 := trig_dbl (17437/2097152) (9999654338279/10000000000000) (6249783961467/6250000000000) (415725686291/50000000000000) (415725686307/50000000000000) (49996543442531/50000000000000) (49996543443213/50000000000000) (24996543442531/25000000000000) (24996543443213/25000000000000) (1662845264981/100000000000000) (1662845265057/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/2097152) = (17437/1048576) by norm_num] at h5
  have h6 := trig_dbl (17437/1048576) (24996543442531/25000000000000) (24996543443213/25000000000000) (1662845264981/100000000000000) (1662845265057/100000000000000) (49986174725947/50000000000000) (1999446989147/2000000000000) (24986174725947/25000000000000) (999446989147/1000000000000) (415653839043/12500000000000) (831307678147/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/1048576) = (17437/524288) by norm_num] at h6
  have h7 := trig_dbl (17437/524288) (24986174725947/25000000000000) (999446989147/1000000000000) (415653839043/12500000000000) (831307678147/25000000000000) (12486178548711/12500000000000) (99889428411501/100000000000000) (6236178548711/6250000000000) (49889428411501/50000000000000) (830847955827/12500000000000) (6646783647831/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/524288) = (17437/262144) by norm_num] at h7
  have h8 := trig_dbl (17437/262144) (6236178548711/6250000000000) (49889428411501/50000000000000) (830847955827/12500000000000) (6646783647831/100000000000000) (12444775325249/12500000000000) (24889550672263/25000000000000) (6194775325249/6250000000000) (12389550672263/12500000000000) (13264169470383/100000000000000) (13264169478609/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/262144) = (17437/131072) by norm_num] at h8
  have h9 := trig_dbl (17437/131072) (6194775325249/6250000000000) (12389550672263/12500000000000) (13264169470383/100000000000000) (13264169478609/100000000000000) (98240617805603/100000000000000) (98240618150767/100000000000000) (48240617805603/50000000000000) (48240618150767/50000000000000) (5258787183683/20000000000000) (13146967990457/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/131072) = (17437/65536) by norm_num] at h9
  have h10 := trig_dbl (17437/65536) (48240617805603/50000000000000) (48240618150767/50000000000000) (5258787183683/20000000000000) (13146967990457/50000000000000) (1861725765013/2000000000000) (3723451583309/4000000000000) (861725765013/1000000000000) (1723451583309/2000000000000) (5073742852981/10000000000000) (158554465667/312500000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/65536) = (17437/32768) by norm_num] at h10
  have h11 := trig_dbl (17437/32768) (861725765013/1000000000000) (1723451583309/2000000000000) (5073742852981/10000000000000) (158554465667/312500000000) (18564282352181/25000000000000) (37128567000129/50000000000000) (6064282352181/12500000000000) (12128567000129/25000000000000) (17488699765857/20000000000000) (43721751183121/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/32768) = (17437/16384) by norm_num] at h11
  have h12 := trig_dbl (17437/16384) (6064282352181/12500000000000) (12128567000129/25000000000000) (17488699765857/20000000000000) (43721751183121/50000000000000) (23536333086063/100000000000000) (23536341996259/100000000000000) (-26463666913937/50000000000000) (-26463658003741/50000000000000) (42422565341071/50000000000000) (84845150173993/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/16384) = (17437/8192) by norm_num] at h12
  have h13 := trig_dbl (17437/8192) (-26463666913937/50000000000000) (-26463658003741/50000000000000) (42422565341071/50000000000000) (84845150173993/100000000000000) (14006503898779/50000000000000) (28013026661273/100000000000000) (-10993496101221/25000000000000) (-21986973338727/50000000000000) (-89812551738701/100000000000000) (-22453125216549/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/8192) = (17437/4096) by norm_num] at h13
  have h14 := trig_dbl (17437/4096) (-10993496101221/25000000000000) (-21986973338727/50000000000000) (-89812551738701/100000000000000) (-22453125216549/25000000000000) (3867415972783/20000000000000) (1933711304441/10000000000000) (-6132584027217/10000000000000) (-3066288695559/5000000000000) (78988202481177/100000000000000) (7898831499041/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(17437/4096) = (17437/2048) by norm_num] at h14
  exact h14
theorem rcbox_15_0 : CERT4 2 (-155081/500000) (475289/500000) (5717324796797/1000000000000) (1/2) (1) (15/2) (8) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (15/2) (8) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (15/2) (8) (22003/4096) (6934050981/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (22003/4096) _ _ _ _ (6934050981/40000000000) cs_0_15_0.1 cs_0_15_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-155081/500000) (475289/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (1425867/200000) (1551941/200000) (-155081/62500) (-925463/500000) (3132065214233/1000000000000) (1141994536921/1000000000000) (1068514935651/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (15/2) (8) (17437/2048) (1098952623/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (17437/2048) _ _ _ _ (1098952623/4000000000) cs_1_15_0.1 cs_1_15_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-155081/500000) (475289/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (24950477/8000000) (742831813889/200000000000) (-2676028763889/1000000000000) (-520169829861/250000000000) (-824540117821/250000000000) (-142447861829/50000000000) (-709808014901/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (8) (577350271/1000000000) (5717324796797/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_16_0 : ((10559501466919/12500000000000) ≤ Real.cos (23423/4096) ∧ Real.cos (23423/4096) ≤ (8447604104643/10000000000000)) ∧ ((-53514521622519/100000000000000) ≤ Real.sin (23423/4096) ∧ Real.sin (23423/4096) ≤ (-53514461721559/100000000000000)) := by
  have h0 := trig_base (23423/33554432) (12499996954453/12500000000000) (24999993908907/25000000000000) (34902987029/50000000000000) (69805974061/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (23423/33554432) (12499996954453/12500000000000) (24999993908907/25000000000000) (34902987029/50000000000000) (69805974061/100000000000000) (99999951271253/100000000000000) (49999975635631/50000000000000) (49999951271253/50000000000000) (24999975635631/25000000000000) (1396119141/1000000000000) (139611914107/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/33554432) = (23423/16777216) by norm_num] at h1
  have h2 := trig_dbl (23423/16777216) (49999951271253/50000000000000) (24999975635631/25000000000000) (1396119141/1000000000000) (139611914107/100000000000000) (49999902542553/50000000000000) (99999805085143/100000000000000) (24999902542553/25000000000000) (49999805085143/50000000000000) (11168942243/4000000000000) (27922355609/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/16777216) = (23423/8388608) by norm_num] at h2
  have h3 := trig_dbl (23423/8388608) (24999902542553/25000000000000) (49999805085143/50000000000000) (11168942243/4000000000000) (27922355609/10000000000000) (99999220341943/100000000000000) (24999805085523/25000000000000) (49999220341943/50000000000000) (12499805085523/12500000000000) (139611233789/25000000000000) (139611233797/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/8388608) = (23423/4194304) by norm_num] at h3
  have h4 := trig_dbl (23423/4194304) (49999220341943/50000000000000) (12499805085523/12500000000000) (139611233789/25000000000000) (139611233797/25000000000000) (49998440696043/50000000000000) (99996881392683/100000000000000) (24998440696043/25000000000000) (49996881392683/50000000000000) (279218113617/25000000000000) (139609056817/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/4194304) = (23423/2097152) by norm_num] at h4
  have h5 := trig_dbl (23423/2097152) (24998440696043/25000000000000) (49996881392683/50000000000000) (279218113617/25000000000000) (139609056817/12500000000000) (24996881489343/25000000000000) (99987525959761/100000000000000) (12496881489343/12500000000000) (49987525959761/50000000000000) (558401396361/25000000000000) (279200698201/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/2097152) = (23423/1048576) by norm_num] at h5
  have h6 := trig_dbl (23423/1048576) (12496881489343/12500000000000) (49987525959761/50000000000000) (558401396361/25000000000000) (279200698201/12500000000000) (99950110053557/100000000000000) (12493763757889/12500000000000) (49950110053557/50000000000000) (6243763757889/6250000000000) (1116524171809/25000000000000) (2233048343889/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/1048576) = (23423/524288) by norm_num] at h6
  have h7 := trig_dbl (23423/524288) (49950110053557/50000000000000) (6243763757889/6250000000000) (1116524171809/25000000000000) (2233048343889/50000000000000) (49900269887249/50000000000000) (99800539812681/100000000000000) (24900269887249/25000000000000) (49800539812681/50000000000000) (892328084149/10000000000000) (8923280844281/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/524288) = (23423/262144) by norm_num] at h7
  have h8 := trig_dbl (23423/262144) (24900269887249/25000000000000) (49800539812681/50000000000000) (892328084149/10000000000000) (8923280844281/100000000000000) (49601875236627/50000000000000) (49601875312689/50000000000000) (24601875236627/25000000000000) (24601875312689/25000000000000) (142202944789/800000000000) (8887684058907/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/262144) = (23423/131072) by norm_num] at h8
  have h9 := trig_dbl (23423/131072) (24601875236627/25000000000000) (24601875312689/25000000000000) (142202944789/800000000000) (8887684058907/50000000000000) (96840362425369/100000000000000) (6052522689011/6250000000000) (46840362425369/50000000000000) (2927522689011/3125000000000) (34984591059799/100000000000000) (34984591205729/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/131072) = (23423/65536) by norm_num] at h9
  have h10 := trig_dbl (23423/65536) (46840362425369/50000000000000) (2927522689011/3125000000000) (34984591059799/100000000000000) (34984591205729/100000000000000) (21940195521399/25000000000000) (10970098041183/12500000000000) (9440195521399/12500000000000) (4720098041183/6250000000000) (16386909245443/25000000000000) (1310952761863/2000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/65536) = (23423/32768) by norm_num] at h10
  have h11 := trig_dbl (23423/32768) (9440195521399/12500000000000) (4720098041183/6250000000000) (16386909245443/25000000000000) (1310952761863/2000000000000) (28517533274317/50000000000000) (14258768331763/25000000000000) (3517533274317/25000000000000) (1758768331763/12500000000000) (99005201451777/100000000000000) (6187825563353/6250000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/32768) = (23423/16384) by norm_num] at h11
  have h12 := trig_dbl (23423/16384) (3517533274317/25000000000000) (1758768331763/12500000000000) (99005201451777/100000000000000) (6187825563353/6250000000000) (494921613437/25000000000000) (49492256717/2500000000000) (-12005078386563/12500000000000) (-1200507743283/1250000000000) (13930163617483/50000000000000) (5572071241369/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/16384) = (23423/8192) by norm_num] at h12
  have h13 := trig_dbl (23423/8192) (-12005078386563/12500000000000) (-1200507743283/1250000000000) (13930163617483/50000000000000) (5572071241369/20000000000000) (23059501466919/25000000000000) (18447604104643/20000000000000) (10559501466919/12500000000000) (8447604104643/10000000000000) (-53514521622519/100000000000000) (-53514461721559/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(23423/8192) = (23423/4096) by norm_num] at h13
  exact h13
theorem cs_1_16_0 : ((-9354377553841/10000000000000) ≤ Real.cos (9281/1024) ∧ Real.cos (9281/1024) ≤ (-23385936904889/25000000000000)) ∧ ((35349134800493/100000000000000) ≤ Real.sin (9281/1024) ∧ Real.sin (9281/1024) ≤ (35349228503823/100000000000000)) := by
  have h0 := trig_base (9281/16777216) (99999984699001/100000000000000) (99999984699003/100000000000000) (27659533997/50000000000000) (13829766999/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (9281/16777216) (99999984699001/100000000000000) (99999984699003/100000000000000) (27659533997/50000000000000) (13829766999/25000000000000) (24999992349501/25000000000000) (99999969398009/100000000000000) (12499992349501/12500000000000) (49999969398009/50000000000000) (110638119059/100000000000000) (13829764883/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/16777216) = (9281/8388608) by norm_num] at h1
  have h2 := trig_dbl (9281/8388608) (12499992349501/12500000000000) (49999969398009/50000000000000) (110638119059/100000000000000) (13829764883/12500000000000) (99999877592053/100000000000000) (49999938796037/50000000000000) (49999877592053/50000000000000) (24999938796037/25000000000000) (6914878209/3125000000000) (221276102699/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/8388608) = (9281/4194304) by norm_num] at h2
  have h3 := trig_dbl (9281/4194304) (49999877592053/50000000000000) (24999938796037/25000000000000) (6914878209/3125000000000) (221276102699/100000000000000) (99999510368811/100000000000000) (781246174757/781250000000) (49999510368811/50000000000000) (390621174757/390625000000) (442551121937/100000000000000) (442551121961/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/4194304) = (9281/2097152) by norm_num] at h3
  have h4 := trig_dbl (9281/2097152) (49999510368811/50000000000000) (390621174757/390625000000) (442551121937/100000000000000) (442551121961/100000000000000) (99998041484833/100000000000000) (49999020742587/50000000000000) (49998041484833/50000000000000) (24999020742587/25000000000000) (2212733941/250000000000) (885093576451/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/2097152) = (9281/1048576) by norm_num] at h4
  have h5 := trig_dbl (9281/1048576) (49998041484833/50000000000000) (24999020742587/25000000000000) (2212733941/250000000000) (885093576451/100000000000000) (99992166092763/100000000000000) (6249510380883/6250000000000) (49992166092763/50000000000000) (3124510380883/3125000000000) (110632363377/6250000000000) (1770117814147/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/1048576) = (9281/524288) by norm_num] at h5
  have h6 := trig_dbl (9281/524288) (49992166092763/50000000000000) (3124510380883/3125000000000) (110632363377/6250000000000) (1770117814147/100000000000000) (781005209577/781250000000) (24992166707829/25000000000000) (390380209577/390625000000) (12492166707829/12500000000000) (3539680950513/100000000000000) (3539680950841/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/524288) = (9281/262144) by norm_num] at h6
  have h7 := trig_dbl (9281/262144) (390380209577/390625000000) (12492166707829/12500000000000) (3539680950513/100000000000000) (3539680950841/100000000000000) (12484338321767/12500000000000) (99874706595963/100000000000000) (6234338321767/6250000000000) (49874706595963/50000000000000) (88436569043/1250000000000) (707492552487/10000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/262144) = (9281/131072) by norm_num] at h7
  have h8 := trig_dbl (9281/131072) (6234338321767/6250000000000) (49874706595963/50000000000000) (88436569043/1250000000000) (707492552487/10000000000000) (49749727117123/50000000000000) (12437431790167/12500000000000) (24749727117123/25000000000000) (6187431790167/6250000000000) (14114393380617/100000000000000) (882149586853/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/131072) = (9281/65536) by norm_num] at h8
  have h9 := trig_dbl (9281/65536) (24749727117123/25000000000000) (6187431790167/6250000000000) (14114393380617/100000000000000) (882149586853/6250000000000) (12250979847441/12500000000000) (49003919562201/50000000000000) (6000979847441/6250000000000) (24003919562201/25000000000000) (27946190767519/100000000000000) (2794619083457/10000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/65536) = (9281/32768) by norm_num] at h9
  have h10 := trig_dbl (9281/32768) (6000979847441/6250000000000) (24003919562201/25000000000000) (27946190767519/100000000000000) (2794619083457/10000000000000) (46095051685623/50000000000000) (92190104695779/100000000000000) (21095051685623/25000000000000) (42190104695779/50000000000000) (53665448834759/100000000000000) (10733089869807/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/32768) = (9281/16384) by norm_num] at h10
  have h11 := trig_dbl (9281/16384) (21095051685623/25000000000000) (42190104695779/50000000000000) (53665448834759/100000000000000) (10733089869807/20000000000000) (4450012056191/6250000000000) (2225006167801/3125000000000) (1325012056191/3125000000000) (662506167801/1562500000000) (90566033352111/100000000000000) (90566037063273/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/16384) = (9281/8192) by norm_num] at h11
  have h12 := trig_dbl (9281/8192) (1325012056191/3125000000000) (662506167801/1562500000000) (90566033352111/100000000000000) (90566037063273/100000000000000) (17977927158287/100000000000000) (3595586948091/20000000000000) (-32022072841713/50000000000000) (-6404413051909/10000000000000) (76800695086683/100000000000000) (4800044651817/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/8192) = (9281/4096) by norm_num] at h12
  have h13 := trig_dbl (9281/4096) (-32022072841713/50000000000000) (-6404413051909/10000000000000) (76800695086683/100000000000000) (4800044651817/6250000000000) (20508253269731/50000000000000) (41016525963199/100000000000000) (-4491746730269/25000000000000) (-8983474036801/50000000000000) (-49186361434867/50000000000000) (-98372674801767/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/4096) = (9281/2048) by norm_num] at h13
  have h14 := trig_dbl (9281/2048) (-4491746730269/25000000000000) (-8983474036801/50000000000000) (-49186361434867/50000000000000) (-98372674801767/100000000000000) (645622446159/20000000000000) (1614063095111/50000000000000) (-9354377553841/10000000000000) (-23385936904889/25000000000000) (35349134800493/100000000000000) (35349228503823/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(9281/2048) = (9281/1024) by norm_num] at h14
  exact h14
theorem rcbox_16_0 : CERT4 2 (-127347/500000) (483459/500000) (6870597923527/1000000000000) (1/2) (1) (8) (17/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (8) (17/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (8) (17/2) (23423/4096) (6933136679/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (23423/4096) _ _ _ _ (6933136679/40000000000) cs_0_16_0.1 cs_0_16_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-127347/500000) (483459/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (483459/62500) (166923/20000) (-2164899/1000000) (-1554093/1000000) (1298438793733/250000000000) (7028700301/12500000000) (2878025593749/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (8) (17/2) (9281/1024) (137363947/500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (9281/1024) _ _ _ _ (137363947/500000000) cs_1_16_0.1 cs_1_16_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-127347/500000) (483459/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (3556379333333/1000000000000) (8300437/2000000) (-9297497/4000000) (-1730535083333/1000000000000) (-5022451866139/1000000000000) (-1460218807487/1000000000000) (-1871385835111/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (17/2) (577350271/1000000000) (6870597923527/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_14_0
#print axioms EM.rcbox_15_0
#print axioms EM.rcbox_16_0
