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
theorem cs_0_17_0 : ((24406978905337/25000000000000) ≤ Real.cos (12421/2048) ∧ Real.cos (12421/2048) ≤ (9762792680337/10000000000000)) ∧ ((-10825780952969/50000000000000) ≤ Real.sin (12421/2048) ∧ Real.sin (12421/2048) ≤ (-21651508415389/100000000000000)) := by
  have h0 := trig_base (12421/16777216) (3124999143567/3125000000000) (24999993148537/25000000000000) (7403492251/10000000000000) (37017461257/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12421/16777216) (3124999143567/3125000000000) (24999993148537/25000000000000) (7403492251/10000000000000) (37017461257/50000000000000) (19999989037659/20000000000000) (6249996574269/6250000000000) (9999989037659/10000000000000) (3124996574269/3125000000000) (3701745111/2500000000000) (148069804449/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/16777216) = (12421/8388608) by norm_num] at h1
  have h2 := trig_dbl (12421/8388608) (9999989037659/10000000000000) (3124996574269/3125000000000) (3701745111/2500000000000) (148069804449/100000000000000) (999997807533/1000000000000) (99999780753337/100000000000000) (499997807533/500000000000) (49999780753337/50000000000000) (296139284241/100000000000000) (14806964213/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/8388608) = (12421/4194304) by norm_num] at h2
  have h3 := trig_dbl (12421/4194304) (499997807533/500000000000) (49999780753337/50000000000000) (296139284241/100000000000000) (14806964213/5000000000000) (49999561507561/50000000000000) (99999123015271/100000000000000) (24999561507561/25000000000000) (49999123015271/50000000000000) (592275971379/100000000000000) (592275971419/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/4194304) = (12421/2097152) by norm_num] at h3
  have h4 := trig_dbl (12421/2097152) (24999561507561/25000000000000) (49999123015271/50000000000000) (592275971379/100000000000000) (592275971419/100000000000000) (24999123022813/25000000000000) (99996492091849/100000000000000) (12499123022813/12500000000000) (49996492091849/50000000000000) (47381246643/4000000000000) (1184531166159/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/2097152) = (12421/1048576) by norm_num] at h4
  have h5 := trig_dbl (12421/1048576) (12499123022813/12500000000000) (49996492091849/50000000000000) (47381246643/4000000000000) (1184531166159/100000000000000) (12498246107153/12500000000000) (99985968859613/100000000000000) (6248246107153/6250000000000) (49985968859613/50000000000000) (118444806153/5000000000000) (2368896123257/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/1048576) = (12421/524288) by norm_num] at h5
  have h6 := trig_dbl (12421/524288) (6248246107153/6250000000000) (49985968859613/50000000000000) (118444806153/5000000000000) (2368896123257/100000000000000) (49971941651907/50000000000000) (99943883313369/100000000000000) (24971941651907/25000000000000) (49943883313369/50000000000000) (4736462713331/100000000000000) (148014459811/3125000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/524288) = (12421/262144) by norm_num] at h6
  have h7 := trig_dbl (12421/262144) (24971941651907/25000000000000) (49943883313369/50000000000000) (4736462713331/100000000000000) (148014459811/3125000000000) (99775659178599/100000000000000) (99775659216777/100000000000000) (49775659178599/50000000000000) (49775659216777/50000000000000) (4731146820549/50000000000000) (189245872883/2000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/262144) = (12421/131072) by norm_num] at h7
  have h8 := trig_dbl (12421/131072) (49775659178599/50000000000000) (49775659216777/50000000000000) (4731146820549/50000000000000) (189245872883/2000000000000) (99104649866561/100000000000000) (99104650018589/100000000000000) (49104649866561/50000000000000) (49104650018589/50000000000000) (4709919033271/25000000000000) (4709919038403/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/131072) = (12421/65536) by norm_num] at h8
  have h9 := trig_dbl (12421/65536) (49104649866561/50000000000000) (49104650018589/50000000000000) (4709919033271/25000000000000) (4709919038403/25000000000000) (96450665540701/100000000000000) (3858026645517/4000000000000) (46450665540701/50000000000000) (1858026645517/2000000000000) (37004628004579/100000000000000) (37004628159467/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/65536) = (12421/32768) by norm_num] at h9
  have h10 := trig_dbl (12421/32768) (46450665540701/50000000000000) (1858026645517/2000000000000) (37004628004579/100000000000000) (37004628159467/100000000000000) (43153286583481/50000000000000) (86306575386279/100000000000000) (18153286583481/25000000000000) (36306575386279/50000000000000) (1375111679119/2000000000000) (68755585127739/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/32768) = (12421/16384) by norm_num] at h10
  have h11 := trig_dbl (12421/16384) (18153286583481/25000000000000) (36306575386279/50000000000000) (1375111679119/2000000000000) (68755585127739/100000000000000) (26363345102559/50000000000000) (52726696651183/100000000000000) (1363345102559/25000000000000) (2726696651183/50000000000000) (19970237116271/20000000000000) (624069958667/625000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/16384) = (12421/8192) by norm_num] at h11
  have h12 := trig_dbl (12421/8192) (1363345102559/25000000000000) (2726696651183/50000000000000) (19970237116271/20000000000000) (624069958667/625000000000) (297393578987/100000000000000) (297394985103/100000000000000) (-49702606421013/50000000000000) (-49702605014897/50000000000000) (2722632496941/25000000000000) (1361319573121/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/8192) = (12421/4096) by norm_num] at h12
  have h13 := trig_dbl (12421/4096) (-49702606421013/50000000000000) (-49702605014897/50000000000000) (2722632496941/25000000000000) (1361319573121/12500000000000) (49406978905337/50000000000000) (19762792680337/20000000000000) (24406978905337/25000000000000) (9762792680337/10000000000000) (-10825780952969/50000000000000) (-21651508415389/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12421/4096) = (12421/2048) by norm_num] at h13
  exact h13
theorem cs_1_17_0 : ((-24559430929191/25000000000000) ≤ Real.cos (19687/2048) ∧ Real.cos (19687/2048) ≤ (-12279713072103/12500000000000)) ∧ ((-18691003634103/100000000000000) ≤ Real.sin (19687/2048) ∧ Real.sin (19687/2048) ≤ (-18690890529479/100000000000000)) := by
  have h0 := trig_base (19687/33554432) (99999982788079/100000000000000) (49999991394041/50000000000000) (58671828717/100000000000000) (733397859/1250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (19687/33554432) (99999982788079/100000000000000) (49999991394041/50000000000000) (58671828717/100000000000000) (733397859/1250000000000) (624999784851/625000000000) (99999965576167/100000000000000) (312499784851/312500000000) (49999965576167/50000000000000) (29335909309/25000000000000) (117343637243/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/33554432) = (19687/16777216) by norm_num] at h1
  have h2 := trig_dbl (19687/16777216) (312499784851/312500000000) (49999965576167/50000000000000) (29335909309/25000000000000) (117343637243/100000000000000) (99999862304687/100000000000000) (24999965576179/25000000000000) (49999862304687/50000000000000) (12499965576179/12500000000000) (46937422579/20000000000000) (23468711291/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/16777216) = (19687/8388608) by norm_num] at h2
  have h3 := trig_dbl (19687/8388608) (49999862304687/50000000000000) (12499965576179/12500000000000) (46937422579/20000000000000) (23468711291/10000000000000) (49999724609753/50000000000000) (99999449219623/100000000000000) (24999724609753/25000000000000) (49999449219623/50000000000000) (469372933177/100000000000000) (58671616651/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/8388608) = (19687/4194304) by norm_num] at h3
  have h4 := trig_dbl (19687/4194304) (24999724609753/25000000000000) (49999449219623/50000000000000) (469372933177/100000000000000) (58671616651/12500000000000) (49998898445079/50000000000000) (99997796890627/100000000000000) (24998898445079/25000000000000) (49997796890627/50000000000000) (187747105099/20000000000000) (23468388139/2500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/4194304) = (19687/2097152) by norm_num] at h4
  have h5 := trig_dbl (19687/2097152) (24998898445079/25000000000000) (49997796890627/50000000000000) (187747105099/20000000000000) (23468388139/2500000000000) (99991187754779/100000000000000) (6249449234791/6250000000000) (49991187754779/50000000000000) (3124449234791/3125000000000) (187738832549/10000000000000) (1877388325639/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/2097152) = (19687/1048576) by norm_num] at h5
  have h6 := trig_dbl (19687/1048576) (49991187754779/50000000000000) (3124449234791/3125000000000) (187738832549/10000000000000) (1877388325639/100000000000000) (49982377062671/50000000000000) (1999295082657/2000000000000) (24982377062671/25000000000000) (999295082657/1000000000000) (469264361341/12500000000000) (3754114891167/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/1048576) = (19687/524288) by norm_num] at h6
  have h7 := trig_dbl (19687/524288) (24982377062671/25000000000000) (999295082657/1000000000000) (469264361341/12500000000000) (3754114891167/100000000000000) (19971813238447/20000000000000) (99859066222247/100000000000000) (9971813238447/10000000000000) (49859066222247/50000000000000) (375146854947/5000000000000) (3751468550473/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/524288) = (19687/262144) by norm_num] at h7
  have h8 := trig_dbl (19687/262144) (9971813238447/10000000000000) (49859066222247/50000000000000) (375146854947/5000000000000) (3751468550473/50000000000000) (49718529631233/50000000000000) (99437059382177/100000000000000) (24718529631233/25000000000000) (49437059382177/50000000000000) (14963577498089/100000000000000) (14963577511097/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/262144) = (19687/131072) by norm_num] at h8
  have h9 := trig_dbl (19687/131072) (24718529631233/25000000000000) (49437059382177/50000000000000) (14963577498089/100000000000000) (14963577511097/100000000000000) (97760913140823/100000000000000) (24440228403569/25000000000000) (47760913140823/50000000000000) (11940228403569/12500000000000) (29590210702061/100000000000000) (29590210799437/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/131072) = (19687/65536) by norm_num] at h9
  have h10 := trig_dbl (19687/65536) (47760913140823/50000000000000) (11940228403569/12500000000000) (29590210702061/100000000000000) (29590210799437/100000000000000) (91244192961809/100000000000000) (45622097385407/50000000000000) (41244192961809/50000000000000) (20622097385407/25000000000000) (56530219326391/100000000000000) (28265110036403/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/65536) = (19687/32768) by norm_num] at h10
  have h11 := trig_dbl (19687/32768) (41244192961809/50000000000000) (20622097385407/25000000000000) (56530219326391/100000000000000) (28265110036403/50000000000000) (68043338122837/100000000000000) (34021672045857/50000000000000) (18043338122837/50000000000000) (9021672045857/25000000000000) (46630865481421/50000000000000) (11657717035599/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/32768) = (19687/16384) by norm_num] at h11
  have h12 := trig_dbl (19687/16384) (18043338122837/50000000000000) (9021672045857/25000000000000) (46630865481421/50000000000000) (11657717035599/12500000000000) (65112410123/500000000000) (81390566503/625000000000) (-184887589877/250000000000) (-231109433497/312500000000) (4206882364209/6250000000000) (4206883995943/6250000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/16384) = (19687/8192) by norm_num] at h12
  have h13 := trig_dbl (19687/8192) (-184887589877/250000000000) (-231109433497/312500000000) (4206882364209/6250000000000) (4206883995943/6250000000000) (10938689587467/20000000000000) (27346736712421/50000000000000) (938689587467/10000000000000) (2346736712421/25000000000000) (-4977924114573/5000000000000) (-2488960511951/2500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/8192) = (19687/4096) by norm_num] at h13
  have h14 := trig_dbl (19687/4096) (938689587467/10000000000000) (2346736712421/25000000000000) (-4977924114573/5000000000000) (-2488960511951/2500000000000) (440569070809/50000000000000) (220286927897/25000000000000) (-24559430929191/25000000000000) (-12279713072103/12500000000000) (-18691003634103/100000000000000) (-18690890529479/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(19687/4096) = (19687/2048) by norm_num] at h14
  exact h14
theorem rcbox_17_0 : CERT4 2 (-36457/200000) (122893/125000) (51980020947/6250000000) (1/2) (1) (17/2) (9) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (17/2) (9) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (17/2) (9) (12421/2048) (3467664419/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (12421/2048) _ _ _ _ (3467664419/20000000000) cs_0_17_0.1 cs_0_17_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-36457/200000) (122893/125000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (2089181/250000) (17878877/2000000) (-328113/200000) (-2115701/2000000) (3354789865859/500000000000) (2851691441/62500000000) (3377603390631/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (17/2) (9) (19687/2048) (1098870529/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (19687/2048) _ _ _ _ (1098870529/4000000000) cs_1_17_0.1 cs_1_17_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-36457/200000) (122893/125000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (799468573611/200000000000) (572507171007/125000000000) (-230271295139/125000000000) (-1259455861111/1000000000000) (-2878783309511/500000000000) (-40439658561/250000000000) (-3417524039111/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (9) (577350271/1000000000) (51980020947/6250000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_18_0 : ((387407575621/390625000000) ≤ Real.cos (13131/2048) ∧ Real.cos (13131/2048) ≤ (4958817347821/5000000000000)) ∧ ((3202071317867/25000000000000) ≤ Real.sin (13131/2048) ∧ Real.sin (13131/2048) ≤ (12808345895841/100000000000000)) := by
  have h0 := trig_base (13131/16777216) (99999969371491/100000000000000) (12499996171437/12500000000000) (78266851061/100000000000000) (39133425533/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (13131/16777216) (99999969371491/100000000000000) (12499996171437/12500000000000) (78266851061/100000000000000) (39133425533/50000000000000) (99999938742991/100000000000000) (49999969371501/50000000000000) (49999938742991/50000000000000) (24999969371501/25000000000000) (78266827089/50000000000000) (156533654189/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/16777216) = (13131/8388608) by norm_num] at h1
  have h2 := trig_dbl (13131/8388608) (49999938742991/50000000000000) (24999969371501/25000000000000) (78266827089/50000000000000) (156533654189/100000000000000) (49999877486057/50000000000000) (99999754972159/100000000000000) (24999877486057/25000000000000) (49999754972159/50000000000000) (78266731201/25000000000000) (313066924827/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/8388608) = (13131/4194304) by norm_num] at h2
  have h3 := trig_dbl (13131/4194304) (24999877486057/25000000000000) (49999754972159/50000000000000) (78266731201/25000000000000) (313066924827/100000000000000) (99999019890857/100000000000000) (49999509945519/50000000000000) (49999019890857/50000000000000) (24999509945519/25000000000000) (313065390601/50000000000000) (4007237/640000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/4194304) = (13131/2097152) by norm_num] at h3
  have h4 := trig_dbl (13131/2097152) (49999019890857/50000000000000) (24999509945519/25000000000000) (313065390601/50000000000000) (4007237/640000000) (24999019900463/25000000000000) (99996079602577/100000000000000) (12499019900463/12500000000000) (49996079602577/50000000000000) (1252237015343/100000000000000) (250447403089/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/2097152) = (13131/1048576) by norm_num] at h4
  have h5 := trig_dbl (13131/1048576) (12499019900463/12500000000000) (49996079602577/50000000000000) (1252237015343/100000000000000) (250447403089/20000000000000) (24996079755547/25000000000000) (99984319025089/100000000000000) (12496079755547/12500000000000) (49984319025089/50000000000000) (1252138829989/50000000000000) (125213883011/5000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/1048576) = (13131/524288) by norm_num] at h5
  have h6 := trig_dbl (13131/524288) (12496079755547/12500000000000) (49984319025089/50000000000000) (1252138829989/50000000000000) (125213883011/5000000000000) (49968642962237/50000000000000) (3997491437443/4000000000000) (24968642962237/25000000000000) (1997491437443/2000000000000) (5006984539059/100000000000000) (2503492269917/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/524288) = (13131/262144) by norm_num] at h6
  have h7 := trig_dbl (13131/262144) (24968642962237/25000000000000) (1997491437443/2000000000000) (5006984539059/100000000000000) (2503492269917/50000000000000) (49874650510053/50000000000000) (99749301066453/100000000000000) (24874650510053/25000000000000) (49749301066453/50000000000000) (312544023183/3125000000000) (39068002913/390625000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/262144) = (13131/131072) by norm_num] at h7
  have h8 := trig_dbl (13131/131072) (24874650510053/25000000000000) (49749301066453/50000000000000) (312544023183/3125000000000) (39068002913/390625000000) (24749929519891/25000000000000) (12374964783003/12500000000000) (12249929519891/12500000000000) (6124964783003/6250000000000) (4975630941237/25000000000000) (4975630947799/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/131072) = (13131/65536) by norm_num] at h8
  have h9 := trig_dbl (13131/65536) (12249929519891/12500000000000) (6124964783003/6250000000000) (4975630941237/25000000000000) (4975630947799/25000000000000) (9603889487507/10000000000000) (1920777911963/2000000000000) (4603889487507/5000000000000) (920777911963/1000000000000) (3900872214217/10000000000000) (19504361170233/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/65536) = (13131/32768) by norm_num] at h9
  have h10 := trig_dbl (13131/32768) (4603889487507/5000000000000) (920777911963/1000000000000) (3900872214217/10000000000000) (19504361170233/50000000000000) (84783193652709/100000000000000) (16956639263179/20000000000000) (34783193652709/50000000000000) (6956639263179/10000000000000) (71836738316567/100000000000000) (35918369904999/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/32768) = (13131/16384) by norm_num] at h10
  have h11 := trig_dbl (13131/16384) (34783193652709/50000000000000) (6956639263179/10000000000000) (71836738316567/100000000000000) (35918369904999/50000000000000) (24197411213637/50000000000000) (12098707459501/25000000000000) (-802588786363/25000000000000) (-401292540499/12500000000000) (19989689441953/20000000000000) (49974228470101/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/16384) = (13131/8192) by norm_num] at h11
  have h12 := trig_dbl (13131/8192) (-802588786363/25000000000000) (-401292540499/12500000000000) (19989689441953/20000000000000) (49974228470101/50000000000000) (51531424979/50000000000000) (16103719/15625000000) (-24948468575021/25000000000000) (-7796396281/7812500000) (-160435021509/2500000000000) (-6417370607957/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/8192) = (13131/4096) by norm_num] at h12
  have h13 := trig_dbl (13131/4096) (-24948468575021/25000000000000) (-7796396281/7812500000) (-160435021509/2500000000000) (-6417370607957/100000000000000) (778032575621/781250000000) (9958817347821/10000000000000) (387407575621/390625000000) (4958817347821/5000000000000) (3202071317867/25000000000000) (12808345895841/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13131/4096) = (13131/2048) by norm_num] at h13
  exact h13
theorem cs_1_18_0 : ((-1480530844619/2000000000000) ≤ Real.cos (5203/512) ∧ Real.cos (5203/512) ≤ (-18506623716939/25000000000000)) ∧ ((-8403943003293/12500000000000) ≤ Real.sin (5203/512) ∧ Real.sin (5203/512) ≤ (-13446290534963/20000000000000)) := by
  have h0 := trig_base (5203/8388608) (24999995191187/25000000000000) (399999923059/400000000000) (99239343/160000000000) (31012294689/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (5203/8388608) (24999995191187/25000000000000) (399999923059/400000000000) (99239343/160000000000) (31012294689/50000000000000) (99999961529499/100000000000000) (3124998797797/3125000000000) (49999961529499/50000000000000) (1562498797797/1562500000000) (15506144361/12500000000000) (24809830979/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/8388608) = (5203/4194304) by norm_num] at h1
  have h2 := trig_dbl (5203/4194304) (49999961529499/50000000000000) (1562498797797/1562500000000) (15506144361/12500000000000) (24809830979/20000000000000) (19999969223611/20000000000000) (24999961529519/25000000000000) (9999969223611/10000000000000) (12499961529519/12500000000000) (124049059443/50000000000000) (248098118901/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/4194304) = (5203/2097152) by norm_num] at h2
  have h3 := trig_dbl (5203/2097152) (9999969223611/10000000000000) (12499961529519/12500000000000) (124049059443/50000000000000) (248098118901/100000000000000) (99999384473167/100000000000000) (24999846118313/25000000000000) (49999384473167/50000000000000) (12499846118313/12500000000000) (496194710659/100000000000000) (49619471069/10000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/2097152) = (5203/1048576) by norm_num] at h3
  have h4 := trig_dbl (5203/1048576) (49999384473167/50000000000000) (12499846118313/12500000000000) (496194710659/100000000000000) (49619471069/10000000000000) (49998768953911/50000000000000) (99997537908163/100000000000000) (24998768953911/25000000000000) (49997537908163/50000000000000) (992377204471/100000000000000) (124047150567/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/1048576) = (5203/524288) by norm_num] at h4
  have h5 := trig_dbl (5203/524288) (24998768953911/25000000000000) (49997537908163/50000000000000) (992377204471/100000000000000) (124047150567/12500000000000) (99990151873763/100000000000000) (12498768984391/12500000000000) (49990151873763/50000000000000) (6248768984391/6250000000000) (79386267039/4000000000000) (49616416903/2500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/524288) = (5203/262144) by norm_num] at h5
  have h6 := trig_dbl (5203/262144) (49990151873763/50000000000000) (6248768984391/6250000000000) (79386267039/4000000000000) (49616416903/2500000000000) (3998424454979/4000000000000) (19992122275987/20000000000000) (1998424454979/2000000000000) (9992122275987/10000000000000) (396853154597/10000000000000) (396853154637/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/262144) = (5203/131072) by norm_num] at h6
  have h7 := trig_dbl (5203/131072) (1998424454979/2000000000000) (9992122275987/10000000000000) (396853154597/10000000000000) (396853154637/10000000000000) (24960626889113/25000000000000) (24960626894569/25000000000000) (12460626889113/12500000000000) (12460626894569/12500000000000) (3965405245911/50000000000000) (7930810493489/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/131072) = (5203/65536) by norm_num] at h7
  have h8 := trig_dbl (5203/65536) (12460626889113/12500000000000) (12460626894569/12500000000000) (3965405245911/50000000000000) (7930810493489/100000000000000) (49685511190299/50000000000000) (99371022467621/100000000000000) (24685511190299/25000000000000) (49371022467621/50000000000000) (15811659274697/100000000000000) (988228705309/6250000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/65536) = (5203/32768) by norm_num] at h8
  have h9 := trig_dbl (5203/32768) (24685511190299/25000000000000) (49371022467621/50000000000000) (15811659274697/100000000000000) (988228705309/6250000000000) (4874995701811/5000000000000) (48749957189967/50000000000000) (2374995701811/2500000000000) (23749957189967/25000000000000) (15612755678509/50000000000000) (15612755716147/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/32768) = (5203/16384) by norm_num] at h9
  have h10 := trig_dbl (5203/16384) (2374995701811/2500000000000) (23749957189967/25000000000000) (15612755678509/50000000000000) (15612755716147/50000000000000) (90249673337931/100000000000000) (90249674644043/100000000000000) (40249673337931/50000000000000) (40249674644043/50000000000000) (29664182103907/50000000000000) (11865672956029/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/16384) = (5203/8192) by norm_num] at h10
  have h11 := trig_dbl (5203/8192) (40249673337931/50000000000000) (40249674644043/50000000000000) (29664182103907/50000000000000) (11865672956029/20000000000000) (32400724076203/50000000000000) (64801452358053/100000000000000) (7400724076203/25000000000000) (14801452358053/50000000000000) (23879472790383/25000000000000) (47758947591279/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/8192) = (5203/4096) by norm_num] at h11
  have h12 := trig_dbl (5203/4096) (7400724076203/25000000000000) (14801452358053/50000000000000) (23879472790383/25000000000000) (47758947591279/50000000000000) (4381657348167/50000000000000) (8763319676309/100000000000000) (-20618342651833/25000000000000) (-41236680323691/50000000000000) (56552124546183/100000000000000) (28276071497723/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/4096) = (5203/2048) by norm_num] at h12
  have h13 := trig_dbl (5203/2048) (-20618342651833/25000000000000) (-41236680323691/50000000000000) (56552124546183/100000000000000) (28276071497723/50000000000000) (68018552164731/100000000000000) (1062790134271/1562500000000) (18018552164731/50000000000000) (281540134271/781250000000) (-46640458479023/50000000000000) (-4664043763073/5000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/2048) = (5203/1024) by norm_num] at h13
  have h14 := trig_dbl (5203/1024) (18018552164731/50000000000000) (281540134271/781250000000) (-46640458479023/50000000000000) (-4664043763073/5000000000000) (519469155381/4000000000000) (6493376283061/50000000000000) (-1480530844619/2000000000000) (-18506623716939/25000000000000) (-8403943003293/12500000000000) (-13446290534963/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(5203/1024) = (5203/512) by norm_num] at h14
  exact h14
theorem rcbox_18_0 : CERT4 2 (-9377/100000) (995493/1000000) (9730627450899/1000000000000) (1/2) (1) (9) (19/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (9) (19/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (9) (19/2) (13131/2048) (3465929421/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (13131/2048) _ _ _ _ (3465929421/20000000000) cs_0_18_0.1 cs_0_18_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (-9377/100000) (995493/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (8959437/1000000) (19008137/2000000) (-178163/200000) (-692367/2000000) (3666501414539/500000000000) (-268473762351/1000000000000) (1766132263149/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (9) (19/2) (5203/512) (549414741/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (5203/512) _ _ _ _ (549414741/2000000000) cs_1_18_0.1 cs_1_18_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (-9377/100000) (995493/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (4409391/1000000) (2484575576389/500000000000) (-152096513889/125000000000) (-657011958333/1000000000000) (-1260888305857/250000000000) (261232656373/1000000000000) (-2761074075399/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (19/2) (577350271/1000000000) (9730627450899/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_19_0 : ((44461982786167/50000000000000) ≤ Real.cos (13841/2048) ∧ Real.cos (13841/2048) ≤ (11115499481087/12500000000000)) ∧ ((45744094774757/100000000000000) ≤ Real.sin (13841/2048) ∧ Real.sin (13841/2048) ≤ (45744167250879/100000000000000)) := by
  have h0 := trig_base (13841/16777216) (49999982984873/50000000000000) (12499995746219/12500000000000) (82498779473/100000000000000) (41249389739/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (13841/16777216) (49999982984873/50000000000000) (12499995746219/12500000000000) (82498779473/100000000000000) (41249389739/50000000000000) (99999931939503/100000000000000) (24999982984879/25000000000000) (49999931939503/50000000000000) (12499982984879/12500000000000) (41249375699/25000000000000) (164997502807/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/16777216) = (13841/8388608) by norm_num] at h1
  have h2 := trig_dbl (13841/8388608) (49999931939503/50000000000000) (12499982984879/12500000000000) (41249375699/25000000000000) (164997502807/100000000000000) (99999727758197/100000000000000) (399998911033/400000000000) (49999727758197/50000000000000) (199998911033/200000000000) (329994556399/100000000000000) (164997278211/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/8388608) = (13841/4194304) by norm_num] at h2
  have h3 := trig_dbl (13841/4194304) (49999727758197/50000000000000) (199998911033/200000000000) (329994556399/100000000000000) (164997278211/50000000000000) (12499863879469/12500000000000) (19999782207193/20000000000000) (6249863879469/6250000000000) (9999782207193/10000000000000) (131997103853/20000000000000) (659985519313/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/4194304) = (13841/2097152) by norm_num] at h3
  have h4 := trig_dbl (13841/2097152) (6249863879469/6250000000000) (9999782207193/10000000000000) (131997103853/20000000000000) (659985519313/100000000000000) (99995644190441/100000000000000) (49997822095647/50000000000000) (49995644190441/50000000000000) (24997822095647/25000000000000) (164992786313/12500000000000) (1319942290607/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/2097152) = (13841/1048576) by norm_num] at h4
  have h5 := trig_dbl (13841/1048576) (49995644190441/50000000000000) (24997822095647/25000000000000) (164992786313/12500000000000) (1319942290607/100000000000000) (99982577520687/100000000000000) (99982577524099/100000000000000) (49982577520687/50000000000000) (49982577524099/50000000000000) (1319827302159/50000000000000) (263965460457/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/1048576) = (13841/524288) by norm_num] at h5
  have h6 := trig_dbl (13841/524288) (49982577520687/50000000000000) (49982577524099/50000000000000) (1319827302159/50000000000000) (263965460457/10000000000000) (99930322224459/100000000000000) (99930322238103/100000000000000) (49930322224459/50000000000000) (49930322238103/50000000000000) (2638734817763/50000000000000) (5277469636391/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/524288) = (13841/262144) by norm_num] at h6
  have h7 := trig_dbl (13841/262144) (49930322224459/50000000000000) (49930322238103/50000000000000) (2638734817763/50000000000000) (5277469636391/100000000000000) (24930370774383/25000000000000) (99721483152033/100000000000000) (12430370774383/12500000000000) (49721483152033/50000000000000) (658764398579/6250000000000) (10540230381873/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/262144) = (13841/131072) by norm_num] at h7
  have h8 := trig_dbl (13841/131072) (12430370774383/12500000000000) (49721483152033/50000000000000) (658764398579/6250000000000) (10540230381873/100000000000000) (49444517628363/50000000000000) (98889035473517/100000000000000) (24444517628363/25000000000000) (48889035473517/50000000000000) (20963035461889/100000000000000) (10481517747017/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/131072) = (13841/65536) by norm_num] at h8
  have h9 := trig_dbl (13841/65536) (24444517628363/25000000000000) (48889035473517/50000000000000) (20963035461889/100000000000000) (10481517747017/50000000000000) (19121102146667/20000000000000) (95605511581233/100000000000000) (9121102146667/10000000000000) (45605511581233/50000000000000) (40994503191371/100000000000000) (40994503436017/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/65536) = (13841/32768) by norm_num] at h9
  have h10 := trig_dbl (13841/32768) (9121102146667/10000000000000) (45605511581233/50000000000000) (40994503191371/100000000000000) (40994503436017/100000000000000) (83194504369933/100000000000000) (1039931343293/1250000000000) (33194504369933/50000000000000) (414931343293/625000000000) (9347876276509/12500000000000) (74783012048727/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/32768) = (13841/16384) by norm_num] at h10
  have h11 := trig_dbl (13841/16384) (33194504369933/50000000000000) (414931343293/625000000000) (9347876276509/12500000000000) (74783012048727/100000000000000) (2203750240731/5000000000000) (8815002605923/20000000000000) (-296249759269/2500000000000) (-1184997394077/10000000000000) (49647699185627/50000000000000) (248238525159/250000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/16384) = (13841/8192) by norm_num] at h11
  have h12 := trig_dbl (13841/8192) (-296249759269/2500000000000) (-1184997394077/10000000000000) (49647699185627/50000000000000) (248238525159/250000000000) (1404218823969/100000000000000) (87763919867/6250000000000) (-48595781176031/50000000000000) (-3037236080133/3125000000000) (-23532993062287/100000000000000) (-11766478831377/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/8192) = (13841/4096) by norm_num] at h12
  have h13 := trig_dbl (13841/4096) (-48595781176031/50000000000000) (-3037236080133/3125000000000) (-23532993062287/100000000000000) (-11766478831377/50000000000000) (94461982786167/100000000000000) (23615499481087/25000000000000) (44461982786167/50000000000000) (11115499481087/12500000000000) (45744094774757/100000000000000) (45744167250879/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13841/4096) = (13841/2048) by norm_num] at h13
  exact h13
theorem cs_1_19_0 : ((-876063956869/3125000000000) ≤ Real.cos (21937/2048) ∧ Real.cos (21937/2048) ≤ (-7008489600857/25000000000000)) ∧ ((-95990135500593/100000000000000) ≤ Real.sin (21937/2048) ∧ Real.sin (21937/2048) ≤ (-2999687915573/3125000000000)) := by
  have h0 := trig_base (21937/33554432) (49999989314503/50000000000000) (99999978629009/100000000000000) (65377349963/100000000000000) (32688674983/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (21937/33554432) (49999989314503/50000000000000) (99999978629009/100000000000000) (65377349963/100000000000000) (32688674983/50000000000000) (3124998664313/3125000000000) (99999957258023/100000000000000) (1562498664313/1562500000000) (49999957258023/50000000000000) (65377335991/50000000000000) (130754671989/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/33554432) = (21937/16777216) by norm_num] at h1
  have h2 := trig_dbl (21937/16777216) (1562498664313/1562500000000) (49999957258023/50000000000000) (65377335991/50000000000000) (130754671989/100000000000000) (99999829032137/100000000000000) (49999914516083/50000000000000) (49999829032137/50000000000000) (24999914516083/25000000000000) (52301824083/20000000000000) (26150912043/10000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/16777216) = (21937/8388608) by norm_num] at h2
  have h3 := trig_dbl (21937/8388608) (49999829032137/50000000000000) (24999914516083/25000000000000) (52301824083/20000000000000) (26150912043/10000000000000) (99999316129717/100000000000000) (49999658064917/50000000000000) (49999316129717/50000000000000) (24999658064917/25000000000000) (523016452443/100000000000000) (20920658099/4000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/8388608) = (21937/4194304) by norm_num] at h3
  have h4 := trig_dbl (21937/4194304) (49999316129717/50000000000000) (24999658064917/25000000000000) (523016452443/100000000000000) (20920658099/4000000000000) (3999890581503/4000000000000) (24999316134511/25000000000000) (1999890581503/2000000000000) (12499316134511/12500000000000) (1046018597869/100000000000000) (1046018597937/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/4194304) = (21937/2097152) by norm_num] at h4
  have h5 := trig_dbl (21937/2097152) (1999890581503/2000000000000) (12499316134511/12500000000000) (1046018597869/100000000000000) (1046018597937/100000000000000) (9998905844961/10000000000000) (99989058451487/100000000000000) (4998905844961/5000000000000) (49989058451487/50000000000000) (418384548391/20000000000000) (2091922742111/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/2097152) = (21937/1048576) by norm_num] at h5
  have h6 := trig_dbl (21937/1048576) (4998905844961/5000000000000) (49989058451487/50000000000000) (418384548391/20000000000000) (2091922742111/100000000000000) (4997811929357/5000000000000) (12494529824331/12500000000000) (2497811929357/2500000000000) (6244529824331/6250000000000) (2091464964393/50000000000000) (522866241157/12500000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/1048576) = (21937/524288) by norm_num] at h6
  have h7 := trig_dbl (21937/524288) (2497811929357/2500000000000) (6244529824331/6250000000000) (2091464964393/50000000000000) (522866241157/12500000000000) (9982503095101/10000000000000) (12478128872627/12500000000000) (4982503095101/5000000000000) (6228128872627/6250000000000) (2089634455157/25000000000000) (334341512913/4000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/524288) = (21937/262144) by norm_num] at h7
  have h8 := trig_dbl (21937/262144) (4982503095101/5000000000000) (6228128872627/6250000000000) (2089634455157/25000000000000) (334341512913/4000000000000) (24825337092691/25000000000000) (99301348490369/100000000000000) (12325337092691/12500000000000) (49301348490369/50000000000000) (16658576224719/100000000000000) (1665857623913/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/262144) = (21937/131072) by norm_num] at h8
  have h9 := trig_dbl (21937/131072) (12325337092691/12500000000000) (49301348490369/50000000000000) (16658576224719/100000000000000) (1665857623913/10000000000000) (97224918047017/100000000000000) (97224918518753/100000000000000) (47224918047017/50000000000000) (47224918518753/50000000000000) (32851610792631/100000000000000) (131406443603/400000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/131072) = (21937/65536) by norm_num] at h9
  have h10 := trig_dbl (21937/65536) (47224918047017/50000000000000) (47224918518753/50000000000000) (32851610792631/100000000000000) (131406443603/400000000000) (44603857690949/50000000000000) (17841543432823/20000000000000) (19603857690949/25000000000000) (7841543432823/10000000000000) (62056585095779/100000000000000) (15514146479977/25000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/65536) = (21937/32768) by norm_num] at h10
  have h11 := trig_dbl (21937/32768) (19603857690949/25000000000000) (7841543432823/10000000000000) (62056585095779/100000000000000) (15514146479977/25000000000000) (15372449454679/25000000000000) (1229796068177/2000000000000) (2872449454679/12500000000000) (229796068177/1000000000000) (97323877040313/100000000000000) (19464776551347/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/32768) = (21937/16384) by norm_num] at h11
  have h12 := trig_dbl (21937/16384) (2872449454679/12500000000000) (229796068177/1000000000000) (97323877040313/100000000000000) (19464776551347/20000000000000) (2640309078299/50000000000000) (5280623294961/100000000000000) (-22359690921701/25000000000000) (-44719376705039/50000000000000) (4472926680507/10000000000000) (8945858238887/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/16384) = (21937/8192) by norm_num] at h12
  have h13 := trig_dbl (21937/8192) (-22359690921701/25000000000000) (-44719376705039/50000000000000) (4472926680507/10000000000000) (8945858238887/20000000000000) (79992906115487/100000000000000) (249977889057/312500000000) (29992906115487/50000000000000) (93727889057/156250000000) (-80010650100347/100000000000000) (-20002649319961/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/8192) = (21937/4096) by norm_num] at h13
  have h14 := trig_dbl (21937/4096) (29992906115487/50000000000000) (93727889057/156250000000) (-80010650100347/100000000000000) (-20002649319961/25000000000000) (2248936043131/6250000000000) (17991510399143/50000000000000) (-876063956869/3125000000000) (-7008489600857/25000000000000) (-95990135500593/100000000000000) (-2999687915573/3125000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(21937/4096) = (21937/2048) by norm_num] at h14
  exact h14
theorem rcbox_19_0 : CERT4 2 (9067/1000000) (499929/500000) (1394144119623/125000000000) (1/2) (1) (19/2) (10) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (19/2) (10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (19/2) (10) (13841/2048) (433506421/2500000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (13841/2048) _ _ _ _ (433506421/2500000000) cs_0_19_0.1 cs_0_19_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (9067/1000000) (499929/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (3797647/400000) (499929/50000) (172273/2000000) (590599/1000000) (1359248283581/200000000000) (12233035931/500000000000) (1705176869031/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (19/2) (10) (21937/2048) (219757687/800000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (21937/2048) _ _ _ _ (219757687/800000000) cs_1_19_0.1 cs_1_19_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (9067/1000000) (499929/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (4749010673611/1000000000000) (660187358507/125000000000) (-449917291667/1000000000000) (41285451389/500000000000) (-2931430323817/1000000000000) (-101941909721/1000000000000) (-875659140539/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (10) (577350271/1000000000) (1394144119623/125000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_17_0
#print axioms EM.rcbox_18_0
#print axioms EM.rcbox_19_0
