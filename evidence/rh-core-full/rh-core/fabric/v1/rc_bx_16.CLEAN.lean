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
theorem cs_0_23_0 : ((-3580989651351/12500000000000) ≤ Real.cos (2085/256) ∧ Real.cos (2085/256) ≤ (-3580983071571/12500000000000)) ∧ ((23952154202391/25000000000000) ≤ Real.sin (2085/256) ∧ Real.sin (2085/256) ≤ (47904345716307/50000000000000)) := by
  have h0 := trig_base (2085/4194304) (99999987644443/100000000000000) (24999996911111/25000000000000) (9942054339/20000000000000) (3106891981/6250000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2085/4194304) (99999987644443/100000000000000) (24999996911111/25000000000000) (9942054339/20000000000000) (3106891981/6250000000000) (99999975288887/100000000000000) (9999997528889/10000000000000) (49999975288887/50000000000000) (4999997528889/5000000000000) (49710265553/50000000000000) (99420531109/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/4194304) = (2085/2097152) by norm_num] at h1
  have h2 := trig_dbl (2085/2097152) (49999975288887/50000000000000) (4999997528889/5000000000000) (49710265553/50000000000000) (99420531109/100000000000000) (24999975288893/25000000000000) (19999980231117/20000000000000) (12499975288893/12500000000000) (9999980231117/10000000000000) (9942048197/5000000000000) (198840963947/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/2097152) = (2085/1048576) by norm_num] at h2
  have h3 := trig_dbl (2085/1048576) (12499975288893/12500000000000) (9999980231117/10000000000000) (9942048197/5000000000000) (198840963947/100000000000000) (49999802311339/50000000000000) (99999604622731/100000000000000) (24999802311339/25000000000000) (49999604622731/50000000000000) (397681141707/100000000000000) (198840570861/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/1048576) = (2085/524288) by norm_num] at h3
  have h4 := trig_dbl (2085/524288) (24999802311339/25000000000000) (49999604622731/50000000000000) (397681141707/100000000000000) (198840570861/50000000000000) (24999604624241/25000000000000) (99998418497177/100000000000000) (12499604624241/12500000000000) (49998418497177/50000000000000) (795355994049/100000000000000) (795355994081/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/524288) = (2085/262144) by norm_num] at h4
  have h5 := trig_dbl (2085/262144) (12499604624241/12500000000000) (49998418497177/50000000000000) (795355994049/100000000000000) (795355994081/100000000000000) (49996837043951/50000000000000) (19998734817751/20000000000000) (24996837043951/25000000000000) (9998734817751/10000000000000) (1590661673781/100000000000000) (1590661673853/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/262144) = (2085/131072) by norm_num] at h5
  have h6 := trig_dbl (2085/131072) (24996837043951/25000000000000) (9998734817751/10000000000000) (1590661673781/100000000000000) (1590661673853/100000000000000) (49987348976147/50000000000000) (99974697955707/100000000000000) (24987348976147/25000000000000) (49974697955707/50000000000000) (795230213031/25000000000000) (795230213081/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/131072) = (2085/65536) by norm_num] at h6
  have h7 := trig_dbl (2085/65536) (24987348976147/25000000000000) (49974697955707/50000000000000) (795230213031/25000000000000) (795230213081/25000000000000) (2497470435423/2500000000000) (49949408715283/50000000000000) (1247470435423/1250000000000) (24949408715283/25000000000000) (3179311175901/50000000000000) (6358622352637/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/65536) = (2085/32768) by norm_num] at h7
  have h8 := trig_dbl (2085/32768) (1247470435423/1250000000000) (24949408715283/25000000000000) (3179311175901/50000000000000) (6358622352637/100000000000000) (24898919796071/25000000000000) (99595679238759/100000000000000) (12398919796071/12500000000000) (49595679238759/50000000000000) (3172877357557/25000000000000) (6345754717683/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/32768) = (2085/16384) by norm_num] at h8
  have h9 := trig_dbl (2085/16384) (12398919796071/12500000000000) (49595679238759/50000000000000) (3172877357557/25000000000000) (6345754717683/50000000000000) (768666060547/781250000000) (19677851193231/20000000000000) (378041060547/390625000000) (9677851193231/10000000000000) (6294440300659/25000000000000) (6294440310121/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/16384) = (2085/8192) by norm_num] at h9
  have h10 := trig_dbl (2085/8192) (378041060547/390625000000) (9677851193231/10000000000000) (6294440300659/25000000000000) (6294440310121/25000000000000) (46830401440809/50000000000000) (93660803718323/100000000000000) (21830401440809/25000000000000) (43660803718323/50000000000000) (48733325041887/100000000000000) (48733325332821/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/8192) = (2085/4096) by norm_num] at h10
  have h11 := trig_dbl (2085/4096) (21830401440809/25000000000000) (43660803718323/50000000000000) (48733325041887/100000000000000) (48733325332821/100000000000000) (762506283307/1000000000000) (38125315626599/50000000000000) (262506283307/500000000000) (13125315626599/25000000000000) (17021888787357/20000000000000) (851094460759/1000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/4096) = (2085/2048) by norm_num] at h11
  have h12 := trig_dbl (2085/2048) (262506283307/500000000000) (13125315626599/25000000000000) (17021888787357/20000000000000) (851094460759/1000000000000) (27563819510261/100000000000000) (3445478205957/12500000000000) (-22436180489739/50000000000000) (-2804521794043/6250000000000) (89367055208683/100000000000000) (1396360428189/1562500000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/2048) = (2085/1024) by norm_num] at h12
  have h13 := trig_dbl (2085/1024) (-22436180489739/50000000000000) (-2804521794043/6250000000000) (89367055208683/100000000000000) (1396360428189/1562500000000) (20135276782751/100000000000000) (10067643899363/50000000000000) (-29864723217249/50000000000000) (-14932356100637/25000000000000) (-80202226164679/100000000000000) (-40101096640351/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/1024) = (2085/512) by norm_num] at h13
  have h14 := trig_dbl (2085/512) (-29864723217249/50000000000000) (-14932356100637/25000000000000) (-80202226164679/100000000000000) (-40101096640351/50000000000000) (8919010348649/25000000000000) (8919016928429/25000000000000) (-3580989651351/12500000000000) (-3580983071571/12500000000000) (23952154202391/25000000000000) (47904345716307/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2085/512) = (2085/256) by norm_num] at h14
  exact h14
theorem cs_1_23_0 : ((9419778720477/10000000000000) ≤ Real.cos (26437/2048) ∧ Real.cos (26437/2048) ≤ (47098913381563/50000000000000)) ∧ ((524490306827/1562500000000) ≤ Real.sin (26437/2048) ∧ Real.sin (26437/2048) ≤ (16783751335793/50000000000000)) := by
  have h0 := trig_base (26437/33554432) (49999984480969/50000000000000) (99999968961943/100000000000000) (39394195771/50000000000000) (78788391547/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (26437/33554432) (49999984480969/50000000000000) (99999968961943/100000000000000) (39394195771/50000000000000) (78788391547/100000000000000) (19999987584777/20000000000000) (12499992240487/12500000000000) (9999987584777/10000000000000) (6249992240487/6250000000000) (6303069367/4000000000000) (78788367093/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/33554432) = (26437/16777216) by norm_num] at h1
  have h2 := trig_dbl (26437/16777216) (9999987584777/10000000000000) (6249992240487/6250000000000) (6303069367/4000000000000) (78788367093/50000000000000) (49999875847847/50000000000000) (99999751695739/100000000000000) (24999875847847/25000000000000) (49999751695739/50000000000000) (315153077079/100000000000000) (315153077103/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/16777216) = (26437/8388608) by norm_num] at h2
  have h3 := trig_dbl (26437/8388608) (24999875847847/25000000000000) (49999751695739/50000000000000) (315153077079/100000000000000) (315153077103/100000000000000) (49999503392621/50000000000000) (99999006785423/100000000000000) (24999503392621/25000000000000) (49999006785423/50000000000000) (630303024003/100000000000000) (157575756013/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/8388608) = (26437/4194304) by norm_num] at h3
  have h4 := trig_dbl (26437/4194304) (24999503392621/25000000000000) (49999006785423/50000000000000) (630303024003/100000000000000) (157575756013/25000000000000) (99996027180427/100000000000000) (3124875849411/3125000000000) (49996027180427/50000000000000) (1562375849411/1562500000000) (252116201391/20000000000000) (630290503529/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/4194304) = (26437/2097152) by norm_num] at h4
  have h5 := trig_dbl (26437/2097152) (49996027180427/50000000000000) (1562375849411/1562500000000) (252116201391/20000000000000) (630290503529/50000000000000) (99984109353039/100000000000000) (4999205467797/5000000000000) (49984109353039/50000000000000) (2499205467797/2500000000000) (1260480845737/50000000000000) (2520961691717/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/2097152) = (26437/1048576) by norm_num] at h5
  have h6 := trig_dbl (26437/1048576) (49984109353039/50000000000000) (2499205467797/2500000000000) (1260480845737/50000000000000) (2520961691717/100000000000000) (49968223756331/50000000000000) (99936447524263/100000000000000) (24968223756331/25000000000000) (49936447524263/50000000000000) (2520160497229/50000000000000) (5040320995237/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/1048576) = (26437/524288) by norm_num] at h6
  have h7 := trig_dbl (26437/524288) (24968223756331/25000000000000) (49936447524263/50000000000000) (2520160497229/50000000000000) (5040320995237/100000000000000) (99745951607393/100000000000000) (99745951653739/100000000000000) (49745951607393/50000000000000) (49745951653739/50000000000000) (2516957247867/25000000000000) (2516957248841/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/524288) = (26437/262144) by norm_num] at h7
  have h8 := trig_dbl (26437/262144) (49745951607393/50000000000000) (49745951653739/50000000000000) (2516957247867/25000000000000) (2516957248841/25000000000000) (98986388053003/100000000000000) (49493194118723/50000000000000) (48986388053003/50000000000000) (24493194118723/25000000000000) (20033349352043/100000000000000) (1001667468923/5000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/262144) = (26437/131072) by norm_num] at h8
  have h9 := trig_dbl (26437/131072) (48986388053003/50000000000000) (24493194118723/25000000000000) (20033349352043/100000000000000) (1001667468923/5000000000000) (3839465943167/4000000000000) (11998331162749/12500000000000) (1839465943167/2000000000000) (5748331162749/6250000000000) (19627228507211/50000000000000) (19627228606993/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/131072) = (26437/65536) by norm_num] at h9
  have h10 := trig_dbl (26437/65536) (1839465943167/2000000000000) (5748331162749/6250000000000) (19627228507211/50000000000000) (19627228606993/50000000000000) (84590873901781/100000000000000) (84590876560977/100000000000000) (34590873901781/50000000000000) (34590876560977/50000000000000) (36103618397771/50000000000000) (14441447659517/20000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/65536) = (26437/32768) by norm_num] at h10
  have h11 := trig_dbl (26437/32768) (34590873901781/50000000000000) (34590876560977/50000000000000) (36103618397771/50000000000000) (14441447659517/20000000000000) (11965285572889/25000000000000) (4786114965027/10000000000000) (-534714427111/12500000000000) (-213885034973/5000000000000) (799267655293/800000000000) (99908466670433/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/32768) = (26437/16384) by norm_num] at h11
  have h12 := trig_dbl (26437/16384) (-534714427111/12500000000000) (-213885034973/5000000000000) (799267655293/800000000000) (99908466670433/100000000000000) (182987232741/100000000000000) (182988491879/100000000000000) (-49817012767259/50000000000000) (-49817011508121/50000000000000) (-2136899940769/25000000000000) (-66777886877/781250000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/16384) = (26437/8192) by norm_num] at h12
  have h13 := trig_dbl (26437/8192) (-49817012767259/50000000000000) (-49817011508121/50000000000000) (-2136899940769/25000000000000) (-66777886877/781250000000) (9926938542401/10000000000000) (9926939044213/10000000000000) (4926938542401/5000000000000) (4926939044213/5000000000000) (8516287383141/50000000000000) (2129079432633/12500000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/8192) = (26437/4096) by norm_num] at h13
  have h14 := trig_dbl (26437/4096) (4926938542401/5000000000000) (4926939044213/5000000000000) (8516287383141/50000000000000) (2129079432633/12500000000000) (19419778720477/20000000000000) (97098913381563/100000000000000) (9419778720477/10000000000000) (47098913381563/50000000000000) (524490306827/1562500000000) (16783751335793/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(26437/4096) = (26437/2048) by norm_num] at h14
  exact h14
theorem rcbox_23_0 : CERT4 2 (486467/1000000) (54599/62500) (659315139471/62500000000) (1/2) (1) (23/2) (12) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (23/2) (12) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (23/2) (12) (2085/256) (3466773531/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2085/256) _ _ _ _ (3466773531/20000000000) cs_0_23_0.1 cs_0_23_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (486467/1000000) (54599/62500) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (3921193/400000) (163797/15625) (11188741/2000000) (1568599/250000) (-2410137093013/500000000000) (4390168216651/1000000000000) (-152065424177/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (23/2) (12) (26437/2048) (1098624247/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (26437/2048) _ _ _ _ (1098624247/4000000000) cs_1_23_0.1 cs_1_23_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (486467/1000000) (54599/62500) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (137863937717/31250000000) (2602504545139/500000000000) (423205142361/125000000000) (4179004222223/1000000000000) (1471993799873/500000000000) (12911509533/62500000000) (105019057989/100000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (12) (577350271/1000000000) (659315139471/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_24_0 : ((-14869376550873/25000000000000) ≤ Real.cos (34779/4096) ∧ Real.cos (34779/4096) ≤ (-5947743843163/10000000000000)) ∧ ((314020248653/390625000000) ≤ Real.sin (34779/4096) ∧ Real.sin (34779/4096) ≤ (40194648406263/50000000000000)) := by
  have h0 := trig_base (34779/67108864) (3124999580343/3125000000000) (49999993285489/50000000000000) (10364949239/20000000000000) (51824746197/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (34779/67108864) (3124999580343/3125000000000) (49999993285489/50000000000000) (10364949239/20000000000000) (51824746197/100000000000000) (99999973141953/100000000000000) (49999986570979/50000000000000) (49999973141953/50000000000000) (24999986570979/25000000000000) (10364947847/10000000000000) (4145979139/4000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/67108864) = (34779/33554432) by norm_num] at h1
  have h2 := trig_dbl (34779/33554432) (49999973141953/50000000000000) (24999986570979/25000000000000) (10364947847/10000000000000) (4145979139/4000000000000) (624999328549/625000000000) (99999892567861/100000000000000) (312499328549/312500000000) (49999892567861/50000000000000) (207298845587/100000000000000) (103649422799/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/33554432) = (34779/16777216) by norm_num] at h2
  have h3 := trig_dbl (34779/16777216) (312499328549/312500000000) (49999892567861/50000000000000) (207298845587/100000000000000) (103649422799/50000000000000) (99999570271821/100000000000000) (49999785135953/50000000000000) (49999570271821/50000000000000) (24999785135953/25000000000000) (414596800351/100000000000000) (207298400187/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/16777216) = (34779/8388608) by norm_num] at h3
  have h4 := trig_dbl (34779/8388608) (49999570271821/50000000000000) (24999785135953/25000000000000) (414596800351/100000000000000) (207298400187/50000000000000) (9999828109467/10000000000000) (99998281095011/100000000000000) (4999828109467/5000000000000) (49998281095011/50000000000000) (25912077317/3125000000000) (829186474193/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/8388608) = (34779/4194304) by norm_num] at h4
  have h5 := trig_dbl (34779/4194304) (4999828109467/5000000000000) (49998281095011/50000000000000) (25912077317/3125000000000) (829186474193/100000000000000) (19998624899373/20000000000000) (9999312449823/10000000000000) (9998624899373/10000000000000) (4999312449823/5000000000000) (829157968283/50000000000000) (414578984169/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/4194304) = (34779/2097152) by norm_num] at h5
  have h6 := trig_dbl (34779/2097152) (9998624899373/10000000000000) (4999312449823/5000000000000) (829157968283/50000000000000) (414578984169/25000000000000) (99972499878361/100000000000000) (99972499883821/100000000000000) (49972499878361/50000000000000) (49972499883821/50000000000000) (26529406423/800000000000) (1658087901593/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/2097152) = (34779/1048576) by norm_num] at h6
  have h7 := trig_dbl (34779/1048576) (49972499878361/50000000000000) (49972499883821/50000000000000) (26529406423/800000000000) (1658087901593/50000000000000) (99890029763711/100000000000000) (4994501489277/5000000000000) (49890029763711/50000000000000) (2494501489277/2500000000000) (6628703796231/100000000000000) (3314351898789/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/1048576) = (34779/524288) by norm_num] at h7
  have h8 := trig_dbl (34779/524288) (49890029763711/50000000000000) (2494501489277/2500000000000) (6628703796231/100000000000000) (3314351898789/50000000000000) (49780301396479/50000000000000) (99560602880083/100000000000000) (24780301396479/25000000000000) (49560602880083/50000000000000) (13228249187551/100000000000000) (3307062299007/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/524288) = (34779/262144) by norm_num] at h8
  have h9 := trig_dbl (34779/262144) (24780301396479/25000000000000) (49560602880083/50000000000000) (13228249187551/100000000000000) (3307062299007/25000000000000) (49125066984027/50000000000000) (24562533578373/25000000000000) (24125066984027/25000000000000) (12062533578373/12500000000000) (26224000145219/100000000000000) (41958400333/160000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/262144) = (34779/131072) by norm_num] at h9
  have h10 := trig_dbl (34779/131072) (24125066984027/25000000000000) (12062533578373/12500000000000) (26224000145219/100000000000000) (41958400333/160000000000) (46561508558703/50000000000000) (93123018450801/100000000000000) (21561508558703/25000000000000) (43123018450801/50000000000000) (50612460807403/100000000000000) (50612461291163/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/131072) = (34779/65536) by norm_num] at h10
  have h11 := trig_dbl (34779/65536) (21561508558703/25000000000000) (43123018450801/50000000000000) (50612460807403/100000000000000) (50612461291163/100000000000000) (74383784212323/100000000000000) (2975351552493/4000000000000) (24383784212323/50000000000000) (975351552493/2000000000000) (87302480550067/100000000000000) (87302484083971/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/65536) = (34779/32768) by norm_num] at h11
  have h12 := trig_dbl (34779/32768) (24383784212323/50000000000000) (975351552493/2000000000000) (87302480550067/100000000000000) (87302484083971/100000000000000) (951310292021/4000000000000) (23782766273763/100000000000000) (-1048689707979/2000000000000) (-26217233726237/50000000000000) (42575296938667/50000000000000) (85150613387797/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/32768) = (34779/16384) by norm_num] at h12
  have h13 := trig_dbl (34779/16384) (-1048689707979/2000000000000) (-26217233726237/50000000000000) (42575296938667/50000000000000) (85150613387797/100000000000000) (5498746754049/20000000000000) (429589884227/1562500000000) (-4501253245951/10000000000000) (-351660115773/781250000000) (-44648285943941/50000000000000) (-44648260432199/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/16384) = (34779/8192) by norm_num] at h13
  have h14 := trig_dbl (34779/8192) (-4501253245951/10000000000000) (-351660115773/781250000000) (-44648285943941/50000000000000) (-44648260432199/50000000000000) (10130623449127/50000000000000) (4052256156837/20000000000000) (-14869376550873/25000000000000) (-5947743843163/10000000000000) (314020248653/390625000000) (40194648406263/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(34779/8192) = (34779/4096) by norm_num] at h14
  exact h14
theorem cs_1_24_0 : ((1962932077499/3125000000000) ≤ Real.cos (13781/1024) ∧ Real.cos (13781/1024) ≤ (785173930471/1250000000000)) ∧ ((124496113167/160000000000) ≤ Real.sin (13781/1024) ∧ Real.sin (13781/1024) ≤ (15562040548629/20000000000000)) := by
  have h0 := trig_base (13781/16777216) (49999983132073/50000000000000) (99999966264151/100000000000000) (3285646069/4000000000000) (82141151731/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (13781/16777216) (49999983132073/50000000000000) (99999966264151/100000000000000) (3285646069/4000000000000) (82141151731/100000000000000) (99999932528303/100000000000000) (49999966264157/50000000000000) (49999932528303/50000000000000) (24999966264157/25000000000000) (164282248027/100000000000000) (4107056201/2500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/16777216) = (13781/8388608) by norm_num] at h1
  have h2 := trig_dbl (13781/8388608) (49999932528303/50000000000000) (24999966264157/25000000000000) (164282248027/100000000000000) (4107056201/2500000000000) (49999865056697/50000000000000) (99999730113439/100000000000000) (24999865056697/25000000000000) (49999730113439/50000000000000) (328564052677/100000000000000) (10267626647/3125000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/8388608) = (13781/4194304) by norm_num] at h2
  have h3 := trig_dbl (13781/4194304) (24999865056697/25000000000000) (49999730113439/50000000000000) (328564052677/100000000000000) (10267626647/3125000000000) (99998920456489/100000000000000) (9999892045667/10000000000000) (49998920456489/50000000000000) (4999892045667/5000000000000) (41070284897/6250000000000) (82140569801/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/4194304) = (13781/2097152) by norm_num] at h3
  have h4 := trig_dbl (13781/2097152) (49998920456489/50000000000000) (4999892045667/5000000000000) (41070284897/6250000000000) (82140569801/12500000000000) (24998920468143/25000000000000) (99995681873297/100000000000000) (12498920468143/12500000000000) (49995681873297/50000000000000) (1314220740921/100000000000000) (1314220741039/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/2097152) = (13781/1048576) by norm_num] at h4
  have h5 := trig_dbl (13781/1048576) (12498920468143/12500000000000) (49995681873297/50000000000000) (1314220740921/100000000000000) (1314220741039/100000000000000) (12497841029517/12500000000000) (99982728239037/100000000000000) (6247841029517/6250000000000) (49982728239037/50000000000000) (328526810367/12500000000000) (2628214483211/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/1048576) = (13781/524288) by norm_num] at h5
  have h6 := trig_dbl (13781/524288) (6247841029517/6250000000000) (49982728239037/50000000000000) (328526810367/12500000000000) (2628214483211/100000000000000) (99930924877097/100000000000000) (49965462444349/50000000000000) (49930924877097/50000000000000) (24965462444349/25000000000000) (2627306604937/50000000000000) (525461321073/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/524288) = (13781/262144) by norm_num] at h6
  have h7 := trig_dbl (13781/262144) (49930924877097/50000000000000) (24965462444349/25000000000000) (2627306604937/50000000000000) (525461321073/10000000000000) (24930972590823/25000000000000) (99723890409633/100000000000000) (12430972590823/12500000000000) (49723890409633/50000000000000) (655919243601/6250000000000) (2098941580353/20000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/262144) = (13781/131072) by norm_num] at h7
  have h8 := trig_dbl (13781/131072) (12430972590823/12500000000000) (49723890409633/50000000000000) (655919243601/6250000000000) (2098941580353/20000000000000) (98898610914427/100000000000000) (6181163193673/6250000000000) (48898610914427/50000000000000) (3056163193673/3125000000000) (20873508195833/100000000000000) (20873508223539/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/131072) = (13781/65536) by norm_num] at h8
  have h9 := trig_dbl (13781/65536) (48898610914427/50000000000000) (3056163193673/3125000000000) (20873508195833/100000000000000) (20873508223539/100000000000000) (4782148298721/5000000000000) (95642966695543/100000000000000) (2282148298721/2500000000000) (45642966695543/50000000000000) (8165484445497/20000000000000) (40827422435591/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/65536) = (13781/32768) by norm_num] at h9
  have h10 := trig_dbl (13781/32768) (2282148298721/2500000000000) (45642966695543/50000000000000) (8165484445497/20000000000000) (40827422435591/100000000000000) (41665606858841/50000000000000) (41665608175409/50000000000000) (16665606858841/25000000000000) (16665608175409/25000000000000) (14907877148419/20000000000000) (37269693649851/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/32768) = (13781/16384) by norm_num] at h10
  have h11 := trig_dbl (13781/16384) (16665606858841/25000000000000) (16665608175409/25000000000000) (14907877148419/20000000000000) (37269693649851/50000000000000) (44438792315751/100000000000000) (22219399668501/50000000000000) (-5561207684249/50000000000000) (-2780600331499/25000000000000) (4968976393109/5000000000000) (12422442223719/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/16384) = (13781/8192) by norm_num] at h11
  have h12 := trig_dbl (13781/8192) (-5561207684249/50000000000000) (-2780600331499/25000000000000) (4968976393109/5000000000000) (12422442223719/12500000000000) (247415622513/20000000000000) (247416247259/20000000000000) (-9752584377487/10000000000000) (-9752583752741/10000000000000) (-1105340498427/5000000000000) (-22106779849423/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/8192) = (13781/4096) by norm_num] at h12
  have h13 := trig_dbl (13781/4096) (-9752584377487/10000000000000) (-9752583752741/10000000000000) (-1105340498427/5000000000000) (-22106779849423/100000000000000) (95112889854227/100000000000000) (23778225510001/25000000000000) (45112889854227/50000000000000) (11278225510001/12500000000000) (2155982219849/5000000000000) (10779926476763/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/4096) = (13781/2048) by norm_num] at h13
  have h14 := trig_dbl (13781/2048) (45112889854227/50000000000000) (11278225510001/12500000000000) (2155982219849/5000000000000) (10779926476763/25000000000000) (5087932077499/6250000000000) (2035173930471/2500000000000) (1962932077499/3125000000000) (785173930471/1250000000000) (124496113167/160000000000) (15562040548629/20000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(13781/2048) = (13781/1024) by norm_num] at h14
  exact h14
theorem rcbox_24_0 : CERT4 2 (590981/1000000) (806561/1000000) (8258276711901/1000000000000) (1/2) (1) (12) (25/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (12) (25/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (12) (25/2) (34779/4096) (277396741/1600000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (34779/4096) _ _ _ _ (277396741/1600000000) cs_0_24_0.1 cs_0_24_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (590981/1000000) (806561/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (18766483/2000000) (806561/80000) (1772943/250000) (7790543/1000000) (-7744477991513/1000000000000) (2235748046019/500000000000) (-462869540351/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (12) (25/2) (13781/1024) (2746603529/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (13781/1024) _ _ _ _ (2746603529/10000000000) cs_1_24_0.1 cs_1_24_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (590981/1000000) (806561/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (60866218967/15625000000) (2365040576389/500000000000) (4352447/1000000) (5187090138889/1000000000000) (1376951295083/1000000000000) (6847492063/3125000000) (148672864207/125000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (25/2) (577350271/1000000000) (8258276711901/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_25_0 : ((-39072780441481/50000000000000) ≤ Real.cos (8961/1024) ∧ Real.cos (8961/1024) ≤ (-9768188730383/12500000000000)) ∧ ((12479212734211/20000000000000) ≤ Real.sin (8961/1024) ∧ Real.sin (8961/1024) ≤ (62396169408507/100000000000000)) := by
  have h0 := trig_base (8961/16777216) (99999985735939/100000000000000) (99999985735941/100000000000000) (53411719643/100000000000000) (10682343929/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8961/16777216) (99999985735939/100000000000000) (99999985735941/100000000000000) (53411719643/100000000000000) (10682343929/20000000000000) (2499999286797/2500000000000) (19999994294377/20000000000000) (1249999286797/1250000000000) (9999994294377/10000000000000) (6676464003/6250000000000) (106823424053/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/16777216) = (8961/8388608) by norm_num] at h1
  have h2 := trig_dbl (8961/8388608) (1249999286797/1250000000000) (9999994294377/10000000000000) (6676464003/6250000000000) (106823424053/100000000000000) (1562498216993/1562500000000) (99999885887573/100000000000000) (781248216993/781250000000) (49999885887573/50000000000000) (213646726197/100000000000000) (3338230097/1562500000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/8388608) = (8961/4194304) by norm_num] at h2
  have h3 := trig_dbl (8961/4194304) (781248216993/781250000000) (49999885887573/50000000000000) (213646726197/100000000000000) (3338230097/1562500000000) (12499942943841/12500000000000) (99999543550813/100000000000000) (6249942943841/6250000000000) (49999543550813/50000000000000) (427292477203/100000000000000) (427292477227/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/4194304) = (8961/2097152) by norm_num] at h3
  have h4 := trig_dbl (8961/2097152) (6249942943841/6250000000000) (49999543550813/50000000000000) (427292477203/100000000000000) (427292477227/100000000000000) (19999634842249/20000000000000) (49999087105793/50000000000000) (9999634842249/10000000000000) (24999087105793/25000000000000) (53411072057/6250000000000) (427288576481/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/2097152) = (8961/1048576) by norm_num] at h4
  have h5 := trig_dbl (8961/1048576) (9999634842249/10000000000000) (24999087105793/25000000000000) (53411072057/6250000000000) (427288576481/50000000000000) (1249908712229/1250000000000) (19998539395937/20000000000000) (624908712229/625000000000) (9998539395937/10000000000000) (1709091894729/100000000000000) (854545947421/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/1048576) = (8961/524288) by norm_num] at h5
  have h6 := trig_dbl (8961/524288) (624908712229/625000000000) (9998539395937/10000000000000) (1709091894729/100000000000000) (854545947421/50000000000000) (19994158009329/20000000000000) (19994158010421/20000000000000) (9994158009329/10000000000000) (9994158010421/10000000000000) (3417684528051/100000000000000) (3417684528371/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/524288) = (8961/262144) by norm_num] at h6
  have h7 := trig_dbl (8961/262144) (9994158009329/10000000000000) (9994158010421/10000000000000) (3417684528051/100000000000000) (3417684528371/100000000000000) (19976638863087/20000000000000) (99883194337263/100000000000000) (9976638863087/10000000000000) (49883194337263/50000000000000) (1707843959969/25000000000000) (6831375841263/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/262144) = (8961/131072) by norm_num] at h7
  have h8 := trig_dbl (8961/131072) (9976638863087/10000000000000) (49883194337263/50000000000000) (1707843959969/25000000000000) (6831375841263/100000000000000) (99533323004457/100000000000000) (49766661545783/50000000000000) (49533323004457/50000000000000) (24766661545783/25000000000000) (3407708484623/25000000000000) (545233357889/4000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/131072) = (8961/65536) by norm_num] at h8
  have h9 := trig_dbl (8961/65536) (49533323004457/50000000000000) (24766661545783/25000000000000) (3407708484623/25000000000000) (545233357889/4000000000000) (49071001757277/50000000000000) (98142003859739/100000000000000) (24071001757277/25000000000000) (48142003859739/50000000000000) (27007220011817/100000000000000) (3375902509577/12500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/65536) = (8961/32768) by norm_num] at h9
  have h10 := trig_dbl (8961/32768) (24071001757277/25000000000000) (48142003859739/50000000000000) (27007220011817/100000000000000) (3375902509577/12500000000000) (92706100095813/100000000000000) (18541220285049/20000000000000) (42706100095813/50000000000000) (8541220285049/10000000000000) (52007267229089/100000000000000) (52007267726771/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/32768) = (8961/16384) by norm_num] at h10
  have h11 := trig_dbl (8961/16384) (42706100095813/50000000000000) (8541220285049/10000000000000) (52007267229089/100000000000000) (52007267726771/100000000000000) (72952439415743/100000000000000) (72952443957733/100000000000000) (22952439415743/50000000000000) (22952443957733/50000000000000) (44420551199903/50000000000000) (3553644240623/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/16384) = (8961/8192) by norm_num] at h11
  have h12 := trig_dbl (8961/8192) (22952439415743/50000000000000) (22952443957733/50000000000000) (44420551199903/50000000000000) (3553644240623/4000000000000) (10536289502667/50000000000000) (4214517469063/20000000000000) (-14463710497333/25000000000000) (-5785482530937/10000000000000) (40782400409187/50000000000000) (81564820278621/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/8192) = (8961/4096) by norm_num] at h12
  have h13 := trig_dbl (8961/4096) (-14463710497333/25000000000000) (-5785482530937/10000000000000) (40782400409187/50000000000000) (81564820278621/100000000000000) (33471808115777/100000000000000) (16735913708053/50000000000000) (-16528191884223/50000000000000) (-8264086291947/25000000000000) (-47189197891079/50000000000000) (-94378346054811/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/4096) = (8961/2048) by norm_num] at h13
  have h14 := trig_dbl (8961/2048) (-16528191884223/50000000000000) (-8264086291947/25000000000000) (-47189197891079/50000000000000) (-94378346054811/100000000000000) (10927219558519/100000000000000) (2731811269617/25000000000000) (-39072780441481/50000000000000) (-9768188730383/12500000000000) (12479212734211/20000000000000) (62396169408507/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8961/2048) = (8961/1024) by norm_num] at h14
  exact h14
theorem cs_1_25_0 : ((132060671617/500000000000) ≤ Real.cos (56811/4096) ∧ Real.cos (56811/4096) ≤ (3301532343247/12500000000000)) ∧ ((96448843665607/100000000000000) ≤ Real.sin (56811/4096) ∧ Real.sin (56811/4096) ≤ (48224503892013/50000000000000)) := by
  have h0 := trig_base (56811/67108864) (99999964167663/100000000000000) (99999964167669/100000000000000) (10581872093/12500000000000) (338619907/400000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (56811/67108864) (99999964167663/100000000000000) (99999964167669/100000000000000) (10581872093/12500000000000) (338619907/400000000000) (49999964167669/50000000000000) (99999928335351/100000000000000) (24999964167669/25000000000000) (49999928335351/50000000000000) (8465494641/5000000000000) (169309892833/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/67108864) = (56811/33554432) by norm_num] at h1
  have h2 := trig_dbl (56811/33554432) (24999964167669/25000000000000) (49999928335351/50000000000000) (8465494641/5000000000000) (169309892833/100000000000000) (99999713341557/100000000000000) (9999971334161/10000000000000) (49999713341557/50000000000000) (4999971334161/5000000000000) (169309650149/50000000000000) (13544772013/4000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/33554432) = (56811/16777216) by norm_num] at h2
  have h3 := trig_dbl (56811/16777216) (49999713341557/50000000000000) (4999971334161/5000000000000) (169309650149/50000000000000) (13544772013/4000000000000) (49999426684757/50000000000000) (99998853369727/100000000000000) (24999426684757/25000000000000) (49998853369727/50000000000000) (42327169867/6250000000000) (84654339741/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/16777216) = (56811/8388608) by norm_num] at h3
  have h4 := trig_dbl (56811/8388608) (24999426684757/25000000000000) (49998853369727/50000000000000) (42327169867/6250000000000) (84654339741/12500000000000) (49997706765323/50000000000000) (99995413531499/100000000000000) (24997706765323/25000000000000) (49995413531499/50000000000000) (54177534969/4000000000000) (1354438374343/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/8388608) = (56811/4194304) by norm_num] at h4
  have h5 := trig_dbl (56811/4194304) (24997706765323/25000000000000) (49995413531499/50000000000000) (54177534969/4000000000000) (1354438374343/100000000000000) (24995413741003/25000000000000) (781106679433/781250000000) (12495413741003/12500000000000) (390481679433/390625000000) (1354314132423/50000000000000) (2708628265129/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/4194304) = (56811/2097152) by norm_num] at h5
  have h6 := trig_dbl (56811/2097152) (12495413741003/12500000000000) (390481679433/390625000000) (1354314132423/50000000000000) (2708628265129/100000000000000) (99926633317661/100000000000000) (19985326666261/20000000000000) (49926633317661/50000000000000) (9985326666261/10000000000000) (1353817233593/25000000000000) (1353817233827/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/2097152) = (56811/1048576) by norm_num] at h6
  have h7 := trig_dbl (56811/1048576) (49926633317661/50000000000000) (9985326666261/10000000000000) (1353817233593/25000000000000) (1353817233827/25000000000000) (99706748577447/100000000000000) (12463343578993/12500000000000) (49706748577447/50000000000000) (6213343578993/6250000000000) (2703661464029/25000000000000) (5407322930471/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/1048576) = (56811/524288) by norm_num] at h7
  have h8 := trig_dbl (56811/524288) (49706748577447/50000000000000) (6213343578993/6250000000000) (2703661464029/25000000000000) (5407322930471/50000000000000) (98830434165661/100000000000000) (98830434382371/100000000000000) (48830434165661/50000000000000) (48830434382371/50000000000000) (21502435300963/100000000000000) (10751217667067/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/524288) = (56811/262144) by norm_num] at h8
  have h9 := trig_dbl (56811/262144) (48830434165661/50000000000000) (48830434382371/50000000000000) (21502435300963/100000000000000) (10751217667067/50000000000000) (47688226016139/50000000000000) (47688226439421/50000000000000) (22688226016139/25000000000000) (22688226439421/25000000000000) (20999465027301/50000000000000) (8399786061157/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/262144) = (56811/131072) by norm_num] at h9
  have h10 := trig_dbl (56811/131072) (22688226016139/25000000000000) (22688226439421/25000000000000) (20999465027301/50000000000000) (8399786061157/20000000000000) (16472179192301/20000000000000) (82360899034631/100000000000000) (6472179192301/10000000000000) (32360899034631/50000000000000) (15246099480237/20000000000000) (76230499279289/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/131072) = (56811/65536) by norm_num] at h10
  have h11 := trig_dbl (56811/65536) (6472179192301/10000000000000) (32360899034631/50000000000000) (15246099480237/20000000000000) (76230499279289/100000000000000) (20944551748627/50000000000000) (81814670807/195312500000) (-4055448251373/25000000000000) (-15841579193/97656250000) (98675487819741/100000000000000) (12334437452683/12500000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/65536) = (56811/32768) by norm_num] at h11
  have h12 := trig_dbl (56811/32768) (-4055448251373/25000000000000) (-15841579193/97656250000) (98675487819741/100000000000000) (12334437452683/12500000000000) (1315730260377/50000000000000) (2631465683131/100000000000000) (-23684269739623/25000000000000) (-47368534316869/50000000000000) (-16006935295729/50000000000000) (-4001729420043/12500000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/32768) = (56811/16384) by norm_num] at h12
  have h13 := trig_dbl (56811/16384) (-23684269739623/25000000000000) (-47368534316869/50000000000000) (-16006935295729/50000000000000) (-4001729420043/12500000000000) (17950224346627/20000000000000) (22437785323969/25000000000000) (7950224346627/10000000000000) (9937785323969/12500000000000) (60657938355241/100000000000000) (60658011719799/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/16384) = (56811/8192) by norm_num] at h13
  have h14 := trig_dbl (56811/8192) (7950224346627/10000000000000) (9937785323969/12500000000000) (60657938355241/100000000000000) (60658011719799/100000000000000) (632060671617/1000000000000) (15801532343247/25000000000000) (132060671617/500000000000) (3301532343247/12500000000000) (96448843665607/100000000000000) (48224503892013/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(56811/8192) = (56811/4096) by norm_num] at h14
  exact h14
theorem rcbox_25_0 : CERT4 2 (180067/250000) (13871/20000) (9078095001019/1000000000000) (1/2) (5/8) (25/2) (51/4) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (5/8) (25/2) (51/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (25/2) (51/4) (8961/1024) (866499927/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (8961/1024) _ _ _ _ (866499927/10000000000) cs_0_25_0.1 cs_0_25_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (180067/250000) (13871/20000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (8309241/1000000) (4286331/500000) (1482149/160000) (595637/62500) (-7441975902221/1000000000000) (1244335052671/250000000000) (-174276061511/100000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (25/2) (51/4) (56811/4096) (1099469103/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (56811/4096) _ _ _ _ (1099469103/8000000000) cs_1_25_0.1 cs_1_25_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (180067/250000) (13871/20000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (764490612847/250000000000) (3377690633681/1000000000000) (695722572157/125000000000) (2942423883681/500000000000) (9685156151/25000000000) (2301602767691/500000000000) (2511614616129/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (51/4) (577350271/1000000000) (9078095001019/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_23_0
#print axioms EM.rcbox_24_0
#print axioms EM.rcbox_25_0
