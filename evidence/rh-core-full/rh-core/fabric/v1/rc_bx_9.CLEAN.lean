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
theorem cs_2_5_1 : ((-1280308556799/3125000000000) ≤ Real.cos (8163/4096) ∧ Real.cos (8163/4096) ≤ (-20484926668039/50000000000000)) ∧ ((1824441595441/2000000000000) ≤ Real.sin (8163/4096) ∧ Real.sin (8163/4096) ≤ (91222099259167/100000000000000)) := by
  have h0 := trig_base (8163/8388608) (49999976326643/50000000000000) (6249997040831/6250000000000) (97310527697/100000000000000) (24327631927/25000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8163/8388608) (49999976326643/50000000000000) (6249997040831/6250000000000) (97310527697/100000000000000) (24327631927/25000000000000) (49999952653297/50000000000000) (19999981061323/20000000000000) (24999952653297/25000000000000) (9999981061323/10000000000000) (194620963247/100000000000000) (19462096327/10000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/8388608) = (8163/4194304) by norm_num] at h1
  have h2 := trig_dbl (8163/4194304) (24999952653297/25000000000000) (9999981061323/10000000000000) (194620963247/100000000000000) (19462096327/10000000000000) (49999810613367/50000000000000) (99999621226819/100000000000000) (24999810613367/25000000000000) (49999621226819/50000000000000) (389241189321/100000000000000) (48655148671/12500000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/4194304) = (8163/2097152) by norm_num] at h2
  have h3 := trig_dbl (8163/2097152) (24999810613367/25000000000000) (49999621226819/50000000000000) (389241189321/100000000000000) (48655148671/12500000000000) (49999242456337/50000000000000) (19999696982603/20000000000000) (24999242456337/25000000000000) (9999696982603/10000000000000) (31139059251/4000000000000) (194619120343/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/2097152) = (8163/1048576) by norm_num] at h3
  have h4 := trig_dbl (8163/1048576) (24999242456337/25000000000000) (9999696982603/10000000000000) (31139059251/4000000000000) (194619120343/25000000000000) (19998787948503/20000000000000) (2499848493597/2500000000000) (9998787948503/10000000000000) (1249848493597/1250000000000) (311381156831/20000000000000) (1556905784361/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/1048576) = (8163/524288) by norm_num] at h4
  have h5 := trig_dbl (8163/524288) (9998787948503/10000000000000) (1249848493597/1250000000000) (311381156831/20000000000000) (1556905784361/100000000000000) (12496970054891/12500000000000) (99975760444589/100000000000000) (6246970054891/6250000000000) (49975760444589/50000000000000) (389179269789/12500000000000) (311343415881/10000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/524288) = (8163/262144) by norm_num] at h5
  have h6 := trig_dbl (8163/262144) (6246970054891/6250000000000) (49975760444589/50000000000000) (389179269789/12500000000000) (311343415881/10000000000000) (24975766314691/25000000000000) (49951532640299/50000000000000) (12475766314691/12500000000000) (24951532640299/25000000000000) (6223849585551/100000000000000) (1555962396807/25000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/262144) = (8163/131072) by norm_num] at h6
  have h7 := trig_dbl (8163/131072) (12475766314691/12500000000000) (24951532640299/25000000000000) (6223849585551/100000000000000) (1555962396807/25000000000000) (49806318444409/50000000000000) (49806318487993/50000000000000) (24806318444409/25000000000000) (24806318487993/25000000000000) (12423566881139/100000000000000) (12423566889923/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/131072) = (8163/65536) by norm_num] at h7
  have h8 := trig_dbl (8163/65536) (24806318444409/25000000000000) (24806318487993/25000000000000) (12423566881139/100000000000000) (12423566889923/100000000000000) (24614137390617/25000000000000) (98456549908439/100000000000000) (12114137390617/12500000000000) (48456549908439/50000000000000) (4930927300303/20000000000000) (12327318281133/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/65536) = (8163/32768) by norm_num] at h8
  have h9 := trig_dbl (8163/32768) (12114137390617/12500000000000) (48456549908439/50000000000000) (4930927300303/20000000000000) (12327318281133/50000000000000) (23480371954999/25000000000000) (46960744580581/50000000000000) (10980371954999/12500000000000) (21960744580581/25000000000000) (47787144623211/100000000000000) (9557429016431/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/32768) = (8163/16384) by norm_num] at h9
  have h10 := trig_dbl (8163/16384) (10980371954999/12500000000000) (21960744580581/25000000000000) (47787144623211/100000000000000) (9557429016431/20000000000000) (38581941846441/50000000000000) (77163888405363/100000000000000) (13581941846441/25000000000000) (27163888405363/50000000000000) (83955299620829/100000000000000) (335821211963/400000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/16384) = (8163/8192) by norm_num] at h10
  have h11 := trig_dbl (8163/8192) (13581941846441/25000000000000) (27163888405363/50000000000000) (83955299620829/100000000000000) (335821211963/400000000000) (1844691443201/6250000000000) (29515073331961/100000000000000) (-1280308556799/3125000000000) (-20484926668039/50000000000000) (1824441595441/2000000000000) (91222099259167/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8163/8192) = (8163/4096) by norm_num] at h11
  exact h11
theorem cs_3_5_1 : ((-12498224566761/12500000000000) ≤ Real.cos (12937/4096) ∧ Real.cos (12937/4096) ≤ (-24996449006687/25000000000000)) ∧ ((-337081177547/20000000000000) ≤ Real.sin (12937/4096) ∧ Real.sin (12937/4096) ≤ (-842687812449/50000000000000)) := by
  have h0 := trig_base (12937/16777216) (99999970269829/100000000000000) (49999985134917/50000000000000) (38555260651/50000000000000) (77110521307/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12937/16777216) (99999970269829/100000000000000) (49999985134917/50000000000000) (38555260651/50000000000000) (77110521307/100000000000000) (49999970269833/50000000000000) (99999940539677/100000000000000) (24999970269833/25000000000000) (49999940539677/50000000000000) (154220996753/100000000000000) (38555249191/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/16777216) = (12937/8388608) by norm_num] at h1
  have h2 := trig_dbl (12937/8388608) (24999970269833/25000000000000) (49999940539677/50000000000000) (154220996753/100000000000000) (38555249191/25000000000000) (19999952431761/20000000000000) (1999995243177/2000000000000) (9999952431761/10000000000000) (999995243177/1000000000000) (19277601669/6250000000000) (308441626727/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/8388608) = (12937/4194304) by norm_num] at h2
  have h3 := trig_dbl (12937/4194304) (9999952431761/10000000000000) (999995243177/1000000000000) (19277601669/6250000000000) (308441626727/100000000000000) (49999524318741/50000000000000) (99999048637663/100000000000000) (24999524318741/25000000000000) (49999048637663/50000000000000) (308440159501/50000000000000) (12337606381/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/4194304) = (12937/2097152) by norm_num] at h3
  have h4 := trig_dbl (12937/2097152) (24999524318741/25000000000000) (49999048637663/50000000000000) (308440159501/50000000000000) (12337606381/2000000000000) (99996194586131/100000000000000) (12499524323357/12500000000000) (49996194586131/50000000000000) (6249524323357/6250000000000) (1233737162931/100000000000000) (154217145379/12500000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/2097152) = (12937/1048576) by norm_num] at h4
  have h5 := trig_dbl (12937/1048576) (49996194586131/50000000000000) (6249524323357/6250000000000) (1233737162931/100000000000000) (154217145379/12500000000000) (9998477892377/10000000000000) (99984778926671/100000000000000) (4998477892377/5000000000000) (49984778926671/50000000000000) (2467286530641/100000000000000) (7710270409/312500000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/1048576) = (12937/524288) by norm_num] at h5
  have h6 := trig_dbl (12937/524288) (4998477892377/5000000000000) (49984778926671/50000000000000) (2467286530641/100000000000000) (7710270409/312500000000) (49969562481163/50000000000000) (99939124973927/100000000000000) (24969562481163/25000000000000) (49939124973927/50000000000000) (4933070871027/100000000000000) (308316929487/6250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/524288) = (12937/262144) by norm_num] at h6
  have h7 := trig_dbl (12937/262144) (24969562481163/25000000000000) (49939124973927/50000000000000) (4933070871027/100000000000000) (308316929487/6250000000000) (6234790505007/6250000000000) (4987832406323/5000000000000) (3109790505007/3125000000000) (2487832406323/2500000000000) (9854129707049/100000000000000) (9854129710867/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/262144) = (12937/131072) by norm_num] at h7
  have h8 := trig_dbl (12937/131072) (3109790505007/3125000000000) (2487832406323/2500000000000) (9854129707049/100000000000000) (9854129710867/100000000000000) (24757240281681/25000000000000) (19805792262243/20000000000000) (12257240281681/12500000000000) (9805792262243/10000000000000) (2451542319847/12500000000000) (3922467716929/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/131072) = (12937/65536) by norm_num] at h8
  have h9 := trig_dbl (12937/65536) (12257240281681/12500000000000) (9805792262243/10000000000000) (2451542319847/12500000000000) (3922467716929/20000000000000) (12019195145829/12500000000000) (19230712378053/20000000000000) (5769195145829/6250000000000) (9230712378053/10000000000000) (7692580678419/20000000000000) (38462903587561/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/65536) = (12937/32768) by norm_num] at h9
  have h10 := trig_dbl (12937/32768) (5769195145829/6250000000000) (9230712378053/10000000000000) (7692580678419/20000000000000) (38462903587561/100000000000000) (85206048334481/100000000000000) (85206051006341/100000000000000) (35206048334481/50000000000000) (35206051006341/50000000000000) (17751999643533/25000000000000) (8876000006039/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/32768) = (12937/16384) by norm_num] at h10
  have h11 := trig_dbl (12937/16384) (35206048334481/50000000000000) (35206051006341/50000000000000) (17751999643533/25000000000000) (8876000006039/12500000000000) (6197329196649/12500000000000) (12394660274611/25000000000000) (-52670803351/6250000000000) (-105339725389/12500000000000) (3999857647897/4000000000000) (49998225431183/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/16384) = (12937/8192) by norm_num] at h11
  have h12 := trig_dbl (12937/8192) (-52670803351/6250000000000) (-105339725389/12500000000000) (3999857647897/4000000000000) (49998225431183/50000000000000) (1775433239/25000000000000) (3550993313/50000000000000) (-12498224566761/12500000000000) (-24996449006687/25000000000000) (-337081177547/20000000000000) (-842687812449/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12937/8192) = (12937/4096) by norm_num] at h12
  exact h12
theorem rcbox_5_1 : CERT4 2 (47109/1000000) (998789/1000000) (718089101883/1000000000000) (1/2) (5/8) (11/4) (3) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (5/8) (11/4) (3) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (11/4) (3) (8163/4096) (1735303521/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (8163/4096) _ _ _ _ (1735303521/20000000000) cs_2_5_1.1 cs_2_5_1.2 hx2.1 hx2.2
  have t2 := tproj_lb (47109/1000000) (998789/1000000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (10892461/4000000) (23829609/8000000) (806553/1600000) (1281443/2000000) (-739408809913/500000000000) (83221713503/200000000000) (-150289755849/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (11/4) (3) (12937/4096) (1099116811/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (12937/4096) _ _ _ _ (1099116811/8000000000) cs_3_5_1.1 cs_3_5_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (47109/1000000) (998789/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (745390114583/500000000000) (164128280599/100000000000) (-2528001604601/1000000000000) (-2418391527777/1000000000000) (-373308975481/200000000000) (-304714809891/1000000000000) (-156697171109/125000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (3) (577350271/1000000000) (718089101883/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_4_5_2 : ((-658395524799/2000000000000) ≤ Real.cos (61/32) ∧ Real.cos (61/32) ≤ (-16459878076187/50000000000000)) ∧ ((18885218156301/20000000000000) ≤ Real.sin (61/32) ∧ Real.sin (61/32) ≤ (94426108332449/100000000000000)) := by
  have h0 := trig_base (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (49999956681863/50000000000000) (19999982672749/20000000000000) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/65536) = (61/32768) by norm_num] at h1
  have h2 := trig_dbl (61/32768) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) (24999913363801/25000000000000) (99999653455281/100000000000000) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/32768) = (61/16384) by norm_num] at h2
  have h3 := trig_dbl (61/16384) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) (99998613825619/100000000000000) (12499826728241/12500000000000) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/16384) = (61/8192) by norm_num] at h3
  have h4 := trig_dbl (61/8192) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) (19998891075867/20000000000000) (24998613845143/25000000000000) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/8192) = (61/4096) by norm_num] at h4
  have h5 := trig_dbl (61/4096) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) (24994455686763/25000000000000) (99977822752001/100000000000000) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/4096) = (61/2048) by norm_num] at h5
  have h6 := trig_dbl (61/2048) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) (99911310661429/100000000000000) (49955655340609/50000000000000) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/2048) = (61/1024) by norm_num] at h6
  have h7 := trig_dbl (61/1024) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) (99645557277667/100000000000000) (99645557356683/100000000000000) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/1024) = (61/512) by norm_num] at h7
  have h8 := trig_dbl (61/512) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) (24646813574101/25000000000000) (98587254610229/100000000000000) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/512) = (61/256) by norm_num] at h8
  have h9 := trig_dbl (61/256) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) (94428851202537/100000000000000) (94428852422369/100000000000000) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/256) = (61/128) by norm_num] at h9
  have h10 := trig_dbl (61/128) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) (39478456383543/50000000000000) (39478458551373/50000000000000) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/128) = (61/64) by norm_num] at h10
  have h11 := trig_dbl (61/64) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) (1341604475201/4000000000000) (33540121923813/100000000000000) (-658395524799/2000000000000) (-16459878076187/50000000000000) (18885218156301/20000000000000) (94426108332449/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/64) = (61/32) by norm_num] at h11
  exact h11
theorem cs_5_5_2 : ((-49638320547991/50000000000000) ≤ Real.cos (12375/4096) ∧ Real.cos (12375/4096) ≤ (-49638318992249/50000000000000)) ∧ ((12006186418329/100000000000000) ≤ Real.sin (12375/4096) ∧ Real.sin (12375/4096) ≤ (480248527087/4000000000000)) := by
  have h0 := trig_base (12375/16777216) (49999986398379/50000000000000) (49999986398381/50000000000000) (73760741219/100000000000000) (73760741223/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12375/16777216) (49999986398379/50000000000000) (49999986398381/50000000000000) (73760741219/100000000000000) (73760741223/100000000000000) (99999945593523/100000000000000) (24999986398383/25000000000000) (49999945593523/50000000000000) (12499986398383/12500000000000) (147521442307/100000000000000) (36880360579/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/16777216) = (12375/8388608) by norm_num] at h1
  have h2 := trig_dbl (12375/8388608) (49999945593523/50000000000000) (12499986398383/12500000000000) (147521442307/100000000000000) (36880360579/25000000000000) (9999978237421/10000000000000) (99999782374247/100000000000000) (4999978237421/5000000000000) (49999782374247/50000000000000) (295042563569/100000000000000) (73760640897/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/8388608) = (12375/4194304) by norm_num] at h2
  have h3 := trig_dbl (12375/4194304) (4999978237421/5000000000000) (49999782374247/50000000000000) (295042563569/100000000000000) (73760640897/25000000000000) (49999564749367/50000000000000) (99999129498883/100000000000000) (24999564749367/25000000000000) (49999129498883/50000000000000) (590082558783/100000000000000) (295041279411/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/4194304) = (12375/2097152) by norm_num] at h3
  have h4 := trig_dbl (12375/2097152) (24999564749367/25000000000000) (49999129498883/50000000000000) (590082558783/100000000000000) (295041279411/50000000000000) (49998259012623/50000000000000) (99996518025843/100000000000000) (24998259012623/25000000000000) (49996518025843/50000000000000) (1180144570861/100000000000000) (1180144570943/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/2097152) = (12375/1048576) by norm_num] at h4
  have h5 := trig_dbl (12375/1048576) (24998259012623/25000000000000) (49996518025843/50000000000000) (1180144570861/100000000000000) (1180144570943/100000000000000) (99986072585949/100000000000000) (49993036294169/50000000000000) (49986072585949/50000000000000) (24993036294169/25000000000000) (2360124772377/100000000000000) (2360124772571/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/1048576) = (12375/524288) by norm_num] at h5
  have h6 := trig_dbl (12375/524288) (49986072585949/50000000000000) (24993036294169/25000000000000) (2360124772377/100000000000000) (2360124772571/100000000000000) (9994429810271/10000000000000) (12493037264033/12500000000000) (4994429810271/5000000000000) (6243037264033/6250000000000) (4718934727357/100000000000000) (4718934727971/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/524288) = (12375/262144) by norm_num] at h6
  have h7 := trig_dbl (12375/262144) (4994429810271/5000000000000) (6243037264033/6250000000000) (4718934727357/100000000000000) (4718934727971/100000000000000) (49888658259447/50000000000000) (24944329139267/25000000000000) (24888658259447/25000000000000) (12444329139267/12500000000000) (9427355310013/100000000000000) (2356838828261/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/262144) = (12375/131072) by norm_num] at h7
  have h8 := trig_dbl (12375/131072) (24888658259447/25000000000000) (12444329139267/12500000000000) (9427355310013/100000000000000) (2356838828261/25000000000000) (49555624796443/50000000000000) (99111249744903/100000000000000) (24555624796443/25000000000000) (49111249744903/50000000000000) (18770737968103/100000000000000) (9385368994267/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/131072) = (12375/65536) by norm_num] at h8
  have h9 := trig_dbl (12375/65536) (24555624796443/25000000000000) (49111249744903/50000000000000) (18770737968103/100000000000000) (9385368994267/50000000000000) (96476593462989/100000000000000) (385906376241/400000000000) (46476593462989/50000000000000) (185906376241/200000000000) (18437087947883/50000000000000) (18437088025021/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/65536) = (12375/32768) by norm_num] at h9
  have h10 := trig_dbl (12375/32768) (46476593462989/50000000000000) (185906376241/200000000000) (18437087947883/50000000000000) (18437088025021/50000000000000) (43201474798479/50000000000000) (86402951817651/100000000000000) (18201474798479/25000000000000) (36402951817651/50000000000000) (6855144329561/10000000000000) (53555815987/78125000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/32768) = (12375/16384) by norm_num] at h10
  have h11 := trig_dbl (12375/16384) (18201474798479/25000000000000) (36402951817651/50000000000000) (6855144329561/10000000000000) (53555815987/78125000000) (26503494787173/50000000000000) (53006996041529/100000000000000) (1503494787173/25000000000000) (3006996041529/50000000000000) (3119343418861/3125000000000) (99818997193203/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/16384) = (12375/8192) by norm_num] at h11
  have h12 := trig_dbl (12375/8192) (1503494787173/25000000000000) (3006996041529/50000000000000) (3119343418861/3125000000000) (99818997193203/100000000000000) (361679452009/100000000000000) (361681007751/100000000000000) (-49638320547991/50000000000000) (-49638318992249/50000000000000) (12006186418329/100000000000000) (480248527087/4000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/8192) = (12375/4096) by norm_num] at h12
  exact h12
theorem rcbox_5_2 : CERT4 2 (6861/50000) (990439/1000000) (3548501917/62500000000) (5/8) (3/4) (5/2) (3) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (5/8) (3/4) (5/2) (3) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (5/2) (3) (61/32) (693528197/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/32) _ _ _ _ (693528197/4000000000) cs_4_5_2.1 cs_4_5_2.2 hx2.1 hx2.2
  have t2 := tproj_lb (6861/50000) (990439/1000000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (7577/3125) (734253/250000) (2362639/4000000) (6264597/8000000) (-1476082937773/1000000000000) (11383177847/25000000000) (-330939132871/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (5/2) (3) (12375/4096) (2197676109/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (12375/4096) _ _ _ _ (2197676109/8000000000) cs_5_5_2.1 cs_5_5_2.2 hx3.1 hx3.2
  have t3 := tproj_lb (6861/50000) (990439/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (200747095269/125000000000) (30350347/16000000) (-1248247540799/500000000000) (-2320004266927/1000000000000) (-2404270882831/1000000000000) (-61596591943/62500000000) (-852992851793/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (3) (125816971/250000000) (3548501917/62500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_4_5_3 : ((-658395524799/2000000000000) ≤ Real.cos (61/32) ∧ Real.cos (61/32) ≤ (-16459878076187/50000000000000)) ∧ ((18885218156301/20000000000000) ≤ Real.sin (61/32) ∧ Real.sin (61/32) ≤ (94426108332449/100000000000000)) := by
  have h0 := trig_base (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (61/65536) (49999978340927/50000000000000) (99999956681863/100000000000000) (93078599837/100000000000000) (46539299923/50000000000000) (49999956681863/50000000000000) (19999982672749/20000000000000) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/65536) = (61/32768) by norm_num] at h1
  have h2 := trig_dbl (61/32768) (24999956681863/25000000000000) (9999982672749/10000000000000) (93078559517/50000000000000) (186157119053/100000000000000) (24999913363801/25000000000000) (99999653455281/100000000000000) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/32768) = (61/16384) by norm_num] at h2
  have h3 := trig_dbl (61/16384) (12499913363801/12500000000000) (49999653455281/50000000000000) (372313592949/100000000000000) (93078398247/25000000000000) (99998613825619/100000000000000) (12499826728241/12500000000000) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/16384) = (61/8192) by norm_num] at h3
  have h4 := trig_dbl (61/8192) (49998613825619/50000000000000) (6249826728241/6250000000000) (186155506241/25000000000000) (186155506261/25000000000000) (19998891075867/20000000000000) (24998613845143/25000000000000) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/8192) = (61/4096) by norm_num] at h4
  have h5 := trig_dbl (61/4096) (9998891075867/10000000000000) (12498613845143/12500000000000) (1489202762889/100000000000000) (1489202763059/100000000000000) (24994455686763/25000000000000) (99977822752001/100000000000000) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/4096) = (61/2048) by norm_num] at h5
  have h6 := trig_dbl (61/2048) (12494455686763/12500000000000) (49977822752001/50000000000000) (2978075243201/100000000000000) (93064851363/3125000000000) (99911310661429/100000000000000) (49955655340609/50000000000000) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/2048) = (61/1024) by norm_num] at h6
  have h7 := trig_dbl (61/1024) (49911310661429/50000000000000) (24955655340609/25000000000000) (5953508665283/100000000000000) (5953508666703/100000000000000) (99645557277667/100000000000000) (99645557356683/100000000000000) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/1024) = (61/512) by norm_num] at h7
  have h8 := trig_dbl (61/512) (49645557277667/50000000000000) (49645557356683/50000000000000) (11885896820737/100000000000000) (5942948414143/50000000000000) (24646813574101/25000000000000) (98587254610229/100000000000000) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/512) = (61/256) by norm_num] at h8
  have h9 := trig_dbl (61/256) (12146813574101/12500000000000) (48587254610229/50000000000000) (23603278856413/100000000000000) (5900819727243/25000000000000) (94428851202537/100000000000000) (94428852422369/100000000000000) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/256) = (61/128) by norm_num] at h9
  have h10 := trig_dbl (61/128) (44428851202537/50000000000000) (44428852422369/50000000000000) (22936370240509/50000000000000) (45872740879459/100000000000000) (39478456383543/50000000000000) (39478458551373/50000000000000) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/128) = (61/64) by norm_num] at h10
  have h11 := trig_dbl (61/64) (14478456383543/25000000000000) (14478458551373/25000000000000) (81522926443349/100000000000000) (81522929389723/100000000000000) (1341604475201/4000000000000) (33540121923813/100000000000000) (-658395524799/2000000000000) (-16459878076187/50000000000000) (18885218156301/20000000000000) (94426108332449/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(61/64) = (61/32) by norm_num] at h11
  exact h11
theorem cs_5_5_3 : ((-49638320547991/50000000000000) ≤ Real.cos (12375/4096) ∧ Real.cos (12375/4096) ≤ (-49638318992249/50000000000000)) ∧ ((12006186418329/100000000000000) ≤ Real.sin (12375/4096) ∧ Real.sin (12375/4096) ≤ (480248527087/4000000000000)) := by
  have h0 := trig_base (12375/16777216) (49999986398379/50000000000000) (49999986398381/50000000000000) (73760741219/100000000000000) (73760741223/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (12375/16777216) (49999986398379/50000000000000) (49999986398381/50000000000000) (73760741219/100000000000000) (73760741223/100000000000000) (99999945593523/100000000000000) (24999986398383/25000000000000) (49999945593523/50000000000000) (12499986398383/12500000000000) (147521442307/100000000000000) (36880360579/25000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/16777216) = (12375/8388608) by norm_num] at h1
  have h2 := trig_dbl (12375/8388608) (49999945593523/50000000000000) (12499986398383/12500000000000) (147521442307/100000000000000) (36880360579/25000000000000) (9999978237421/10000000000000) (99999782374247/100000000000000) (4999978237421/5000000000000) (49999782374247/50000000000000) (295042563569/100000000000000) (73760640897/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/8388608) = (12375/4194304) by norm_num] at h2
  have h3 := trig_dbl (12375/4194304) (4999978237421/5000000000000) (49999782374247/50000000000000) (295042563569/100000000000000) (73760640897/25000000000000) (49999564749367/50000000000000) (99999129498883/100000000000000) (24999564749367/25000000000000) (49999129498883/50000000000000) (590082558783/100000000000000) (295041279411/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/4194304) = (12375/2097152) by norm_num] at h3
  have h4 := trig_dbl (12375/2097152) (24999564749367/25000000000000) (49999129498883/50000000000000) (590082558783/100000000000000) (295041279411/50000000000000) (49998259012623/50000000000000) (99996518025843/100000000000000) (24998259012623/25000000000000) (49996518025843/50000000000000) (1180144570861/100000000000000) (1180144570943/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/2097152) = (12375/1048576) by norm_num] at h4
  have h5 := trig_dbl (12375/1048576) (24998259012623/25000000000000) (49996518025843/50000000000000) (1180144570861/100000000000000) (1180144570943/100000000000000) (99986072585949/100000000000000) (49993036294169/50000000000000) (49986072585949/50000000000000) (24993036294169/25000000000000) (2360124772377/100000000000000) (2360124772571/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/1048576) = (12375/524288) by norm_num] at h5
  have h6 := trig_dbl (12375/524288) (49986072585949/50000000000000) (24993036294169/25000000000000) (2360124772377/100000000000000) (2360124772571/100000000000000) (9994429810271/10000000000000) (12493037264033/12500000000000) (4994429810271/5000000000000) (6243037264033/6250000000000) (4718934727357/100000000000000) (4718934727971/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/524288) = (12375/262144) by norm_num] at h6
  have h7 := trig_dbl (12375/262144) (4994429810271/5000000000000) (6243037264033/6250000000000) (4718934727357/100000000000000) (4718934727971/100000000000000) (49888658259447/50000000000000) (24944329139267/25000000000000) (24888658259447/25000000000000) (12444329139267/12500000000000) (9427355310013/100000000000000) (2356838828261/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/262144) = (12375/131072) by norm_num] at h7
  have h8 := trig_dbl (12375/131072) (24888658259447/25000000000000) (12444329139267/12500000000000) (9427355310013/100000000000000) (2356838828261/25000000000000) (49555624796443/50000000000000) (99111249744903/100000000000000) (24555624796443/25000000000000) (49111249744903/50000000000000) (18770737968103/100000000000000) (9385368994267/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/131072) = (12375/65536) by norm_num] at h8
  have h9 := trig_dbl (12375/65536) (24555624796443/25000000000000) (49111249744903/50000000000000) (18770737968103/100000000000000) (9385368994267/50000000000000) (96476593462989/100000000000000) (385906376241/400000000000) (46476593462989/50000000000000) (185906376241/200000000000) (18437087947883/50000000000000) (18437088025021/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/65536) = (12375/32768) by norm_num] at h9
  have h10 := trig_dbl (12375/32768) (46476593462989/50000000000000) (185906376241/200000000000) (18437087947883/50000000000000) (18437088025021/50000000000000) (43201474798479/50000000000000) (86402951817651/100000000000000) (18201474798479/25000000000000) (36402951817651/50000000000000) (6855144329561/10000000000000) (53555815987/78125000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/32768) = (12375/16384) by norm_num] at h10
  have h11 := trig_dbl (12375/16384) (18201474798479/25000000000000) (36402951817651/50000000000000) (6855144329561/10000000000000) (53555815987/78125000000) (26503494787173/50000000000000) (53006996041529/100000000000000) (1503494787173/25000000000000) (3006996041529/50000000000000) (3119343418861/3125000000000) (99818997193203/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/16384) = (12375/8192) by norm_num] at h11
  have h12 := trig_dbl (12375/8192) (1503494787173/25000000000000) (3006996041529/50000000000000) (3119343418861/3125000000000) (99818997193203/100000000000000) (361679452009/100000000000000) (361681007751/100000000000000) (-49638320547991/50000000000000) (-49638318992249/50000000000000) (12006186418329/100000000000000) (480248527087/4000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(12375/8192) = (12375/4096) by norm_num] at h12
  exact h12
theorem rcbox_5_3 : CERT4 2 (102167/500000) (489399/500000) (136081474861/1000000000000) (3/4) (1) (5/2) (3) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (3/4) (1) (5/2) (3) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (5/2) (3) (61/32) (693528197/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/32) _ _ _ _ (693528197/4000000000) cs_4_5_3.1 cs_4_5_3.2 hx2.1 hx2.2
  have t2 := tproj_lb (102167/500000) (489399/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (4791823/2000000) (1468197/500000) (102167/200000) (1715403/2000000) (-1475772343449/1000000000000) (78758380343/200000000000) (-40209338839/62500000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (5/2) (3) (12375/4096) (2197676109/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (12375/4096) _ _ _ _ (2197676109/8000000000) cs_5_5_3.1 cs_5_5_3.2 hx3.1 hx3.2
  have t3 := tproj_lb (102167/500000) (489399/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (1792796052083/1000000000000) (2127290847223/1000000000000) (-312993920139/125000000000) (-140044875651/62500000000) (-539257986689/200000000000) (-49424449941/50000000000) (-323296120743/200000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (3) (438691339/1000000000) (136081474861/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_5_1
#print axioms EM.rcbox_5_2
#print axioms EM.rcbox_5_3
