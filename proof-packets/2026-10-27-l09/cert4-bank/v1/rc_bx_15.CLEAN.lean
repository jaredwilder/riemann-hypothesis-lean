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
theorem cs_0_20_0 : ((34054299299783/50000000000000) ≤ Real.cos (29101/4096) ∧ Real.cos (29101/4096) ≤ (34054322355331/50000000000000)) ∧ ((73220283477421/100000000000000) ≤ Real.sin (29101/4096) ∧ Real.sin (29101/4096) ≤ (3661017887683/5000000000000)) := by
  have h0 := trig_base (29101/33554432) (49999981195747/50000000000000) (199999924783/200000000000) (17345545501/20000000000000) (10840965939/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (29101/33554432) (49999981195747/50000000000000) (199999924783/200000000000) (17345545501/20000000000000) (10840965939/12500000000000) (49999962391501/50000000000000) (19999984956603/20000000000000) (24999962391501/25000000000000) (9999984956603/10000000000000) (6938215591/4000000000000) (173455389791/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/33554432) = (29101/16777216) by norm_num] at h1
  have h2 := trig_dbl (29101/16777216) (24999962391501/25000000000000) (9999984956603/10000000000000) (6938215591/4000000000000) (173455389791/100000000000000) (49999849566117/50000000000000) (99999699132287/100000000000000) (24999849566117/25000000000000) (49999699132287/50000000000000) (173455128839/50000000000000) (346910257711/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/16777216) = (29101/8388608) by norm_num] at h2
  have h3 := trig_dbl (29101/8388608) (24999849566117/25000000000000) (49999699132287/50000000000000) (173455128839/50000000000000) (346910257711/100000000000000) (24999699133139/25000000000000) (99998796532769/100000000000000) (12499699133139/12500000000000) (49998796532769/50000000000000) (693816340391/100000000000000) (693816340459/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/8388608) = (29101/4194304) by norm_num] at h3
  have h4 := trig_dbl (29101/4194304) (12499699133139/12500000000000) (49998796532769/50000000000000) (693816340391/100000000000000) (693816340459/100000000000000) (99995186188157/100000000000000) (9999518618901/10000000000000) (49995186188157/50000000000000) (4999518618901/5000000000000) (693799640683/50000000000000) (1387599281509/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/4194304) = (29101/2097152) by norm_num] at h4
  have h5 := trig_dbl (29101/2097152) (49995186188157/50000000000000) (4999518618901/5000000000000) (693799640683/50000000000000) (1387599281509/100000000000000) (99980745679539/100000000000000) (12497593210369/12500000000000) (49980745679539/50000000000000) (6247593210369/6250000000000) (2774931377057/100000000000000) (173433211087/6250000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/2097152) = (29101/1048576) by norm_num] at h5
  have h6 := trig_dbl (29101/1048576) (49980745679539/50000000000000) (6247593210369/6250000000000) (2774931377057/100000000000000) (173433211087/6250000000000) (9992299754731/10000000000000) (99922997560957/100000000000000) (4992299754731/5000000000000) (49922997560957/50000000000000) (2773862788697/50000000000000) (5547725578443/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/1048576) = (29101/524288) by norm_num] at h6
  have h7 := trig_dbl (29101/524288) (4992299754731/5000000000000) (49922997560957/50000000000000) (2773862788697/50000000000000) (5547725578443/100000000000000) (24923056841087/25000000000000) (99692227418853/100000000000000) (12423056841087/12500000000000) (49692227418853/50000000000000) (2215672723147/20000000000000) (11078363620859/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/524288) = (29101/262144) by norm_num] at h7
  have h8 := trig_dbl (29101/262144) (12423056841087/12500000000000) (49692227418853/50000000000000) (2215672723147/20000000000000) (11078363620859/100000000000000) (49386349208601/50000000000000) (98772698633881/100000000000000) (24386349208601/25000000000000) (48772698633881/50000000000000) (275254281809/1250000000000) (22020342579059/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/262144) = (29101/131072) by norm_num] at h8
  have h9 := trig_dbl (29101/131072) (24386349208601/25000000000000) (48772698633881/50000000000000) (275254281809/1250000000000) (22020342579059/100000000000000) (95151044435813/100000000000000) (11893880660157/12500000000000) (45151044435813/50000000000000) (5643880660157/6250000000000) (10739915259771/25000000000000) (42959661296931/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/131072) = (29101/65536) by norm_num] at h9
  have h10 := trig_dbl (29101/65536) (45151044435813/50000000000000) (5643880660157/6250000000000) (10739915259771/25000000000000) (42959661296931/100000000000000) (8154467254579/10000000000000) (40772337799801/50000000000000) (3154467254579/5000000000000) (15772337799801/25000000000000) (3103477703237/4000000000000) (77586944499407/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/65536) = (29101/32768) by norm_num] at h10
  have h11 := trig_dbl (29101/32768) (3154467254579/5000000000000) (15772337799801/25000000000000) (3103477703237/4000000000000) (77586944499407/100000000000000) (9950663660211/25000000000000) (19901331173683/50000000000000) (-2549336339789/12500000000000) (-5098668826317/25000000000000) (97898187901771/100000000000000) (3915927991997/4000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/32768) = (29101/16384) by norm_num] at h11
  have h12 := trig_dbl (29101/16384) (-2549336339789/12500000000000) (-5098668826317/25000000000000) (97898187901771/100000000000000) (3915927991997/4000000000000) (4159427808073/100000000000000) (4159434094957/100000000000000) (-45840572191927/50000000000000) (-45840565905043/50000000000000) (-1996603506799/5000000000000) (-19966017552307/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/16384) = (29101/8192) by norm_num] at h12
  have h13 := trig_dbl (29101/8192) (-45840572191927/50000000000000) (-45840565905043/50000000000000) (-1996603506799/5000000000000) (-19966017552307/50000000000000) (84054299299783/100000000000000) (84054322355331/100000000000000) (34054299299783/50000000000000) (34054322355331/50000000000000) (73220283477421/100000000000000) (3661017887683/5000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(29101/8192) = (29101/4096) by norm_num] at h13
  exact h13
theorem cs_1_20_0 : ((13103547293143/50000000000000) ≤ Real.cos (11531/1024) ∧ Real.cos (11531/1024) ≤ (13103600977387/50000000000000)) ∧ ((-48252457148959/50000000000000) ≤ Real.sin (11531/1024) ∧ Real.sin (11531/1024) ≤ (-9650477532767/10000000000000)) := by
  have h0 := trig_base (11531/16777216) (49999988190427/50000000000000) (49999988190429/50000000000000) (34365055239/50000000000000) (68730110481/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11531/16777216) (49999988190427/50000000000000) (49999988190429/50000000000000) (34365055239/50000000000000) (68730110481/100000000000000) (99999952761713/100000000000000) (49999976380861/50000000000000) (49999952761713/50000000000000) (24999976380861/25000000000000) (137460188489/100000000000000) (8591261781/6250000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/16777216) = (11531/8388608) by norm_num] at h1
  have h2 := trig_dbl (11531/8388608) (49999952761713/50000000000000) (24999976380861/25000000000000) (137460188489/100000000000000) (8591261781/6250000000000) (99999811046941/100000000000000) (49999905523489/50000000000000) (49999811046941/50000000000000) (24999905523489/25000000000000) (137460058621/50000000000000) (274920117257/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/8388608) = (11531/4194304) by norm_num] at h2
  have h3 := trig_dbl (11531/4194304) (49999811046941/50000000000000) (24999905523489/25000000000000) (137460058621/50000000000000) (274920117257/100000000000000) (12499905523649/12500000000000) (99999244189341/100000000000000) (6249905523649/6250000000000) (49999244189341/50000000000000) (137459539151/25000000000000) (109967631327/20000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/4194304) = (11531/2097152) by norm_num] at h3
  have h4 := trig_dbl (11531/2097152) (6249905523649/6250000000000) (49999244189341/50000000000000) (137459539151/25000000000000) (109967631327/20000000000000) (99996976779617/100000000000000) (49998488390107/50000000000000) (49996976779617/50000000000000) (24998488390107/25000000000000) (1099659690263/100000000000000) (1099659690329/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/2097152) = (11531/1048576) by norm_num] at h4
  have h5 := trig_dbl (11531/1048576) (49996976779617/50000000000000) (24998488390107/25000000000000) (1099659690263/100000000000000) (1099659690329/100000000000000) (49993953742031/50000000000000) (99987907486451/100000000000000) (24993953742031/25000000000000) (49987907486451/50000000000000) (1099593199991/50000000000000) (2199186400141/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/1048576) = (11531/524288) by norm_num] at h5
  have h6 := trig_dbl (11531/524288) (24993953742031/25000000000000) (49987907486451/50000000000000) (1099593199991/50000000000000) (2199186400141/100000000000000) (19990327157081/20000000000000) (1249395447437/1250000000000) (9990327157081/10000000000000) (624395447437/625000000000) (43973090521/1000000000000) (4397309052629/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/524288) = (11531/262144) by norm_num] at h6
  have h7 := trig_dbl (11531/262144) (9990327157081/10000000000000) (624395447437/625000000000) (43973090521/1000000000000) (4397309052629/100000000000000) (9980663670551/10000000000000) (49903318371847/50000000000000) (4980663670551/5000000000000) (24903318371847/25000000000000) (4393055604127/50000000000000) (8786111210993/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/262144) = (11531/131072) by norm_num] at h7
  have h8 := trig_dbl (11531/131072) (4980663670551/5000000000000) (24903318371847/25000000000000) (4393055604127/50000000000000) (8786111210993/100000000000000) (49614021198293/50000000000000) (24807010637183/25000000000000) (24614021198293/25000000000000) (12307010637183/12500000000000) (4376066490037/25000000000000) (8752132989513/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/131072) = (11531/65536) by norm_num] at h8
  have h9 := trig_dbl (11531/65536) (24614021198293/25000000000000) (12307010637183/12500000000000) (4376066490037/25000000000000) (8752132989513/50000000000000) (48468003164001/50000000000000) (96936006927191/100000000000000) (23468003164001/25000000000000) (46936006927191/50000000000000) (34468029872291/100000000000000) (34468030015993/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/65536) = (11531/32768) by norm_num] at h9
  have h10 := trig_dbl (11531/32768) (23468003164001/25000000000000) (46936006927191/50000000000000) (34468029872291/100000000000000) (34468030015993/100000000000000) (88119547600889/100000000000000) (88119549850773/100000000000000) (38119547600889/50000000000000) (38119549850773/50000000000000) (4044479170499/6250000000000) (64711667823891/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/32768) = (11531/16384) by norm_num] at h10
  have h11 := trig_dbl (11531/16384) (38119547600889/50000000000000) (38119549850773/50000000000000) (4044479170499/6250000000000) (64711667823891/100000000000000) (58123996371857/100000000000000) (58124003233023/100000000000000) (8123996371857/50000000000000) (8124003233023/50000000000000) (9867117840681/10000000000000) (4933559295079/5000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/16384) = (11531/8192) by norm_num] at h11
  have h12 := trig_dbl (11531/8192) (8123996371857/50000000000000) (8124003233023/50000000000000) (9867117840681/10000000000000) (4933559295079/5000000000000) (2639972681997/100000000000000) (2639977141207/100000000000000) (-47360027318003/50000000000000) (-47360022858793/50000000000000) (32064171815351/100000000000000) (16032100665413/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/8192) = (11531/4096) by norm_num] at h12
  have h13 := trig_dbl (11531/4096) (-47360027318003/50000000000000) (-47360022858793/50000000000000) (32064171815351/100000000000000) (16032100665413/50000000000000) (17943774121483/20000000000000) (1121486093781/1250000000000) (7943774121483/10000000000000) (496486093781/625000000000) (-12148491607663/20000000000000) (-60742396404931/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/4096) = (11531/2048) by norm_num] at h13
  have h14 := trig_dbl (11531/2048) (7943774121483/10000000000000) (496486093781/625000000000) (-12148491607663/20000000000000) (-60742396404931/100000000000000) (63103547293143/100000000000000) (63103600977387/100000000000000) (13103547293143/50000000000000) (13103600977387/50000000000000) (-48252457148959/50000000000000) (-9650477532767/10000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11531/2048) = (11531/1024) by norm_num] at h14
  exact h14
theorem rcbox_20_0 : CERT4 2 (123309/1000000) (992267/1000000) (5976479974079/500000000000) (1/2) (1) (10) (21/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (10) (21/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (10) (21/2) (29101/4096) (6932362811/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (29101/4096) _ _ _ _ (6932362811/40000000000) cs_0_20_0.1 cs_0_20_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (123309/1000000) (992267/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (19722031/2000000) (20837607/2000000) (123309/100000) (895439/500000) (5007196036463/1000000000000) (344583156033/500000000000) (356022646071/125000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (10) (21/2) (11531/1024) (274686847/1000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (11531/1024) _ _ _ _ (274686847/1000000000) cs_1_20_0.1 cs_1_20_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (123309/1000000) (992267/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (39375557/8000000) (2763107479167/500000000000) (198020611111/500000000000) (250077888889/250000000000) (-69718181577/1000000000000) (-248024447323/200000000000) (-75623672041/100000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (21/2) (577350271/1000000000) (5976479974079/500000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_21_0 : ((19588979031397/50000000000000) ≤ Real.cos (30521/4096) ∧ Real.cos (30521/4096) ≤ (9794507468201/25000000000000)) ∧ ((92005843347019/100000000000000) ≤ Real.sin (30521/4096) ∧ Real.sin (30521/4096) ≤ (23001485459387/25000000000000)) := by
  have h0 := trig_base (30521/33554432) (9999995863169/10000000000000) (49999979315849/50000000000000) (90959655613/100000000000000) (90959655621/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (30521/33554432) (9999995863169/10000000000000) (49999979315849/50000000000000) (90959655613/100000000000000) (90959655621/100000000000000) (99999917263397/100000000000000) (49999958631707/50000000000000) (49999917263397/50000000000000) (24999958631707/25000000000000) (181919235969/100000000000000) (90959617993/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/33554432) = (30521/16777216) by norm_num] at h1
  have h2 := trig_dbl (30521/16777216) (49999917263397/50000000000000) (24999958631707/25000000000000) (181919235969/100000000000000) (90959617993/50000000000000) (99999669053861/100000000000000) (9999966905393/10000000000000) (49999669053861/50000000000000) (4999966905393/5000000000000) (181918934941/50000000000000) (363837869917/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/16777216) = (30521/8388608) by norm_num] at h2
  have h3 := trig_dbl (30521/8388608) (49999669053861/50000000000000) (4999966905393/5000000000000) (181918934941/50000000000000) (363837869917/100000000000000) (3999947048793/4000000000000) (49999338110051/50000000000000) (1999947048793/2000000000000) (24999338110051/25000000000000) (363835461667/50000000000000) (363835461703/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/8388608) = (30521/4194304) by norm_num] at h3
  have h4 := trig_dbl (30521/4194304) (1999947048793/2000000000000) (24999338110051/25000000000000) (363835461667/50000000000000) (363835461703/50000000000000) (19998940989879/20000000000000) (12499338118813/12500000000000) (9998940989879/10000000000000) (6249338118813/6250000000000) (727651657807/50000000000000) (1455303315767/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/4194304) = (30521/2097152) by norm_num] at h4
  have h5 := trig_dbl (30521/2097152) (9998940989879/10000000000000) (6249338118813/6250000000000) (727651657807/50000000000000) (1455303315767/100000000000000) (49989410459541/50000000000000) (49989410461759/50000000000000) (24989410459541/25000000000000) (24989410461759/25000000000000) (2910298395039/100000000000000) (2910298395411/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/2097152) = (30521/1048576) by norm_num] at h5
  have h6 := trig_dbl (30521/1048576) (24989410459541/25000000000000) (24989410461759/25000000000000) (2910298395039/100000000000000) (2910298395411/100000000000000) (49957650809233/50000000000000) (24978825409051/25000000000000) (24957650809233/25000000000000) (12478825409051/12500000000000) (5818131292269/100000000000000) (581813129353/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/1048576) = (30521/524288) by norm_num] at h6
  have h7 := trig_dbl (30521/524288) (24957650809233/25000000000000) (12478825409051/12500000000000) (5818131292269/100000000000000) (581813129353/10000000000000) (99661493426497/100000000000000) (9966149349733/10000000000000) (49661493426497/50000000000000) (4966149349733/5000000000000) (11616551132377/100000000000000) (726034446189/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/524288) = (30521/262144) by norm_num] at h7
  have h8 := trig_dbl (30521/262144) (49661493426497/50000000000000) (4966149349733/5000000000000) (11616551132377/100000000000000) (726034446189/6250000000000) (49325278587/50000000000) (49325278727707/50000000000000) (24325278587/25000000000) (24325278727707/25000000000000) (5768952776991/25000000000000) (11537905577041/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/262144) = (30521/131072) by norm_num] at h8
  have h9 := trig_dbl (30521/131072) (24325278587/25000000000) (24325278727707/25000000000000) (5768952776991/25000000000000) (11537905577041/50000000000000) (757400548269/800000000000) (47337534814451/50000000000000) (357400548269/400000000000) (22337534814451/25000000000000) (44906042705777/100000000000000) (22453021527639/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/131072) = (30521/65536) by norm_num] at h9
  have h10 := trig_dbl (30521/65536) (357400548269/400000000000) (22337534814451/25000000000000) (44906042705777/100000000000000) (22453021527639/50000000000000) (79834469939363/100000000000000) (7983447385389/10000000000000) (29834469939363/50000000000000) (2983447385389/5000000000000) (80247221418179/100000000000000) (80247224010121/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/65536) = (30521/32768) by norm_num] at h10
  have h11 := trig_dbl (30521/32768) (29834469939363/50000000000000) (2983447385389/5000000000000) (80247221418179/100000000000000) (80247224010121/100000000000000) (3560382386251/10000000000000) (17801916602769/50000000000000) (-1439617613749/5000000000000) (-7198083397231/25000000000000) (47882666302361/50000000000000) (95765348263089/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/32768) = (30521/16384) by norm_num] at h11
  have h12 := trig_dbl (30521/16384) (-1439617613749/5000000000000) (-7198083397231/25000000000000) (47882666302361/50000000000000) (95765348263089/100000000000000) (4144992367479/50000000000000) (4144997747633/50000000000000) (-20855007632521/25000000000000) (-20855002252367/25000000000000) (-55146192858541/100000000000000) (-13786537013047/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/16384) = (30521/8192) by norm_num] at h12
  have h13 := trig_dbl (30521/8192) (-20855007632521/25000000000000) (-20855002252367/25000000000000) (-55146192858541/100000000000000) (-13786537013047/25000000000000) (69588979031397/100000000000000) (34794507468201/50000000000000) (19588979031397/50000000000000) (9794507468201/25000000000000) (92005843347019/100000000000000) (23001485459387/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(30521/8192) = (30521/4096) by norm_num] at h13
  exact h13
theorem cs_1_21_0 : ((36368583101511/50000000000000) ≤ Real.cos (24187/2048) ∧ Real.cos (24187/2048) ≤ (9092154874421/12500000000000)) ∧ ((-13724878550029/20000000000000) ≤ Real.sin (24187/2048) ∧ Real.sin (24187/2048) ≤ (-68624273543231/100000000000000)) := by
  have h0 := trig_base (24187/33554432) (24999993505073/25000000000000) (12499996752537/12500000000000) (14416574183/20000000000000) (72082870919/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (24187/33554432) (24999993505073/25000000000000) (12499996752537/12500000000000) (14416574183/20000000000000) (72082870919/100000000000000) (9999994804059/10000000000000) (99999948040599/100000000000000) (4999994804059/5000000000000) (49999948040599/50000000000000) (18020713047/12500000000000) (28833140877/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/33554432) = (24187/16777216) by norm_num] at h1
  have h2 := trig_dbl (24187/16777216) (4999994804059/5000000000000) (49999948040599/50000000000000) (18020713047/12500000000000) (28833140877/20000000000000) (99999792162467/100000000000000) (12499974020313/12500000000000) (49999792162467/50000000000000) (6249974020313/6250000000000) (288331109121/100000000000000) (14416555457/5000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/16777216) = (24187/8388608) by norm_num] at h2
  have h3 := trig_dbl (24187/8388608) (49999792162467/50000000000000) (6249974020313/6250000000000) (288331109121/100000000000000) (14416555457/5000000000000) (19999833730319/20000000000000) (3124974020367/3125000000000) (9999833730319/10000000000000) (1562474020367/1562500000000) (1441649553/250000000000) (14416495531/2500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/8388608) = (24187/4194304) by norm_num] at h3
  have h4 := trig_dbl (24187/4194304) (9999833730319/10000000000000) (1562474020367/1562500000000) (1441649553/250000000000) (14416495531/2500000000000) (3999866985361/4000000000000) (49998337317311/50000000000000) (1999866985361/2000000000000) (24998337317311/25000000000000) (1153300466191/100000000000000) (46132018651/4000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/4194304) = (24187/2097152) by norm_num] at h4
  have h5 := trig_dbl (24187/2097152) (1999866985361/2000000000000) (24998337317311/25000000000000) (1153300466191/100000000000000) (46132018651/4000000000000) (49993349489211/50000000000000) (99986698980811/100000000000000) (24993349489211/25000000000000) (49986698980811/50000000000000) (288305940817/12500000000000) (2306447526733/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/2097152) = (24187/1048576) by norm_num] at h5
  have h6 := trig_dbl (24187/1048576) (24993349489211/25000000000000) (49986698980811/50000000000000) (288305940817/12500000000000) (2306447526733/100000000000000) (799574423923/800000000000) (99946802999929/100000000000000) (399574423923/400000000000) (49946802999929/50000000000000) (4611667928739/100000000000000) (2305833964677/50000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/1048576) = (24187/524288) by norm_num] at h6
  have h7 := trig_dbl (24187/524288) (399574423923/400000000000) (49946802999929/50000000000000) (4611667928739/100000000000000) (2305833964677/50000000000000) (99787325158373/100000000000000) (99787325196549/100000000000000) (49787325158373/50000000000000) (49787325196549/50000000000000) (36854091119/400000000000) (4606761391371/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/524288) = (24187/262144) by norm_num] at h7
  have h8 := trig_dbl (24187/262144) (49787325158373/50000000000000) (49787325196549/50000000000000) (36854091119/400000000000) (4606761391371/50000000000000) (49575554928511/50000000000000) (99151110009077/100000000000000) (24575554928511/25000000000000) (49151110009077/50000000000000) (18348666179579/100000000000000) (2293583274951/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/262144) = (24187/131072) by norm_num] at h8
  have h9 := trig_dbl (24187/131072) (24575554928511/25000000000000) (49151110009077/50000000000000) (18348666179579/100000000000000) (2293583274951/12500000000000) (96633264007081/100000000000000) (6039579037811/6250000000000) (46633264007081/50000000000000) (2914579037811/3125000000000) (9018573071223/25000000000000) (36074292435871/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/131072) = (24187/65536) by norm_num] at h9
  have h10 := trig_dbl (24187/65536) (46633264007081/50000000000000) (2914579037811/3125000000000) (9018573071223/25000000000000) (36074292435871/100000000000000) (21746613119541/25000000000000) (86986454708709/100000000000000) (9246613119541/12500000000000) (36986454708709/50000000000000) (33645239919799/50000000000000) (67290480983971/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/65536) = (24187/32768) by norm_num] at h10
  have h11 := trig_dbl (24187/32768) (9246613119541/12500000000000) (36986454708709/50000000000000) (33645239919799/50000000000000) (67290480983971/100000000000000) (54719906676779/100000000000000) (6839989159597/12500000000000) (4719906676779/50000000000000) (589989159597/6250000000000) (19910689078561/20000000000000) (24888363272409/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/32768) = (24187/16384) by norm_num] at h11
  have h12 := trig_dbl (24187/16384) (4719906676779/50000000000000) (589989159597/6250000000000) (19910689078561/20000000000000) (24888363272409/25000000000000) (1782201523/200000000000) (222775813403/25000000000000) (-98217798477/100000000000) (-12277224186597/12500000000000) (9397659432117/50000000000000) (18795346599467/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/16384) = (24187/8192) by norm_num] at h12
  have h13 := trig_dbl (24187/8192) (-98217798477/100000000000) (-12277224186597/12500000000000) (9397659432117/50000000000000) (18795346599467/100000000000000) (19293469917179/20000000000000) (48233679688343/50000000000000) (9293469917179/10000000000000) (23233679688343/25000000000000) (-36920751292237/100000000000000) (-9230173734191/25000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/8192) = (24187/4096) by norm_num] at h13
  have h14 := trig_dbl (24187/4096) (9293469917179/10000000000000) (23233679688343/25000000000000) (-36920751292237/100000000000000) (-9230173734191/25000000000000) (86368583101511/100000000000000) (21592154874421/25000000000000) (36368583101511/50000000000000) (9092154874421/12500000000000) (-13724878550029/20000000000000) (-68624273543231/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(24187/4096) = (24187/2048) by norm_num] at h14
  exact h14
theorem rcbox_21_0 : CERT4 2 (244811/1000000) (969467/1000000) (2442597159807/200000000000) (1/2) (1) (21/2) (11) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (21/2) (11) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (21/2) (11) (30521/4096) (6934824899/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (30521/4096) _ _ _ _ (6934824899/40000000000) cs_0_21_0.1 cs_0_21_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (244811/1000000) (969467/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (5028499/500000) (10664137/1000000) (5141031/2000000) (6355309/2000000) (1098269227663/500000000000) (119960786989/62500000000) (2057955519459/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (21/2) (11) (24187/2048) (1098706341/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (24187/2048) _ _ _ _ (1098706341/4000000000) cs_1_21_0.1 cs_1_21_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (244811/1000000) (969467/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (1234598737847/250000000000) (2806496920139/500000000000) (21533591/16000000) (2020448326389/1000000000000) (2235587081689/1000000000000) (-970745120891/500000000000) (12254034947/125000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (11) (577350271/1000000000) (2442597159807/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_22_0 : ((1402497785919/25000000000000) ≤ Real.cos (7985/1024) ∧ Real.cos (7985/1024) ≤ (2805037066913/50000000000000)) ∧ ((49921227489061/50000000000000) ≤ Real.sin (7985/1024) ∧ Real.sin (7985/1024) ≤ (3993702610481/4000000000000)) := by
  have h0 := trig_base (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (7985/8388608) (99999954695631/100000000000000) (2499998867391/2500000000000) (95188603327/100000000000000) (11898575417/12500000000000) (49999954695641/50000000000000) (99999909391301/100000000000000) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8388608) = (7985/4194304) by norm_num] at h1
  have h2 := trig_dbl (7985/4194304) (24999954695641/25000000000000) (49999909391301/50000000000000) (47594280101/25000000000000) (190377120423/100000000000000) (6249977347841/6250000000000) (99999637565533/100000000000000) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/4194304) = (7985/2097152) by norm_num] at h2
  have h3 := trig_dbl (7985/2097152) (3124977347841/3125000000000) (49999637565533/50000000000000) (190376775407/50000000000000) (190376775427/50000000000000) (49999275133539/50000000000000) (99998550267387/100000000000000) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/2097152) = (7985/1048576) by norm_num] at h3
  have h4 := trig_dbl (7985/1048576) (24999275133539/25000000000000) (49998550267387/50000000000000) (380750790849/50000000000000) (38075079089/5000000000000) (99994201152381/100000000000000) (99994201153617/100000000000000) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/1048576) = (7985/524288) by norm_num] at h4
  have h5 := trig_dbl (7985/524288) (49994201152381/50000000000000) (49994201153617/50000000000000) (1522959004439/100000000000000) (1522959004613/100000000000000) (99976805954589/100000000000000) (99976805959533/100000000000000) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/524288) = (7985/262144) by norm_num] at h5
  have h6 := trig_dbl (7985/262144) (49976805954589/50000000000000) (49976805959533/50000000000000) (304556475259/10000000000000) (1522782376507/50000000000000) (19981449067381/20000000000000) (99907245356673/100000000000000) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/262144) = (7985/131072) by norm_num] at h6
  have h7 := trig_dbl (7985/131072) (9981449067381/10000000000000) (49907245356673/50000000000000) (6088303946493/100000000000000) (6088303947943/100000000000000) (99629325484721/100000000000000) (99629325563647/100000000000000) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/131072) = (7985/65536) by norm_num] at h7
  have h8 := trig_dbl (7985/65536) (49629325484721/50000000000000) (49629325563647/50000000000000) (1215401914973/10000000000000) (37981309867/312500000000) (19704559584547/20000000000000) (98522798236099/100000000000000) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/65536) = (7985/32768) by norm_num] at h8
  have h9 := trig_dbl (7985/32768) (9704559584547/10000000000000) (48522798236099/50000000000000) (24127830893179/100000000000000) (3015978868357/12500000000000) (94178476730023/100000000000000) (94178477946447/100000000000000) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/32768) = (7985/16384) by norm_num] at h9
  have h10 := trig_dbl (7985/16384) (44178476730023/50000000000000) (44178477946447/50000000000000) (9365998901949/20000000000000) (1170749872909/2500000000000) (78069512247407/100000000000000) (78069516546589/100000000000000) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/16384) = (7985/8192) by norm_num] at h10
  have h11 := trig_dbl (7985/8192) (28069512247407/50000000000000) (28069516546589/50000000000000) (41377556454317/50000000000000) (41377557952893/50000000000000) (31515900712293/100000000000000) (3151591036637/10000000000000) (-18484099287707/50000000000000) (-1848408963363/5000000000000) (46457913106489/50000000000000) (18583168761859/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/8192) = (7985/4096) by norm_num] at h11
  have h12 := trig_dbl (7985/4096) (-18484099287707/50000000000000) (-1848408963363/5000000000000) (46457913106489/50000000000000) (18583168761859/20000000000000) (6833231391681/50000000000000) (13666477059113/100000000000000) (-18166768608319/25000000000000) (-36333522940887/50000000000000) (-17174656823721/25000000000000) (-34349289202069/50000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/4096) = (7985/2048) by norm_num] at h12
  have h13 := trig_dbl (7985/2048) (-18166768608319/25000000000000) (-36333522940887/50000000000000) (-17174656823721/25000000000000) (-34349289202069/50000000000000) (26402497785919/50000000000000) (52805037066913/100000000000000) (1402497785919/25000000000000) (2805037066913/50000000000000) (49921227489061/50000000000000) (3993702610481/4000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(7985/2048) = (7985/1024) by norm_num] at h13
  exact h13
theorem cs_1_22_0 : ((4893263765193/5000000000000) ≤ Real.cos (791/64) ∧ Real.cos (791/64) ≤ (12233162016179/12500000000000)) ∧ ((-20552079183969/100000000000000) ≤ Real.sin (791/64) ∧ Real.sin (791/64) ≤ (-10275987813761/50000000000000)) := by
  have h0 := trig_base (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (791/1048576) (2499999288683/2500000000000) (24999992886831/25000000000000) (75435631271/100000000000000) (3017425251/4000000000000) (12499992886831/12500000000000) (99999943094657/100000000000000) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1048576) = (791/524288) by norm_num] at h1
  have h2 := trig_dbl (791/524288) (6249992886831/6250000000000) (49999943094657/50000000000000) (30174243923/20000000000000) (18858902453/12500000000000) (99999772378721/100000000000000) (49999886189379/50000000000000) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/524288) = (791/262144) by norm_num] at h2
  have h3 := trig_dbl (791/262144) (49999772378721/50000000000000) (24999886189379/25000000000000) (150871047907/50000000000000) (301742095833/100000000000000) (24999772379239/25000000000000) (19999817903421/20000000000000) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/262144) = (791/131072) by norm_num] at h3
  have h4 := trig_dbl (791/131072) (12499772379239/12500000000000) (9999817903421/10000000000000) (603481444311/100000000000000) (12069628887/2000000000000) (99996358100983/100000000000000) (4999817905079/5000000000000) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/131072) = (791/65536) by norm_num] at h4
  have h5 := trig_dbl (791/65536) (49996358100983/50000000000000) (2499817905079/2500000000000) (1206940910237/100000000000000) (1206940910319/100000000000000) (99985432934469/100000000000000) (99985432936857/100000000000000) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/65536) = (791/32768) by norm_num] at h5
  have h6 := trig_dbl (791/32768) (49985432934469/50000000000000) (49985432936857/50000000000000) (2413705998197/100000000000000) (2413705998391/100000000000000) (99941740225851/100000000000000) (49970870117701/50000000000000) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/32768) = (791/16384) by norm_num] at h6
  have h7 := trig_dbl (791/16384) (49941740225851/50000000000000) (24970870117701/25000000000000) (301625348241/6250000000000) (193040222899/4000000000000) (19953419334291/20000000000000) (19953419341923/20000000000000) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/16384) = (791/8192) by norm_num] at h7
  have h8 := trig_dbl (791/8192) (9953419334291/10000000000000) (9953419341923/10000000000000) (385630586557/4000000000000) (4820382333503/50000000000000) (99070556444237/100000000000000) (99070556596167/100000000000000) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/8192) = (791/4096) by norm_num] at h8
  have h9 := trig_dbl (791/4096) (49070556444237/50000000000000) (49070556596167/50000000000000) (4797928670163/25000000000000) (9595857350751/50000000000000) (96316780389881/100000000000000) (48158390493153/50000000000000) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/4096) = (791/2048) by norm_num] at h9
  have h10 := trig_dbl (791/2048) (46316780389881/50000000000000) (23158390493153/25000000000000) (7533984947989/20000000000000) (18834962448751/50000000000000) (42904882913689/50000000000000) (42904884018669/50000000000000) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/2048) = (791/1024) by norm_num] at h10
  have h11 := trig_dbl (791/1024) (17904882913689/25000000000000) (17904884018669/25000000000000) (13957997051867/20000000000000) (8723748306241/12500000000000) (10258714628893/20000000000000) (51293579475519/100000000000000) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/1024) = (791/512) by norm_num] at h11
  have h12 := trig_dbl (791/512) (258714628893/10000000000000) (1293579475519/50000000000000) (99966521169317/100000000000000) (24991632261009/25000000000000) (66933259203/100000000000000) (3346695719/5000000000000) (-49933066740797/50000000000000) (-2496653304281/2500000000000) (646570035651/12500000000000) (517258600841/10000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/512) = (791/256) by norm_num] at h12
  have h13 := trig_dbl (791/256) (-49933066740797/50000000000000) (-2496653304281/2500000000000) (646570035651/12500000000000) (517258600841/10000000000000) (19946488709687/20000000000000) (24933111541409/25000000000000) (9946488709687/10000000000000) (12433111541409/12500000000000) (-5165661647609/50000000000000) (-82650174257/800000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/256) = (791/128) by norm_num] at h13
  have h14 := trig_dbl (791/128) (9946488709687/10000000000000) (12433111541409/12500000000000) (-5165661647609/50000000000000) (-82650174257/800000000000) (9893263765193/10000000000000) (24733162016179/25000000000000) (4893263765193/5000000000000) (12233162016179/12500000000000) (-20552079183969/100000000000000) (-10275987813761/50000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(791/128) = (791/64) by norm_num] at h14
  exact h14
theorem rcbox_22_0 : CERT4 2 (368139/1000000) (929663/1000000) (11709462846303/1000000000000) (1/2) (1) (11) (23/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (11) (23/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (11) (23/2) (7985/1024) (1733410167/10000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (7985/1024) _ _ _ _ (1733410167/10000000000) cs_0_22_0.1 cs_0_22_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (368139/1000000) (929663/1000000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (20084447/2000000) (21382249/2000000) (4049529/1000000) (469843/100000) (-1253439252887/1000000000000) (1670599847317/500000000000) (208776043757/200000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (11) (23/2) (791/64) (549332647/2000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (791/64) _ _ _ _ (549332647/2000000000) cs_1_22_0.1 cs_1_22_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (368139/1000000) (929663/1000000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (4770572708333/1000000000000) (5509598847223/1000000000000) (295059517361/125000000000) (1549751138889/500000000000) (3358418447793/1000000000000) (-372085264439/250000000000) (311679563759/500000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (1) (23/2) (577350271/1000000000) (11709462846303/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_20_0
#print axioms EM.rcbox_21_0
#print axioms EM.rcbox_22_0
