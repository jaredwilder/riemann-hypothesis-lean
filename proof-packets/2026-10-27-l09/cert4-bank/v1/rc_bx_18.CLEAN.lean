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
theorem cs_0_26_0 : ((-11612368946353/12500000000000) ≤ Real.cos (37051/4096) ∧ Real.cos (37051/4096) ≤ (-23224730575847/25000000000000)) ∧ ((18505296468333/50000000000000) ≤ Real.sin (37051/4096) ∧ Real.sin (37051/4096) ≤ (925267183639/2500000000000)) := by
  have h0 := trig_base (37051/67108864) (99999984759117/100000000000000) (99999984759119/100000000000000) (55210289533/100000000000000) (11042057907/20000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (37051/67108864) (99999984759117/100000000000000) (99999984759119/100000000000000) (55210289533/100000000000000) (11042057907/20000000000000) (24999992379559/25000000000000) (99999969518241/100000000000000) (12499992379559/12500000000000) (49999969518241/50000000000000) (27605140559/25000000000000) (110420562241/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/67108864) = (37051/33554432) by norm_num] at h1
  have h2 := trig_dbl (37051/33554432) (12499992379559/12500000000000) (49999969518241/50000000000000) (27605140559/25000000000000) (110420562241/100000000000000) (99999878072981/100000000000000) (49999939036501/50000000000000) (49999878072981/50000000000000) (24999939036501/25000000000000) (220840989839/100000000000000) (4416819797/2000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/33554432) = (37051/16777216) by norm_num] at h2
  have h3 := trig_dbl (37051/16777216) (49999878072981/50000000000000) (24999939036501/25000000000000) (220840989839/100000000000000) (4416819797/2000000000000) (49999756146259/50000000000000) (99999512292603/100000000000000) (24999756146259/25000000000000) (49999512292603/50000000000000) (220840451309/50000000000000) (441680902641/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/16777216) = (37051/8388608) by norm_num] at h3
  have h4 := trig_dbl (37051/8388608) (24999756146259/25000000000000) (49999512292603/50000000000000) (220840451309/50000000000000) (441680902641/100000000000000) (49999024589793/50000000000000) (99998049179927/100000000000000) (24999024589793/25000000000000) (49998049179927/50000000000000) (110419148599/12500000000000) (883353188841/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/8388608) = (37051/4194304) by norm_num] at h4
  have h5 := trig_dbl (37051/4194304) (24999024589793/25000000000000) (49998049179927/50000000000000) (110419148599/12500000000000) (883353188841/100000000000000) (24998049217643/25000000000000) (390594519031/390625000000) (12498049217643/12500000000000) (195282019031/195312500000) (883318723523/50000000000000) (1766637447157/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/4194304) = (37051/2097152) by norm_num] at h5
  have h6 := trig_dbl (37051/2097152) (12498049217643/12500000000000) (195282019031/195312500000) (883318723523/50000000000000) (1766637447157/100000000000000) (99968789917841/100000000000000) (99968789923297/100000000000000) (49968789917841/50000000000000) (49968789923297/50000000000000) (706544696413/20000000000000) (706544696477/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/2097152) = (37051/1048576) by norm_num] at h6
  have h7 := trig_dbl (37051/1048576) (49968789917841/50000000000000) (49968789923297/50000000000000) (706544696413/20000000000000) (706544696477/20000000000000) (99875198634133/100000000000000) (12484399831993/12500000000000) (49875198634133/50000000000000) (6234399831993/6250000000000) (282441468021/4000000000000) (441314793871/6250000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/1048576) = (37051/524288) by norm_num] at h7
  have h8 := trig_dbl (37051/524288) (49875198634133/50000000000000) (6234399831993/6250000000000) (282441468021/4000000000000) (441314793871/6250000000000) (12437677193971/12500000000000) (24875354409699/25000000000000) (6187677193971/6250000000000) (12375354409699/12500000000000) (14086824320063/100000000000000) (14086824329039/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/524288) = (37051/262144) by norm_num] at h8
  have h9 := trig_dbl (37051/262144) (6187677193971/6250000000000) (12375354409699/12500000000000) (14086824320063/100000000000000) (14086824329039/100000000000000) (98015613585379/100000000000000) (98015613930021/100000000000000) (48015613585379/50000000000000) (48015613930021/50000000000000) (27892710905833/100000000000000) (5578542194529/20000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/262144) = (37051/131072) by norm_num] at h9
  have h10 := trig_dbl (37051/131072) (48015613585379/50000000000000) (48015613930021/50000000000000) (27892710905833/100000000000000) (5578542194529/20000000000000) (92219965919217/100000000000000) (46109983621537/50000000000000) (42219965919217/50000000000000) (21109983621537/25000000000000) (26785712574063/50000000000000) (6696428207621/12500000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/131072) = (37051/65536) by norm_num] at h10
  have h11 := trig_dbl (37051/65536) (42219965919217/50000000000000) (21109983621537/25000000000000) (26785712574063/50000000000000) (6696428207621/12500000000000) (71301020888793/100000000000000) (285204101441/400000000000) (21301020888793/50000000000000) (85204101441/200000000000) (9047134975991/10000000000000) (45235676731417/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/65536) = (37051/32768) by norm_num] at h11
  have h12 := trig_dbl (37051/32768) (21301020888793/50000000000000) (85204101441/200000000000) (9047134975991/10000000000000) (45235676731417/50000000000000) (18149339636191/100000000000000) (18149347255921/100000000000000) (-31850660363809/50000000000000) (-31850652744079/50000000000000) (3083411377717/4000000000000) (77085303779519/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/32768) = (37051/16384) by norm_num] at h12
  have h13 := trig_dbl (37051/16384) (-31850660363809/50000000000000) (-31850652744079/50000000000000) (3083411377717/4000000000000) (77085303779519/100000000000000) (10144640802239/25000000000000) (40578582624429/100000000000000) (-2355359197761/12500000000000) (-9421417375571/50000000000000) (-98208713188901/100000000000000) (-49104332529403/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/16384) = (37051/8192) by norm_num] at h13
  have h14 := trig_dbl (37051/8192) (-2355359197761/12500000000000) (-9421417375571/50000000000000) (-98208713188901/100000000000000) (-49104332529403/50000000000000) (887631053647/25000000000000) (1775269424153/50000000000000) (-11612368946353/12500000000000) (-23224730575847/25000000000000) (18505296468333/50000000000000) (925267183639/2500000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/8192) = (37051/4096) by norm_num] at h14
  exact h14
theorem cs_1_26_0 : ((-2480282545671/12500000000000) ≤ Real.cos (14681/1024) ∧ Real.cos (14681/1024) ≤ (-1240132478301/6250000000000)) ∧ ((49005784994869/50000000000000) ≤ Real.sin (14681/1024) ∧ Real.sin (14681/1024) ≤ (98011764644927/100000000000000)) := by
  have h0 := trig_base (14681/16777216) (19999992342773/20000000000000) (6249997607117/6250000000000) (5469097989/6250000000000) (87505567831/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (14681/16777216) (19999992342773/20000000000000) (6249997607117/6250000000000) (5469097989/6250000000000) (87505567831/100000000000000) (3124997607117/3125000000000) (99999923427759/100000000000000) (1562497607117/1562500000000) (49999923427759/50000000000000) (175011068643/100000000000000) (87505534329/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/16777216) = (14681/8388608) by norm_num] at h1
  have h2 := trig_dbl (14681/8388608) (1562497607117/1562500000000) (49999923427759/50000000000000) (175011068643/100000000000000) (87505534329/50000000000000) (9999969371121/10000000000000) (99999693711271/100000000000000) (4999969371121/5000000000000) (49999693711271/50000000000000) (175010800623/50000000000000) (350021601277/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/8388608) = (14681/4194304) by norm_num] at h2
  have h3 := trig_dbl (14681/4194304) (4999969371121/5000000000000) (49999693711271/50000000000000) (175010800623/50000000000000) (350021601277/100000000000000) (6249923428037/6250000000000) (99998774848837/100000000000000) (3124923428037/3125000000000) (49998774848837/50000000000000) (87504864273/12500000000000) (87504864281/12500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/4194304) = (14681/2097152) by norm_num] at h3
  have h4 := trig_dbl (14681/2097152) (3124923428037/3125000000000) (49998774848837/50000000000000) (87504864273/12500000000000) (87504864281/12500000000000) (99995099454407/100000000000000) (24998774863847/25000000000000) (49995099454407/50000000000000) (12498774863847/12500000000000) (1400043522221/100000000000000) (1400043522357/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/2097152) = (14681/1048576) by norm_num] at h4
  have h5 := trig_dbl (14681/1048576) (49995099454407/50000000000000) (12498774863847/12500000000000) (1400043522221/100000000000000) (1400043522357/100000000000000) (99980398778241/100000000000000) (49990199391083/50000000000000) (49980398778241/50000000000000) (24990199391083/25000000000000) (2799812605357/100000000000000) (559962521137/20000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/1048576) = (14681/524288) by norm_num] at h5
  have h6 := trig_dbl (14681/524288) (49980398778241/50000000000000) (24990199391083/25000000000000) (2799812605357/100000000000000) (559962521137/20000000000000) (99921610481279/100000000000000) (49960805248487/50000000000000) (49921610481279/50000000000000) (24960805248487/25000000000000) (5597430020803/100000000000000) (5597430021899/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/524288) = (14681/262144) by norm_num] at h6
  have h7 := trig_dbl (14681/262144) (49921610481279/50000000000000) (24960805248487/25000000000000) (5597430020803/100000000000000) (5597430021899/100000000000000) (99686687721781/100000000000000) (6230417986529/6250000000000) (49686687721781/50000000000000) (3105417986529/3125000000000) (11177308847789/100000000000000) (11177308853493/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/262144) = (14681/131072) by norm_num] at h7
  have h8 := trig_dbl (14681/131072) (49686687721781/50000000000000) (3105417986529/3125000000000) (11177308847789/100000000000000) (11177308853493/100000000000000) (98750677470471/100000000000000) (98750677719633/100000000000000) (48750677470471/50000000000000) (48750677719633/50000000000000) (22214538171599/100000000000000) (11107269105481/50000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/131072) = (14681/65536) by norm_num] at h8
  have h9 := trig_dbl (14681/65536) (48750677470471/50000000000000) (48750677719633/50000000000000) (22214538171599/100000000000000) (11107269105481/50000000000000) (19013028430639/20000000000000) (95065143124941/100000000000000) (9013028430639/10000000000000) (45065143124941/50000000000000) (43318951422363/100000000000000) (10829737930131/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/65536) = (14681/32768) by norm_num] at h9
  have h10 := trig_dbl (14681/32768) (9013028430639/10000000000000) (45065143124941/50000000000000) (43318951422363/100000000000000) (10829737930131/25000000000000) (40617340745753/50000000000000) (81234684994857/100000000000000) (15617340745753/25000000000000) (31234684994857/50000000000000) (15617397630209/20000000000000) (78086990372313/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/32768) = (14681/16384) by norm_num] at h10
  have h11 := trig_dbl (14681/16384) (15617340745753/25000000000000) (31234684994857/50000000000000) (15617397630209/20000000000000) (78086990372313/100000000000000) (39024213115033/100000000000000) (19512110934559/50000000000000) (-10975786884967/50000000000000) (-5487889065441/25000000000000) (19512177628231/20000000000000) (48780450929513/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/16384) = (14681/8192) by norm_num] at h11
  have h12 := trig_dbl (14681/8192) (-10975786884967/50000000000000) (-5487889065441/25000000000000) (19512177628231/20000000000000) (48780450929513/50000000000000) (4818708223133/100000000000000) (4818715909769/100000000000000) (-45181291776867/50000000000000) (-45181284090231/50000000000000) (-8566461336879/20000000000000) (-10708066624891/25000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/8192) = (14681/4096) by norm_num] at h12
  have h13 := trig_dbl (14681/4096) (-45181291776867/50000000000000) (-45181284090231/50000000000000) (-8566461336879/20000000000000) (-10708066624891/25000000000000) (40826968640843/50000000000000) (2551686408283/3125000000000) (15826968640843/25000000000000) (989186408283/1562500000000) (77408672037811/100000000000000) (77408757831357/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/4096) = (14681/2048) by norm_num] at h13
  have h14 := trig_dbl (14681/2048) (15826968640843/25000000000000) (989186408283/1562500000000) (77408672037811/100000000000000) (77408757831357/100000000000000) (10019717454329/25000000000000) (5009867521699/12500000000000) (-2480282545671/12500000000000) (-1240132478301/6250000000000) (49005784994869/50000000000000) (98011764644927/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(14681/2048) = (14681/1024) by norm_num] at h14
  exact h14
theorem cs_2_26_0 : ((36302097651309/50000000000000) ≤ Real.cos (37051/2048) ∧ Real.cos (37051/2048) ≤ (2268884501849/3125000000000)) ∧ ((-34382540513181/50000000000000) ≤ Real.sin (37051/2048) ∧ Real.sin (37051/2048) ≤ (-68764883952513/100000000000000)) := by
  have h := trig_dbl (37051/4096) (-11612368946353/12500000000000) (-23224730575847/25000000000000) (18505296468333/50000000000000) (925267183639/2500000000000) (86302097651309/100000000000000) (5393884501849/6250000000000) (36302097651309/50000000000000) (2268884501849/3125000000000) (-34382540513181/50000000000000) (-68764883952513/100000000000000) cs_0_26_0.1 cs_0_26_0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(37051/4096) = (37051/2048) by norm_num] at h
  exact h
theorem cs_3_26_0 : ((-27519145097839/50000000000000) ≤ Real.cos (86029/4096) ∧ Real.cos (86029/4096) ≤ (-13759533416741/25000000000000)) ∧ ((83491155335107/100000000000000) ≤ Real.sin (86029/4096) ∧ Real.sin (86029/4096) ≤ (83491419224673/100000000000000)) := by
  have h0 := trig_base (86029/134217728) (6249998716133/6250000000000) (99999979458131/100000000000000) (64096595427/100000000000000) (6409659543/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (86029/134217728) (6249998716133/6250000000000) (99999979458131/100000000000000) (64096595427/100000000000000) (6409659543/10000000000000) (4999997945813/5000000000000) (99999958916267/100000000000000) (2499997945813/2500000000000) (49999958916267/50000000000000) (3204829113/2500000000000) (128193164527/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/134217728) = (86029/67108864) by norm_num] at h1
  have h2 := trig_dbl (86029/67108864) (2499997945813/2500000000000) (49999958916267/50000000000000) (3204829113/2500000000000) (128193164527/100000000000000) (99999835665107/100000000000000) (6249989729071/6250000000000) (49999835665107/50000000000000) (3124989729071/3125000000000) (256386118373/100000000000000) (64096529597/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/67108864) = (86029/33554432) by norm_num] at h2
  have h3 := trig_dbl (86029/33554432) (49999835665107/50000000000000) (3124989729071/3125000000000) (256386118373/100000000000000) (64096529597/25000000000000) (24999835665377/25000000000000) (799994741293/800000000000) (12499835665377/12500000000000) (399994741293/400000000000) (256385275709/50000000000000) (512770551449/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/33554432) = (86029/16777216) by norm_num] at h3
  have h4 := trig_dbl (86029/16777216) (12499835665377/12500000000000) (399994741293/400000000000) (256385275709/50000000000000) (512770551449/100000000000000) (19999474132663/20000000000000) (12499671332973/12500000000000) (9999474132663/10000000000000) (6249671332973/6250000000000) (1025527620283/100000000000000) (256381905087/25000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/16777216) = (86029/8388608) by norm_num] at h4
  have h5 := trig_dbl (86029/8388608) (9999474132663/10000000000000) (6249671332973/6250000000000) (1025527620283/100000000000000) (256381905087/25000000000000) (24997370732449/25000000000000) (99989482931673/100000000000000) (12497370732449/12500000000000) (49989482931673/50000000000000) (205094738227/10000000000000) (102547369121/5000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/8388608) = (86029/4194304) by norm_num] at h5
  have h6 := trig_dbl (86029/4194304) (12497370732449/12500000000000) (49989482931673/50000000000000) (205094738227/10000000000000) (102547369121/5000000000000) (49978968071767/50000000000000) (49978968075521/50000000000000) (24978968071767/25000000000000) (24978968075521/25000000000000) (820206393247/20000000000000) (410103196669/10000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/4194304) = (86029/2097152) by norm_num] at h6
  have h7 := trig_dbl (86029/2097152) (24978968071767/25000000000000) (24978968075521/25000000000000) (820206393247/20000000000000) (410103196669/10000000000000) (12478976918607/12500000000000) (6239488461179/6250000000000) (6228976918607/6250000000000) (3114488461179/3125000000000) (819516372367/10000000000000) (2048790931453/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/2097152) = (86029/1048576) by norm_num] at h7
  have h8 := trig_dbl (86029/1048576) (6228976918607/6250000000000) (3114488461179/3125000000000) (819516372367/10000000000000) (2048790931453/25000000000000) (99328392838499/100000000000000) (6208024559883/6250000000000) (49328392838499/50000000000000) (3083024559883/3125000000000) (8167597708631/50000000000000) (1633519543137/10000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/1048576) = (86029/524288) by norm_num] at h8
  have h9 := trig_dbl (86029/524288) (49328392838499/50000000000000) (3083024559883/3125000000000) (8167597708631/50000000000000) (1633519543137/10000000000000) (97331613601171/100000000000000) (4866580703663/5000000000000) (47331613601171/50000000000000) (2366580703663/2500000000000) (32231557465453/100000000000000) (16115778785729/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/524288) = (86029/262144) by norm_num] at h9
  have h10 := trig_dbl (86029/262144) (47331613601171/50000000000000) (2366580703663/2500000000000) (32231557465453/100000000000000) (16115778785729/50000000000000) (44805632921811/50000000000000) (89611267631201/100000000000000) (19805632921811/25000000000000) (39611267631201/50000000000000) (48818291959/80000000000) (61022865758093/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/262144) = (86029/131072) by norm_num] at h10
  have h11 := trig_dbl (86029/131072) (19805632921811/25000000000000) (39611267631201/50000000000000) (48818291959/80000000000) (61022865758093/100000000000000) (62762095269363/100000000000000) (31381050467013/50000000000000) (12762095269363/50000000000000) (6381050467013/25000000000000) (3867508681639/4000000000000) (96687722686667/100000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/131072) = (86029/65536) by norm_num] at h11
  have h12 := trig_dbl (86029/65536) (12762095269363/50000000000000) (6381050467013/25000000000000) (3867508681639/4000000000000) (96687722686667/100000000000000) (6514843026571/100000000000000) (6514848810011/100000000000000) (-43485156973429/50000000000000) (-43485151189989/50000000000000) (9871502850033/20000000000000) (9871507808067/20000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/65536) = (86029/32768) by norm_num] at h12
  have h13 := trig_dbl (86029/32768) (-43485156973429/50000000000000) (-43485151189989/50000000000000) (9871502850033/20000000000000) (9871507808067/20000000000000) (9454791870081/12500000000000) (75638355080151/100000000000000) (3204791870081/6250000000000) (25638355080151/50000000000000) (-17170562663929/20000000000000) (-42926379390609/50000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/32768) = (86029/16384) by norm_num] at h13
  have h14 := trig_dbl (86029/16384) (3204791870081/6250000000000) (25638355080151/50000000000000) (-17170562663929/20000000000000) (-42926379390609/50000000000000) (1051718751287/4000000000000) (26293010048637/100000000000000) (-948281248713/2000000000000) (-23706989951363/50000000000000) (-2201124912519/2500000000000) (-88044871477143/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/16384) = (86029/8192) by norm_num] at h14
  have h15 := trig_dbl (86029/8192) (-948281248713/2000000000000) (-23706989951363/50000000000000) (-2201124912519/2500000000000) (-88044871477143/100000000000000) (22480854902161/100000000000000) (11240466583259/50000000000000) (-27519145097839/50000000000000) (-13759533416741/25000000000000) (83491155335107/100000000000000) (83491419224673/100000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(86029/8192) = (86029/4096) by norm_num] at h15
  exact h15
theorem cs_4_26_0 : ((-4460416902927/25000000000000) ≤ Real.cos (95775/4096) ∧ Real.cos (95775/4096) ≤ (-8920728374011/50000000000000)) ∧ ((-9839566144603/10000000000000) ≤ Real.sin (95775/4096) ∧ Real.sin (95775/4096) ≤ (-24598844269851/25000000000000)) := by
  have h0 := trig_base (95775/134217728) (99999974540223/100000000000000) (99999974540227/100000000000000) (71357929609/100000000000000) (71357929613/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (95775/134217728) (99999974540223/100000000000000) (99999974540227/100000000000000) (71357929609/100000000000000) (71357929613/100000000000000) (24999987270113/25000000000000) (99999949080461/100000000000000) (12499987270113/12500000000000) (49999949080461/50000000000000) (71357911441/50000000000000) (142715822891/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/134217728) = (95775/67108864) by norm_num] at h1
  have h2 := trig_dbl (95775/67108864) (12499987270113/12500000000000) (49999949080461/50000000000000) (71357911441/50000000000000) (142715822891/100000000000000) (99999796321911/100000000000000) (24999949080487/25000000000000) (49999796321911/50000000000000) (12499949080487/12500000000000) (142715677541/50000000000000) (142715677551/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/67108864) = (95775/33554432) by norm_num] at h2
  have h3 := trig_dbl (95775/33554432) (49999796321911/50000000000000) (12499949080487/12500000000000) (142715677541/50000000000000) (142715677551/50000000000000) (99999185289303/100000000000000) (24999796322363/25000000000000) (49999185289303/50000000000000) (12499796322363/12500000000000) (570860384719/100000000000000) (14271509619/2500000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/33554432) = (95775/16777216) by norm_num] at h3
  have h4 := trig_dbl (95775/16777216) (49999185289303/50000000000000) (12499796322363/12500000000000) (570860384719/100000000000000) (14271509619/2500000000000) (49998370591881/50000000000000) (99996741184359/100000000000000) (24998370591881/25000000000000) (49996741184359/50000000000000) (228340433199/20000000000000) (1141702166081/100000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/16777216) = (95775/8388608) by norm_num] at h4
  have h5 := trig_dbl (95775/8388608) (24998370591881/25000000000000) (49996741184359/50000000000000) (228340433199/20000000000000) (1141702166081/100000000000000) (99986965159843/100000000000000) (12498370645279/12500000000000) (49986965159843/50000000000000) (6248370645279/6250000000000) (2283255508087/100000000000000) (2283255508287/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/8388608) = (95775/4194304) by norm_num] at h5
  have h6 := trig_dbl (95775/4194304) (49986965159843/50000000000000) (6248370645279/6250000000000) (2283255508087/100000000000000) (2283255508287/100000000000000) (49973933717827/50000000000000) (12493483430651/12500000000000) (24973933717827/25000000000000) (6243483430651/6250000000000) (91306410827/2000000000000) (4565320541969/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/4194304) = (95775/2097152) by norm_num] at h6
  have h7 := trig_dbl (95775/2097152) (24973933717827/25000000000000) (6243483430651/6250000000000) (91306410827/2000000000000) (4565320541969/100000000000000) (49895789227393/50000000000000) (99791578492963/100000000000000) (24895789227393/25000000000000) (49791578492963/50000000000000) (1140140126003/12500000000000) (9121121011007/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/2097152) = (95775/1048576) by norm_num] at h7
  have h8 := trig_dbl (95775/1048576) (24895789227393/25000000000000) (49791578492963/50000000000000) (1140140126003/12500000000000) (9121121011007/100000000000000) (24792012850191/25000000000000) (24792012888209/25000000000000) (12292012850191/12500000000000) (12292012888209/12500000000000) (2270775061333/12500000000000) (3633240102107/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/1048576) = (95775/524288) by norm_num] at h8
  have h9 := trig_dbl (95775/524288) (12292012850191/12500000000000) (12292012888209/12500000000000) (2270775061333/12500000000000) (3633240102107/20000000000000) (48349945570963/50000000000000) (48349945870047/50000000000000) (23349945570963/25000000000000) (23349945870047/25000000000000) (17863933589631/50000000000000) (17863933664423/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/524288) = (95775/262144) by norm_num] at h9
  have h10 := trig_dbl (95775/262144) (23349945570963/25000000000000) (23349945870047/25000000000000) (17863933589631/50000000000000) (17863933664423/50000000000000) (87235193306709/100000000000000) (4361759777073/5000000000000) (37235193306709/50000000000000) (1861759777073/2500000000000) (66739500320189/100000000000000) (33369750727231/50000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/262144) = (95775/131072) by norm_num] at h10
  have h11 := trig_dbl (95775/131072) (37235193306709/50000000000000) (1861759777073/2500000000000) (66739500320189/100000000000000) (33369750727231/50000000000000) (55458384823519/100000000000000) (55458391480431/100000000000000) (5458384823519/50000000000000) (5458391480431/50000000000000) (12425290978077/12500000000000) (49701167739929/50000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/131072) = (95775/65536) by norm_num] at h11
  have h12 := trig_dbl (95775/65536) (5458384823519/50000000000000) (5458391480431/50000000000000) (12425290978077/12500000000000) (49701167739929/50000000000000) (18621228051/1562500000000) (595880751073/50000000000000) (-762628771949/781250000000) (-24404119248927/25000000000000) (21703046304813/100000000000000) (21703074444729/100000000000000) h11.1 h11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/65536) = (95775/32768) by norm_num] at h12
  have h13 := trig_dbl (95775/32768) (-762628771949/781250000000) (-24404119248927/25000000000000) (21703046304813/100000000000000) (21703074444729/100000000000000) (19057953162107/20000000000000) (2382244429023/2500000000000) (9057953162107/10000000000000) (1132244429023/1250000000000) (-10592888967233/25000000000000) (-42371498407011/100000000000000) h12.1 h12.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/32768) = (95775/16384) by norm_num] at h13
  have h14 := trig_dbl (95775/16384) (9057953162107/10000000000000) (1132244429023/1250000000000) (-10592888967233/25000000000000) (-42371498407011/100000000000000) (20511628871731/25000000000000) (10255819576429/12500000000000) (8011628871731/12500000000000) (4005819576429/6250000000000) (-76759932930617/100000000000000) (-76759809595799/100000000000000) h13.1 h13.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/16384) = (95775/8192) by norm_num] at h14
  have h15 := trig_dbl (95775/8192) (8011628871731/12500000000000) (4005819576429/6250000000000) (-76759932930617/100000000000000) (-76759809595799/100000000000000) (20539583097073/50000000000000) (41079271625989/100000000000000) (-4460416902927/25000000000000) (-8920728374011/50000000000000) (-9839566144603/10000000000000) (-24598844269851/25000000000000) h14.1 h14.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(95775/8192) = (95775/4096) by norm_num] at h15
  exact h15
set_option maxHeartbeats 4000000 in
theorem rcbox_26_0 : CERT4 5 (14067/20000) (355351/500000) (4411905933213/1000000000000) (1/2) (1) (13) (131/10) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (1) (13) (131/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 64 (499999999/1000000000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (13) (131/10) (37051/4096) (1389638119/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (37051/4096) _ _ _ _ (1389638119/40000000000) cs_0_26_0.1 cs_0_26_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (14067/20000) (355351/500000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (707106783/1000000000) _ _ _ _ (8887451/1000000) (46550981/5000000) (182871/20000) (2392309/250000) (-8972519747359/1000000000000) (613285285977/200000000000) (-4176238645817/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 64 (83333333/250000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (13) (131/10) (14681/1024) (274771573/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (14681/1024) _ _ _ _ (274771573/5000000000) cs_1_26_0.1 cs_1_26_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (14067/20000) (355351/500000) 3 (s.re - 1) s.im s.re s.im (83333333/250000000) (577350271/1000000000) _ _ _ _ (8887451/1000000) (46550981/5000000) (182871/20000) (2392309/250000) (-1179494410747/500000000000) (1691851876907/200000000000) (2033423512879/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 32 64 (249999999/1000000000) (500000001/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (13862943606/10000000000) (13862943616/10000000000) log4_encl s.im (13) (131/10) (37051/2048) (1389638119/20000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (37051/2048) _ _ _ _ (1389638119/20000000000) cs_2_26_0.1 cs_2_26_0.2 hx4.1 hx4.2
  have t4 := tproj_lb (14067/20000) (355351/500000) 4 (s.re - 1) s.im s.re s.im (249999999/1000000000) (500000001/1000000000) _ _ _ _ (8887451/1000000) (46550981/5000000) (182871/20000) (2392309/250000) (5835145246947/1000000000000) (-724518164477/100000000000) (-352509100161/500000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 32 64 (199999999/1000000000) (447213597/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (16094379118/10000000000) (16094379131/10000000000) log5n_encl s.im (13) (131/10) (86029/4096) (3219238989/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (86029/4096) _ _ _ _ (3219238989/40000000000) cs_3_26_0.1 cs_3_26_0.2 hx5.1 hx5.2
  have t5 := tproj_lb (14067/20000) (355351/500000) 5 (s.re - 1) s.im s.re s.im (199999999/1000000000) (447213597/1000000000) _ _ _ _ (8887451/1000000) (46550981/5000000) (182871/20000) (2392309/250000) (-29367332337/5000000000) (1724543429299/250000000000) (102470724467/500000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 32 64 (33333333/200000000) (102062073/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (17917594686/10000000000) (17917594698/10000000000) log6_encl s.im (13) (131/10) (95775/4096) (3587810703/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (95775/4096) _ _ _ _ (3587810703/40000000000) cs_4_26_0.1 cs_4_26_0.2 hx6.1 hx6.2
  have t6 := tproj_lb (14067/20000) (355351/500000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (33333333/200000000) (102062073/250000000) _ _ _ _ (11175949/1600000) (1838396907639/250000000000) (1975738527777/1000000000000) (586195703889/250000000000) (-1971584672739/1000000000000) (-1258740241443/500000000000) (-1832653182461/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (1/2) (1) (131/10) (102062073/250000000) (4411905933213/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

end EM

#print axioms EM.rcbox_26_0
