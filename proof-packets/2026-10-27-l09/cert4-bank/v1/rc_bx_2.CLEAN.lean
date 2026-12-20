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
theorem cs_4_1_4 : ((1356141796977/1562500000000) ≤ Real.cos (2129/4096) ∧ Real.cos (2129/4096) ≤ (43396538338421/50000000000000)) ∧ ((49668520291463/100000000000000) ≤ Real.sin (2129/4096) ∧ Real.sin (2129/4096) ≤ (49668520589129/100000000000000)) := by
  have h0 := trig_base (2129/4194304) (99999987117459/100000000000000) (4999999355873/5000000000000) (5075931331/10000000000000) (1586228541/3125000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2129/4194304) (99999987117459/100000000000000) (4999999355873/5000000000000) (5075931331/10000000000000) (1586228541/3125000000000) (99999974234919/100000000000000) (49999987117461/50000000000000) (49999974234919/50000000000000) (24999987117461/25000000000000) (101518613541/100000000000000) (50759306773/50000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/4194304) = (2129/2097152) by norm_num] at h1
  have h2 := trig_dbl (2129/2097152) (49999974234919/50000000000000) (24999987117461/25000000000000) (101518613541/100000000000000) (50759306773/50000000000000) (49999948469851/50000000000000) (19999979387943/20000000000000) (24999948469851/25000000000000) (9999979387943/10000000000000) (25379640307/12500000000000) (203037122467/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/2097152) = (2129/1048576) by norm_num] at h2
  have h3 := trig_dbl (2129/1048576) (24999948469851/25000000000000) (9999979387943/10000000000000) (25379640307/12500000000000) (203037122467/100000000000000) (781246779369/781250000000) (19999917551857/20000000000000) (390621779369/390625000000) (9999917551857/10000000000000) (406073407909/100000000000000) (101518351983/25000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/1048576) = (2129/524288) by norm_num] at h3
  have h4 := trig_dbl (2129/524288) (390621779369/390625000000) (9999917551857/10000000000000) (406073407909/100000000000000) (101518351983/25000000000000) (3999934041749/4000000000000) (49999175521969/50000000000000) (1999934041749/2000000000000) (24999175521969/25000000000000) (812140119817/100000000000000) (162428023973/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/524288) = (2129/262144) by norm_num] at h4
  have h5 := trig_dbl (2129/262144) (1999934041749/2000000000000) (24999175521969/25000000000000) (812140119817/100000000000000) (162428023973/20000000000000) (49996702141831/50000000000000) (19998680856903/20000000000000) (24996702141831/25000000000000) (9998680856903/10000000000000) (406056668073/25000000000000) (406056668099/25000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/262144) = (2129/131072) by norm_num] at h5
  have h6 := trig_dbl (2129/131072) (24996702141831/25000000000000) (9998680856903/10000000000000) (406056668073/25000000000000) (406056668099/25000000000000) (49986809437393/50000000000000) (99973618878199/100000000000000) (24986809437393/25000000000000) (49973618878199/50000000000000) (406003103381/12500000000000) (203001551707/6250000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/131072) = (2129/65536) by norm_num] at h6
  have h7 := trig_dbl (2129/65536) (24986809437393/25000000000000) (49973618878199/50000000000000) (406003103381/12500000000000) (203001551707/6250000000000) (49947251668847/50000000000000) (4994725167567/5000000000000) (24947251668847/25000000000000) (2494725167567/2500000000000) (6492622192109/100000000000000) (6492622193081/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/65536) = (2129/32768) by norm_num] at h7
  have h8 := trig_dbl (2129/32768) (24947251668847/25000000000000) (2494725167567/2500000000000) (6492622192109/100000000000000) (6492622193081/100000000000000) (49789229266303/50000000000000) (24894614646769/25000000000000) (24789229266303/25000000000000) (12394614646769/12500000000000) (6478923192691/50000000000000) (12957846390867/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/32768) = (2129/16384) by norm_num] at h8
  have h9 := trig_dbl (2129/16384) (24789229266303/25000000000000) (12394614646769/12500000000000) (6478923192691/50000000000000) (12957846390867/100000000000000) (98320942018773/100000000000000) (98320942234817/100000000000000) (48320942018773/50000000000000) (48320942234817/50000000000000) (25697201987581/100000000000000) (6424300506673/25000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/16384) = (2129/8192) by norm_num] at h9
  have h10 := trig_dbl (2129/8192) (48320942018773/50000000000000) (48320942234817/50000000000000) (25697201987581/100000000000000) (6424300506673/25000000000000) (2918641796977/3125000000000) (93396538338421/100000000000000) (1356141796977/1562500000000) (43396538338421/50000000000000) (49668520291463/100000000000000) (49668520589129/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2129/8192) = (2129/4096) by norm_num] at h10
  exact h10
theorem cs_5_1_4 : ((3396548817287/5000000000000) ≤ Real.cos (3375/4096) ∧ Real.cos (3375/4096) ≤ (33965490819161/50000000000000)) ∧ ((14677031952833/20000000000000) ≤ Real.sin (3375/4096) ∧ Real.sin (3375/4096) ≤ (73385161293507/100000000000000)) := by
  have h0 := trig_base (3375/4194304) (49999983812947/50000000000000) (99999967625899/100000000000000) (80466261761/100000000000000) (40233130883/50000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (3375/4194304) (49999983812947/50000000000000) (99999967625899/100000000000000) (80466261761/100000000000000) (40233130883/50000000000000) (49999967625899/50000000000000) (99999935251809/100000000000000) (24999967625899/25000000000000) (49999935251809/50000000000000) (160932471421/100000000000000) (20116558929/12500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/4194304) = (3375/2097152) by norm_num] at h1
  have h2 := trig_dbl (3375/2097152) (24999967625899/25000000000000) (49999935251809/50000000000000) (160932471421/100000000000000) (20116558929/12500000000000) (99999741007359/100000000000000) (24999935251851/25000000000000) (49999741007359/50000000000000) (12499935251851/12500000000000) (160932263019/50000000000000) (321864526061/100000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/2097152) = (3375/1048576) by norm_num] at h2
  have h3 := trig_dbl (3375/1048576) (49999741007359/50000000000000) (12499935251851/12500000000000) (160932263019/50000000000000) (321864526061/100000000000000) (99998964032119/100000000000000) (999989640323/1000000000000) (49998964032119/50000000000000) (499989640323/500000000000) (321862858827/50000000000000) (643725717701/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/1048576) = (3375/524288) by norm_num] at h3
  have h4 := trig_dbl (3375/524288) (49998964032119/50000000000000) (499989640323/500000000000) (321862858827/50000000000000) (643725717701/100000000000000) (19999171234281/20000000000000) (9999585617213/10000000000000) (9999171234281/10000000000000) (4999585617213/5000000000000) (1287424760141/100000000000000) (16092809503/1250000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/524288) = (3375/262144) by norm_num] at h4
  have h5 := trig_dbl (3375/262144) (9999171234281/10000000000000) (4999585617213/5000000000000) (1287424760141/100000000000000) (16092809503/1250000000000) (12497928171559/12500000000000) (99983425375373/100000000000000) (6247928171559/6250000000000) (49983425375373/50000000000000) (128731806279/5000000000000) (321829515727/12500000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/262144) = (3375/131072) by norm_num] at h5
  have h6 := trig_dbl (3375/131072) (6247928171559/6250000000000) (49983425375373/50000000000000) (128731806279/5000000000000) (321829515727/12500000000000) (99933712478619/100000000000000) (4996685624511/5000000000000) (49933712478619/50000000000000) (2496685624511/2500000000000) (5147565305767/100000000000000) (5147565306539/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/131072) = (3375/65536) by norm_num] at h6
  have h7 := trig_dbl (3375/65536) (49933712478619/50000000000000) (2496685624511/2500000000000) (5147565305767/100000000000000) (5147565306539/100000000000000) (19947005135179/20000000000000) (99735025722239/100000000000000) (9947005135179/10000000000000) (49735025722239/50000000000000) (10281481837723/100000000000000) (5140740920827/50000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/65536) = (3375/32768) by norm_num] at h7
  have h8 := trig_dbl (3375/32768) (9947005135179/10000000000000) (49735025722239/50000000000000) (10281481837723/100000000000000) (5140740920827/50000000000000) (98942911159277/100000000000000) (98942911343671/100000000000000) (48942911159277/50000000000000) (48942911343671/50000000000000) (2556748815927/12500000000000) (2556748819287/12500000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/32768) = (3375/16384) by norm_num] at h8
  have h9 := trig_dbl (3375/16384) (48942911159277/50000000000000) (48942911343671/50000000000000) (2556748815927/12500000000000) (2556748819287/12500000000000) (19163268421959/20000000000000) (47908171415889/50000000000000) (9163268421959/10000000000000) (22908171415889/25000000000000) (250269460309/625000000000) (9776150843/24414062500) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/16384) = (3375/8192) by norm_num] at h9
  have h10 := trig_dbl (3375/8192) (9163268421959/10000000000000) (22908171415889/25000000000000) (250269460309/625000000000) (9776150843/24414062500) (8396548817287/10000000000000) (83965490819161/100000000000000) (3396548817287/5000000000000) (33965490819161/50000000000000) (14677031952833/20000000000000) (73385161293507/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(3375/8192) = (3375/4096) by norm_num] at h10
  exact h10
theorem rcbox_1_4 : CERT4 2 (112903/125000) (85787/200000) (791185061/12500000000) (3/4) (1) (1/2) (1) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (3/4) (1) (1/2) (1) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 48 64 (499999999/1000000000) (594603559/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (1/2) (1) (2129/4096) (6934871607/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (2129/4096) _ _ _ _ (6934871607/40000000000) cs_4_1_4.1 cs_4_1_4.2 hx2.1 hx2.2
  have t2 := tproj_lb (112903/125000) (85787/200000) 2 (s.re - 1) s.im s.re s.im (499999999/1000000000) (594603559/1000000000) _ _ _ _ (-22677/2000000) (85787/200000) (112903/250000) (4041831/4000000) (-5903404521/500000000000) (73006108477/500000000000) (67102703821/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 48 64 (83333333/250000000) (438691339/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (1/2) (1) (3375/4096) (10986738609/40000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (3375/4096) _ _ _ _ (10986738609/40000000000) cs_5_1_4.1 cs_5_1_4.2 hx3.1 hx3.2
  have t3 := tproj_lb (112903/125000) (85787/200000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (83333333/250000000) (438691339/1000000000) _ _ _ _ (535437523611/200000000000) (2929781972223/1000000000000) (-525873947917/500000000000) (-47509611/64000000) (1083300673381/1000000000000) (-33147152191/31250000000) (7530601059/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (3/4) (1) (1) (438691339/1000000000) (791185061/12500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_2_0 : ((35553228820571/50000000000000) ≤ Real.cos (1597/2048) ∧ Real.cos (1597/2048) ≤ (35553231499611/50000000000000)) ∧ ((14062533133377/20000000000000) ≤ Real.sin (1597/2048) ∧ Real.sin (1597/2048) ≤ (70312667124213/100000000000000)) := by
  have h0 := trig_base (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (6249996375651/6250000000000) (99999942010427/100000000000000) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/2097152) = (1597/1048576) by norm_num] at h1
  have h2 := trig_dbl (1597/1048576) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) (49999884020899/50000000000000) (99999768041843/100000000000000) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/1048576) = (1597/524288) by norm_num] at h2
  have h3 := trig_dbl (1597/524288) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) (781242751323/781250000000) (3999962886781/4000000000000) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/524288) = (1597/262144) by norm_num] at h3
  have h4 := trig_dbl (1597/262144) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) (9999628871181/10000000000000) (19999257742507/20000000000000) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/262144) = (1597/131072) by norm_num] at h4
  have h5 := trig_dbl (1597/131072) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) (49992577699093/50000000000000) (99985155401087/100000000000000) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/131072) = (1597/65536) by norm_num] at h5
  have h6 := trig_dbl (1597/65536) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) (1561572350113/1562500000000) (99940630418833/100000000000000) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/65536) = (1597/32768) by norm_num] at h6
  have h7 := trig_dbl (1597/32768) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) (99762662618869/100000000000000) (99762662665219/100000000000000) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/32768) = (1597/16384) by norm_num] at h7
  have h8 := trig_dbl (1597/16384) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) (3962116145471/4000000000000) (6190806488831/6250000000000) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/16384) = (1597/8192) by norm_num] at h8
  have h9 := trig_dbl (1597/8192) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) (96247494207949/100000000000000) (96247494932053/100000000000000) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/8192) = (1597/4096) by norm_num] at h9
  have h10 := trig_dbl (1597/4096) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) (85553228820571/100000000000000) (85553231499611/100000000000000) (35553228820571/50000000000000) (35553231499611/50000000000000) (14062533133377/20000000000000) (70312667124213/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/4096) = (1597/2048) by norm_num] at h10
  exact h10
theorem cs_1_2_0 : ((8218200571499/25000000000000) ≤ Real.cos (2531/2048) ∧ Real.cos (2531/2048) ≤ (16436405416847/50000000000000)) ∧ ((11805307415287/12500000000000) ≤ Real.sin (2531/2048) ∧ Real.sin (2531/2048) ≤ (9444246326981/10000000000000)) := by
  have h0 := trig_base (2531/4194304) (99999981793163/100000000000000) (19999996358633/20000000000000) (60343738707/100000000000000) (6034373871/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2531/4194304) (99999981793163/100000000000000) (19999996358633/20000000000000) (60343738707/100000000000000) (6034373871/10000000000000) (99999963586329/100000000000000) (49999981793167/50000000000000) (49999963586329/50000000000000) (24999981793167/25000000000000) (1508593193/1250000000000) (120687455447/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/4194304) = (2531/2097152) by norm_num] at h1
  have h2 := trig_dbl (2531/2097152) (49999963586329/50000000000000) (24999981793167/25000000000000) (1508593193/1250000000000) (120687455447/100000000000000) (99999854345369/100000000000000) (9999985434539/10000000000000) (49999854345369/50000000000000) (4999985434539/5000000000000) (241374735093/100000000000000) (60343683777/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/2097152) = (2531/1048576) by norm_num] at h2
  have h3 := trig_dbl (2531/1048576) (49999854345369/50000000000000) (4999985434539/5000000000000) (241374735093/100000000000000) (60343683777/25000000000000) (24999854345581/25000000000000) (99999417382409/100000000000000) (12499854345581/12500000000000) (49999417382409/50000000000000) (120687015973/25000000000000) (482748063923/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/1048576) = (2531/524288) by norm_num] at h3
  have h4 := trig_dbl (2531/524288) (12499854345581/12500000000000) (49999417382409/50000000000000) (120687015973/25000000000000) (482748063923/100000000000000) (99997669542873/100000000000000) (49998834771607/50000000000000) (49997669542873/50000000000000) (24998834771607/25000000000000) (965484877481/100000000000000) (482742438773/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/524288) = (2531/262144) by norm_num] at h4
  have h5 := trig_dbl (2531/262144) (49997669542873/50000000000000) (24998834771607/25000000000000) (965484877481/100000000000000) (482742438773/50000000000000) (99990678388733/100000000000000) (49995339195049/50000000000000) (49990678388733/50000000000000) (24995339195049/25000000000000) (1930879754117/100000000000000) (1930879754261/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/262144) = (2531/131072) by norm_num] at h5
  have h6 := trig_dbl (2531/131072) (49990678388733/50000000000000) (24995339195049/25000000000000) (1930879754117/100000000000000) (1930879754261/100000000000000) (99962717030629/100000000000000) (99962717036089/100000000000000) (49962717030629/50000000000000) (49962717036089/50000000000000) (772207910363/20000000000000) (3861039552209/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/131072) = (2531/65536) by norm_num] at h6
  have h7 := trig_dbl (2531/65536) (49962717030629/50000000000000) (49962717036089/50000000000000) (772207910363/20000000000000) (3861039552209/100000000000000) (24962730930827/25000000000000) (24962730936283/25000000000000) (12462730930827/12500000000000) (12462730936283/12500000000000) (1543264212571/20000000000000) (7716321064487/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/65536) = (2531/32768) by norm_num] at h7
  have h8 := trig_dbl (2531/32768) (12462730930827/12500000000000) (12462730936283/12500000000000) (1543264212571/20000000000000) (7716321064487/100000000000000) (49702291921341/50000000000000) (99404583929719/100000000000000) (24702291921341/25000000000000) (49404583929719/50000000000000) (15386629309157/100000000000000) (3846657329787/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/32768) = (2531/16384) by norm_num] at h8
  have h9 := trig_dbl (2531/16384) (24702291921341/25000000000000) (49404583929719/50000000000000) (15386629309157/100000000000000) (3846657329787/25000000000000) (97632516186743/100000000000000) (48816258265373/50000000000000) (47632516186743/50000000000000) (23816258265373/25000000000000) (1520340035521/5000000000000) (30406800783733/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/16384) = (2531/8192) by norm_num] at h9
  have h10 := trig_dbl (2531/8192) (47632516186743/50000000000000) (23816258265373/25000000000000) (1520340035521/5000000000000) (30406800783733/100000000000000) (90754263931213/100000000000000) (11344283155259/12500000000000) (40754263931213/50000000000000) (5094283155259/6250000000000) (11586819416209/20000000000000) (57934097639131/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/8192) = (2531/4096) by norm_num] at h10
  have h11 := trig_dbl (2531/4096) (40754263931213/50000000000000) (5094283155259/6250000000000) (11586819416209/20000000000000) (57934097639131/100000000000000) (33218200571499/50000000000000) (66436405416847/100000000000000) (8218200571499/25000000000000) (16436405416847/50000000000000) (11805307415287/12500000000000) (9444246326981/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/4096) = (2531/2048) by norm_num] at h11
  exact h11
theorem rcbox_2_0 : CERT4 2 (187801/250000) (329959/500000) (29704784761/200000000000) (1/2) (5/8) (1) (5/4) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (5/8) (1) (5/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (1) (5/4) (1597/2048) (346595279/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/2048) _ _ _ _ (346595279/4000000000) cs_0_2_0.1 cs_0_2_0.2 hx2.1 hx2.2
  have t2 := tproj_lb (187801/250000) (329959/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (71079/250000) (135799/250000) (3994693/4000000) (317241/250000) (17753139027/100000000000) (153914981237/250000000000) (257160467469/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (1) (5/4) (2531/2048) (54970207/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (2531/2048) _ _ _ _ (54970207/400000000) cs_1_2_0.1 cs_1_2_0.2 hx3.1 hx3.2
  have t3 := tproj_lb (187801/250000) (329959/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2357948965277/1000000000000) (1252590513021/500000000000) (-1457789978299/1000000000000) (-8355367/6400000) (56385193071/125000000000) (-1577110306981/1000000000000) (-650113011133/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (5/4) (577350271/1000000000) (29704784761/200000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_2_2_1 : ((14478456383543/25000000000000) ≤ Real.cos (61/64) ∧ Real.cos (61/64) ≤ (14478458551373/25000000000000)) ∧ ((81522926443349/100000000000000) ≤ Real.sin (61/64) ∧ Real.sin (61/64) ≤ (81522929389723/100000000000000)) := by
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
  exact h10
theorem cs_3_2_1 : ((3013082984589/50000000000000) ≤ Real.cos (6187/4096) ∧ Real.cos (6187/4096) ≤ (3013089452409/50000000000000)) ∧ ((99818255691387/100000000000000) ≤ Real.sin (6187/4096) ∧ Real.sin (6187/4096) ≤ (19963652696293/20000000000000)) := by
  have h0 := trig_base (6187/8388608) (19999994560231/20000000000000) (99999972801159/100000000000000) (18438695189/25000000000000) (1843869519/2500000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (6187/8388608) (19999994560231/20000000000000) (99999972801159/100000000000000) (18438695189/25000000000000) (1843869519/2500000000000) (99999945602317/100000000000000) (49999972801163/50000000000000) (49999945602317/50000000000000) (24999972801163/25000000000000) (147509521391/100000000000000) (737547607/500000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/8388608) = (6187/4194304) by norm_num] at h1
  have h2 := trig_dbl (6187/4194304) (49999945602317/50000000000000) (24999972801163/25000000000000) (147509521391/100000000000000) (737547607/500000000000) (49999891204693/50000000000000) (99999782409423/100000000000000) (24999891204693/25000000000000) (49999782409423/50000000000000) (147509360907/50000000000000) (147509360917/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/4194304) = (6187/2097152) by norm_num] at h2
  have h3 := trig_dbl (6187/2097152) (24999891204693/25000000000000) (49999782409423/50000000000000) (147509360907/50000000000000) (147509360917/50000000000000) (99999129639437/100000000000000) (49999564819793/50000000000000) (49999129639437/50000000000000) (24999564819793/25000000000000) (118006975179/20000000000000) (590034875937/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/2097152) = (6187/1048576) by norm_num] at h3
  have h4 := trig_dbl (6187/1048576) (49999129639437/50000000000000) (24999564819793/25000000000000) (118006975179/20000000000000) (590034875937/100000000000000) (99996518588049/100000000000000) (49998259294323/50000000000000) (49996518588049/50000000000000) (24998259294323/25000000000000) (590024605033/50000000000000) (236009842031/20000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/1048576) = (6187/524288) by norm_num] at h4
  have h5 := trig_dbl (6187/524288) (49996518588049/50000000000000) (24998259294323/25000000000000) (590024605033/50000000000000) (236009842031/20000000000000) (19997214967401/20000000000000) (49993037419697/50000000000000) (9997214967401/10000000000000) (24993037419697/25000000000000) (471986818127/20000000000000) (1179967045421/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/524288) = (6187/262144) by norm_num] at h5
  have h6 := trig_dbl (6187/262144) (9997214967401/10000000000000) (24993037419697/25000000000000) (471986818127/20000000000000) (1179967045421/50000000000000) (49972153552213/50000000000000) (4997215355699/5000000000000) (24972153552213/25000000000000) (2497215355699/2500000000000) (943710736519/20000000000000) (943710736647/20000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/262144) = (6187/131072) by norm_num] at h6
  have h7 := trig_dbl (6187/131072) (24972153552213/25000000000000) (2497215355699/2500000000000) (943710736519/20000000000000) (943710736647/20000000000000) (6236084530353/6250000000000) (99777352523823/100000000000000) (3111084530353/3125000000000) (49777352523823/50000000000000) (9426595768489/100000000000000) (2356648942893/25000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/131072) = (6187/65536) by norm_num] at h7
  have h8 := trig_dbl (6187/65536) (3111084530353/3125000000000) (49777352523823/50000000000000) (9426595768489/100000000000000) (2356648942893/25000000000000) (99111392819217/100000000000000) (49555696485619/50000000000000) (49111392819217/50000000000000) (24555696485619/25000000000000) (18769239212311/100000000000000) (3753847846569/20000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/65536) = (6187/32768) by norm_num] at h8
  have h9 := trig_dbl (6187/32768) (49111392819217/50000000000000) (24555696485619/25000000000000) (18769239212311/100000000000000) (3753847846569/20000000000000) (96477156185737/100000000000000) (19295431356603/20000000000000) (46477156185737/50000000000000) (9295431356603/10000000000000) (18435669597473/50000000000000) (18435669674709/50000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/32768) = (6187/16384) by norm_num] at h9
  have h10 := trig_dbl (6187/16384) (46477156185737/50000000000000) (9295431356603/10000000000000) (18435669597473/50000000000000) (18435669674709/50000000000000) (17281008376907/20000000000000) (86405044105319/100000000000000) (7281008376907/10000000000000) (36405044105319/50000000000000) (68546999621631/100000000000000) (68547000789707/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/16384) = (6187/8192) by norm_num] at h10
  have h11 := trig_dbl (6187/8192) (7281008376907/10000000000000) (36405044105319/50000000000000) (68546999621631/100000000000000) (68547000789707/100000000000000) (53013082984589/100000000000000) (53013089452409/100000000000000) (3013082984589/50000000000000) (3013089452409/50000000000000) (99818255691387/100000000000000) (19963652696293/20000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(6187/8192) = (6187/4096) by norm_num] at h11
  exact h11
theorem rcbox_2_1 : CERT4 2 (325051/500000) (379857/500000) (127110357361/1000000000000) (1/2) (5/8) (5/4) (3/2) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (1/2) (5/8) (5/4) (3/2) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 32 40 (10131559/15625000) (707106783/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (5/4) (3/2) (61/64) (693528197/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (61/64) _ _ _ _ (693528197/8000000000) cs_2_2_1.1 cs_2_2_1.2 hx2.1 hx2.2
  have t2 := tproj_lb (325051/500000) (379857/500000) 2 (s.re - 1) s.im s.re s.im (10131559/15625000) (707106783/1000000000) _ _ _ _ (1249183/2000000) (3583131/4000000) (4390081/4000000) (135501/100000) (38447294313/125000000000) (799585471089/1000000000000) (358953459893/500000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 32 40 (503267881/1000000000) (577350271/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (5/4) (3/2) (6187/4096) (1099363093/8000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (6187/4096) _ _ _ _ (1099363093/8000000000) cs_3_2_1.1 cs_3_2_1.2 hx3.1 hx3.2
  have t3 := tproj_lb (325051/500000) (379857/500000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (503267881/1000000000) (577350271/1000000000) _ _ _ _ (2217455777777/1000000000000) (1186831197483/500000000000) (-423115530599/250000000000) (-4934743/3200000) (-36629753713/200000000000) (-960982549933/500000000000) (-48615522497/40000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (1/2) (5/8) (3/2) (577350271/1000000000) (127110357361/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)
theorem cs_0_2_2 : ((35553228820571/50000000000000) ≤ Real.cos (1597/2048) ∧ Real.cos (1597/2048) ≤ (35553231499611/50000000000000)) ∧ ((14062533133377/20000000000000) ≤ Real.sin (1597/2048) ∧ Real.sin (1597/2048) ≤ (70312667124213/100000000000000)) := by
  have h0 := trig_base (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (1597/2097152) (24999992751301/25000000000000) (99999971005209/100000000000000) (76150886803/100000000000000) (76150886807/100000000000000) (6249996375651/6250000000000) (99999942010427/100000000000000) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/2097152) = (1597/1048576) by norm_num] at h1
  have h2 := trig_dbl (1597/1048576) (3124996375651/3125000000000) (49999942010427/50000000000000) (76150864723/50000000000000) (30460345891/20000000000000) (49999884020899/50000000000000) (99999768041843/100000000000000) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/1048576) = (1597/524288) by norm_num] at h2
  have h3 := trig_dbl (1597/524288) (24999884020899/25000000000000) (49999768041843/50000000000000) (60920621123/20000000000000) (152301552817/50000000000000) (781242751323/781250000000) (3999962886781/4000000000000) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/524288) = (1597/262144) by norm_num] at h3
  have h4 := trig_dbl (1597/262144) (390617751323/390625000000) (1999962886781/2000000000000) (304601692511/50000000000000) (304601692531/50000000000000) (9999628871181/10000000000000) (19999257742507/20000000000000) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/262144) = (1597/131072) by norm_num] at h4
  have h5 := trig_dbl (1597/131072) (4999628871181/5000000000000) (9999257742507/10000000000000) (60919208027/5000000000000) (609192080313/50000000000000) (49992577699093/50000000000000) (99985155401087/100000000000000) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/131072) = (1597/65536) by norm_num] at h5
  have h6 := trig_dbl (1597/65536) (24992577699093/25000000000000) (49985155401087/50000000000000) (243658745009/10000000000000) (1218293725149/50000000000000) (1561572350113/1562500000000) (99940630418833/100000000000000) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/65536) = (1597/32768) by norm_num] at h6
  have h7 := trig_dbl (1597/32768) (780322350113/781250000000) (49940630418833/50000000000000) (60896601167/1250000000000) (243586404703/5000000000000) (99762662618869/100000000000000) (99762662665219/100000000000000) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/32768) = (1597/16384) by norm_num] at h7
  have h8 := trig_dbl (1597/16384) (49762662618869/50000000000000) (49762662665219/50000000000000) (48659434431/500000000000) (486594344493/5000000000000) (3962116145471/4000000000000) (6190806488831/6250000000000) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/16384) = (1597/8192) by norm_num] at h8
  have h9 := trig_dbl (1597/8192) (1962116145471/2000000000000) (3065806488831/3125000000000) (9685692075259/50000000000000) (19371384175847/100000000000000) (96247494207949/100000000000000) (96247494932053/100000000000000) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/8192) = (1597/4096) by norm_num] at h9
  have h10 := trig_dbl (1597/4096) (46247494207949/50000000000000) (46247494932053/50000000000000) (9502226400463/25000000000000) (1187778306079/3125000000000) (85553228820571/100000000000000) (85553231499611/100000000000000) (35553228820571/50000000000000) (35553231499611/50000000000000) (14062533133377/20000000000000) (70312667124213/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(1597/4096) = (1597/2048) by norm_num] at h10
  exact h10
theorem cs_1_2_2 : ((8218200571499/25000000000000) ≤ Real.cos (2531/2048) ∧ Real.cos (2531/2048) ≤ (16436405416847/50000000000000)) ∧ ((11805307415287/12500000000000) ≤ Real.sin (2531/2048) ∧ Real.sin (2531/2048) ≤ (9444246326981/10000000000000)) := by
  have h0 := trig_base (2531/4194304) (99999981793163/100000000000000) (19999996358633/20000000000000) (60343738707/100000000000000) (6034373871/10000000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (2531/4194304) (99999981793163/100000000000000) (19999996358633/20000000000000) (60343738707/100000000000000) (6034373871/10000000000000) (99999963586329/100000000000000) (49999981793167/50000000000000) (49999963586329/50000000000000) (24999981793167/25000000000000) (1508593193/1250000000000) (120687455447/100000000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/4194304) = (2531/2097152) by norm_num] at h1
  have h2 := trig_dbl (2531/2097152) (49999963586329/50000000000000) (24999981793167/25000000000000) (1508593193/1250000000000) (120687455447/100000000000000) (99999854345369/100000000000000) (9999985434539/10000000000000) (49999854345369/50000000000000) (4999985434539/5000000000000) (241374735093/100000000000000) (60343683777/25000000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/2097152) = (2531/1048576) by norm_num] at h2
  have h3 := trig_dbl (2531/1048576) (49999854345369/50000000000000) (4999985434539/5000000000000) (241374735093/100000000000000) (60343683777/25000000000000) (24999854345581/25000000000000) (99999417382409/100000000000000) (12499854345581/12500000000000) (49999417382409/50000000000000) (120687015973/25000000000000) (482748063923/100000000000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/1048576) = (2531/524288) by norm_num] at h3
  have h4 := trig_dbl (2531/524288) (12499854345581/12500000000000) (49999417382409/50000000000000) (120687015973/25000000000000) (482748063923/100000000000000) (99997669542873/100000000000000) (49998834771607/50000000000000) (49997669542873/50000000000000) (24998834771607/25000000000000) (965484877481/100000000000000) (482742438773/50000000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/524288) = (2531/262144) by norm_num] at h4
  have h5 := trig_dbl (2531/262144) (49997669542873/50000000000000) (24998834771607/25000000000000) (965484877481/100000000000000) (482742438773/50000000000000) (99990678388733/100000000000000) (49995339195049/50000000000000) (49990678388733/50000000000000) (24995339195049/25000000000000) (1930879754117/100000000000000) (1930879754261/100000000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/262144) = (2531/131072) by norm_num] at h5
  have h6 := trig_dbl (2531/131072) (49990678388733/50000000000000) (24995339195049/25000000000000) (1930879754117/100000000000000) (1930879754261/100000000000000) (99962717030629/100000000000000) (99962717036089/100000000000000) (49962717030629/50000000000000) (49962717036089/50000000000000) (772207910363/20000000000000) (3861039552209/100000000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/131072) = (2531/65536) by norm_num] at h6
  have h7 := trig_dbl (2531/65536) (49962717030629/50000000000000) (49962717036089/50000000000000) (772207910363/20000000000000) (3861039552209/100000000000000) (24962730930827/25000000000000) (24962730936283/25000000000000) (12462730930827/12500000000000) (12462730936283/12500000000000) (1543264212571/20000000000000) (7716321064487/100000000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/65536) = (2531/32768) by norm_num] at h7
  have h8 := trig_dbl (2531/32768) (12462730930827/12500000000000) (12462730936283/12500000000000) (1543264212571/20000000000000) (7716321064487/100000000000000) (49702291921341/50000000000000) (99404583929719/100000000000000) (24702291921341/25000000000000) (49404583929719/50000000000000) (15386629309157/100000000000000) (3846657329787/25000000000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/32768) = (2531/16384) by norm_num] at h8
  have h9 := trig_dbl (2531/16384) (24702291921341/25000000000000) (49404583929719/50000000000000) (15386629309157/100000000000000) (3846657329787/25000000000000) (97632516186743/100000000000000) (48816258265373/50000000000000) (47632516186743/50000000000000) (23816258265373/25000000000000) (1520340035521/5000000000000) (30406800783733/100000000000000) h8.1 h8.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/16384) = (2531/8192) by norm_num] at h9
  have h10 := trig_dbl (2531/8192) (47632516186743/50000000000000) (23816258265373/25000000000000) (1520340035521/5000000000000) (30406800783733/100000000000000) (90754263931213/100000000000000) (11344283155259/12500000000000) (40754263931213/50000000000000) (5094283155259/6250000000000) (11586819416209/20000000000000) (57934097639131/100000000000000) h9.1 h9.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/8192) = (2531/4096) by norm_num] at h10
  have h11 := trig_dbl (2531/4096) (40754263931213/50000000000000) (5094283155259/6250000000000) (11586819416209/20000000000000) (57934097639131/100000000000000) (33218200571499/50000000000000) (66436405416847/100000000000000) (8218200571499/25000000000000) (16436405416847/50000000000000) (11805307415287/12500000000000) (9444246326981/10000000000000) h10.1 h10.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(2531/4096) = (2531/2048) by norm_num] at h11
  exact h11
theorem rcbox_2_2 : CERT4 2 (77013/100000) (63773/100000) (702363081/2500000000) (5/8) (3/4) (1) (5/4) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (5/8) (3/4) (1) (5/4) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 40 48 (148650889/250000000) (648419779/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (1) (5/4) (1597/2048) (346595279/4000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (1597/2048) _ _ _ _ (346595279/4000000000) cs_0_2_2.1 cs_0_2_2.2 hx2.1 hx2.2
  have t2 := tproj_lb (77013/100000) (63773/100000) 2 (s.re - 1) s.im s.re s.im (148650889/250000000) (648419779/1000000000) _ _ _ _ (55829/160000) (60463/100000) (14873/16000) (961449/800000) (217878170491/1000000000000) (7163183491/12500000000) (470291485031/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 40 48 (54836417/125000000) (125816971/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (1) (5/4) (2531/2048) (54970207/400000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (2531/2048) _ _ _ _ (54970207/400000000) cs_1_2_2.1 cs_1_2_2.2 hx3.1 hx3.2
  have t3 := tproj_lb (77013/100000) (63773/100000) 3 ((s.re - 1)/2 + 3 + (s.re^2 - s.re - s.im^2)/(12*3)) (s.im/2 + (2*s.re*s.im - s.im)/(12*3)) s.re s.im (54836417/125000000) (125816971/250000000) _ _ _ _ (1225422328559/500000000000) (2598373107639/1000000000000) (-711012196181/500000000000) (-633541460503/500000000000) (234426361577/500000000000) (-1538417302463/1000000000000) (-538277502631/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3]
  · exact K_box4 3 (by norm_num) s.re s.im (5/8) (3/4) (5/4) (125816971/250000000) (702363081/2500000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ3.2 (by norm_num)

end EM

#print axioms EM.rcbox_1_4
#print axioms EM.rcbox_2_0
#print axioms EM.rcbox_2_1
#print axioms EM.rcbox_2_2
