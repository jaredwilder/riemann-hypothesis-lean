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

/-- Period reduction: an enclosure at a rational r near x - 2πm gives one at x. -/
theorem trig_reduce (x r c0 c1 s0 s1 δ : ℝ) (m : ℕ)
    (h : (c0 ≤ Real.cos r ∧ Real.cos r ≤ c1) ∧ (s0 ≤ Real.sin r ∧ Real.sin r ≤ s1))
    (hlo : r - δ ≤ x - m * (2 * (3141593/1000000))) (hhi : x - m * (2 * (3141592/1000000)) ≤ r + δ) :
    (c0 - δ ≤ Real.cos x ∧ Real.cos x ≤ c1 + δ) ∧ (s0 - δ ≤ Real.sin x ∧ Real.sin x ≤ s1 + δ) := by
  have p1 := Real.pi_gt_d6
  have p2 := Real.pi_lt_d6
  norm_num at p1 p2
  have hm : (0:ℝ) ≤ m := Nat.cast_nonneg m
  have a1 : r - δ ≤ x - m * (2 * Real.pi) := by nlinarith
  have a2 : x - m * (2 * Real.pi) ≤ r + δ := by nlinarith
  have hs := trig_shift (x - m * (2 * Real.pi)) r c0 c1 s0 s1 δ h.1 h.2 a1 a2
  rw [Real.cos_sub_nat_mul_two_pi, Real.sin_sub_nat_mul_two_pi] at hs
  exact hs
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
theorem cs_5_34_11 : ((-981505593/1000000000) ≤ Real.cos (39393/4096) ∧ Real.cos (39393/4096) ≤ (-981456889/1000000000)) ∧ ((-47920709/250000000) ≤ Real.sin (39393/4096) ∧ Real.sin (39393/4096) ≤ (-95711339/500000000)) := by
  have h0 := trig_base (42678357/1638400000) (199932141/200000000) (499830377/500000000) (3255729/125000000) (26045881/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (42678357/1638400000) (199932141/200000000) (499830377/500000000) (3255729/125000000) (26045881/1000000000) (39972861/40000000) (124915203/125000000) (19972861/20000000) (62415203/62500000) (52073989/1000000000) (52074091/1000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(42678357/1638400000) = (42678357/819200000) by norm_num] at h1
  have h2 := trig_dbl (42678357/819200000) (19972861/20000000) (62415203/62500000) (52073989/1000000000) (52074091/1000000000) (997287941/1000000000) (997288337/1000000000) (497287941/500000000) (497288337/500000000) (52003327/500000000) (104006879/1000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(42678357/819200000) = (42678357/409600000) by norm_num] at h2
  have h3 := trig_dbl (42678357/409600000) (497287941/500000000) (497288337/500000000) (52003327/500000000) (104006879/1000000000) (197836237/200000000) (989182761/1000000000) (97836237/100000000) (489182761/500000000) (206885019/1000000000) (808147/3906250) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(42678357/409600000) = (42678357/204800000) by norm_num] at h3
  have h4 := trig_dbl (42678357/204800000) (97836237/100000000) (489182761/500000000) (206885019/1000000000) (808147/3906250) (957192927/1000000000) (191439819/200000000) (457192927/500000000) (91439819/100000000) (80963407/200000000) (404819539/1000000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(42678357/204800000) = (42678357/102400000) by norm_num] at h4
  have h5 := trig_dbl (42678357/102400000) (457192927/500000000) (91439819/100000000) (80963407/200000000) (404819539/1000000000) (836101489/1000000000) (16722481/20000000) (336101489/500000000) (6722481/10000000) (37015897/50000000) (185083127/250000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(42678357/102400000) = (42678357/51200000) by norm_num] at h5
  have h6 := trig_dbl (42678357/51200000) (336101489/500000000) (6722481/10000000) (37015897/50000000) (185083127/250000000) (451856843/1000000000) (112979377/250000000) (-48143157/500000000) (-12020623/125000000) (995287847/1000000000) (248843561/250000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(42678357/51200000) = (42678357/25600000) by norm_num] at h6
  have h7 := trig_dbl (42678357/25600000) (-48143157/500000000) (-12020623/125000000) (995287847/1000000000) (248843561/250000000) (1155963/125000000) (1854211/200000000) (-61344037/62500000) (-98145789/100000000) (-38336367/200000000) (-191423679/1000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(42678357/25600000) = (42678357/12800000) by norm_num] at h7
  have hr := trig_reduce (39393/4096) (42678357/12800000) (-61344037/62500000) (-98145789/100000000) (-38336367/200000000) (-191423679/1000000000) (1001/1000000000) 1 h7 (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr.1.1, hr.1.2, hr.2.1, hr.2.2]
theorem cs_6_34_11 : ((-893966423/1000000000) ≤ Real.cos (15609/1024) ∧ Real.cos (15609/1024) ≤ (-893902949/1000000000)) ∧ ((5601451/12500000) ≤ Real.sin (15609/1024) ∧ Real.sin (15609/1024) ≤ (448261377/1000000000)) := by
  have h0 := trig_base (8565741/409600000) (249945331/250000000) (199956269/200000000) (20910919/1000000000) (1045547/50000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (8565741/409600000) (249945331/250000000) (199956269/200000000) (20910919/1000000000) (1045547/50000000) (199912539/200000000) (499781369/500000000) (99912539/100000000) (249781369/250000000) (10453173/250000000) (163331/3906250) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8565741/409600000) = (8565741/204800000) by norm_num] at h1
  have h2 := trig_dbl (8565741/204800000) (99912539/100000000) (249781369/250000000) (10453173/250000000) (163331/3906250) (124781443/125000000) (998251717/1000000000) (62281443/62500000) (498251717/500000000) (20888061/250000000) (4177617/50000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8565741/204800000) = (8565741/102400000) by norm_num] at h2
  have h3 := trig_dbl (8565741/102400000) (62281443/62500000) (498251717/500000000) (20888061/250000000) (4177617/50000000) (248254601/250000000) (496509547/500000000) (123254601/125000000) (246509547/250000000) (83260069/500000000) (41630097/250000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8565741/102400000) = (8565741/51200000) by norm_num] at h3
  have h4 := trig_dbl (8565741/51200000) (123254601/125000000) (246509547/250000000) (83260069/500000000) (41630097/250000000) (486134293/500000000) (972271309/1000000000) (236134293/250000000) (472271309/500000000) (32838997/100000000) (82097731/250000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8565741/51200000) = (8565741/25600000) by norm_num] at h4
  have h5 := trig_dbl (8565741/25600000) (236134293/250000000) (472271309/500000000) (32838997/100000000) (82097731/250000000) (892150469/1000000000) (446080379/500000000) (392150469/500000000) (196080379/250000000) (620353067/1000000000) (620358447/1000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8565741/25600000) = (8565741/12800000) by norm_num] at h5
  have h6 := trig_dbl (8565741/12800000) (392150469/500000000) (196080379/250000000) (620353067/1000000000) (620358447/1000000000) (615127961/1000000000) (615160241/1000000000) (115127961/500000000) (115160241/500000000) (121635873/125000000) (243280239/250000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8565741/12800000) = (8565741/6400000) by norm_num] at h6
  have h7 := trig_dbl (8565741/6400000) (115127961/500000000) (115160241/500000000) (121635873/125000000) (243280239/250000000) (53017789/1000000000) (2121901/40000000) (-446982211/500000000) (-17878099/20000000) (448118081/1000000000) (28016211/62500000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(8565741/6400000) = (8565741/3200000) by norm_num] at h7
  have hr := trig_reduce (15609/1024) (8565741/3200000) (-446982211/500000000) (-17878099/20000000) (448118081/1000000000) (28016211/62500000) (2001/1000000000) 2 h7 (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr.1.1, hr.1.2, hr.2.1, hr.2.2]
theorem cs_7_34_11 : ((9265152499311/10000000000000) ≤ Real.cos (39393/2048) ∧ Real.cos (39393/2048) ≤ (46335322909029/50000000000000)) ∧ ((7514924241357/20000000000000) ≤ Real.sin (39393/2048) ∧ Real.sin (39393/2048) ≤ (37627555123221/100000000000000)) := by
  have h := trig_dbl (39393/4096) (-981505593/1000000000) (-981456889/1000000000) (-47920709/250000000) (-95711339/500000000) (19265152499311/20000000000000) (96335322909029/100000000000000) (9265152499311/10000000000000) (46335322909029/50000000000000) (7514924241357/20000000000000) (37627555123221/100000000000000) cs_5_34_11.1 cs_5_34_11.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(39393/4096) = (39393/2048) by norm_num] at h
  exact h
theorem cs_8_34_11 : ((-188559659/200000000) ≤ Real.cos (22867/1024) ∧ Real.cos (22867/1024) ≤ (-942700031/1000000000)) ∧ ((-166823539/500000000) ≤ Real.sin (22867/1024) ∧ Real.sin (22867/1024) ≤ (-166668613/500000000)) := by
  have h0 := trig_base (11140799/409600000) (124953759/125000000) (99963013/100000000) (13597917/500000000) (6798973/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (11140799/409600000) (124953759/125000000) (99963013/100000000) (13597917/500000000) (6798973/250000000) (24981507/25000000) (999260397/1000000000) (12481507/12500000) (499260397/500000000) (27185773/500000000) (54371667/1000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11140799/409600000) = (11140799/204800000) by norm_num] at h1
  have h2 := trig_dbl (11140799/204800000) (12481507/12500000) (499260397/500000000) (27185773/500000000) (54371667/1000000000) (249260827/250000000) (997043777/1000000000) (124260827/125000000) (497043777/500000000) (108582213/1000000000) (108582481/1000000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11140799/204800000) = (11140799/102400000) by norm_num] at h2
  have h3 := trig_dbl (11140799/102400000) (124260827/125000000) (497043777/500000000) (108582213/1000000000) (108582481/1000000000) (4941041/5000000) (494105033/500000000) (2441041/2500000) (244105033/250000000) (215880249/1000000000) (107940493/500000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11140799/102400000) = (11140799/51200000) by norm_num] at h3
  have h4 := trig_dbl (11140799/51200000) (2441041/2500000) (244105033/250000000) (215880249/1000000000) (107940493/500000000) (476694493/500000000) (38135851/40000000) (226694493/250000000) (18135851/20000000) (421578031/1000000000) (210790541/500000000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11140799/51200000) = (11140799/25600000) by norm_num] at h4
  have h5 := trig_dbl (11140799/25600000) (226694493/250000000) (18135851/20000000) (421578031/1000000000) (210790541/500000000) (82224629/100000000) (822272729/1000000000) (32224629/50000000) (322272729/500000000) (764555343/1000000000) (764573169/1000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11140799/25600000) = (11140799/12800000) by norm_num] at h5
  have h6 := trig_dbl (11140799/12800000) (32224629/50000000) (322272729/500000000) (764555343/1000000000) (764573169/1000000000) (83074137/200000000) (811404/1953125) (-16925863/100000000) (-330317/1953125) (985500491/1000000000) (985604327/1000000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11140799/12800000) = (11140799/6400000) by norm_num] at h6
  have h7 := trig_dbl (11140799/6400000) (-16925863/100000000) (-330317/1953125) (985500491/1000000000) (985604327/1000000000) (28602353/1000000000) (7162121/250000000) (-471397647/500000000) (-117837879/125000000) (-333644077/1000000000) (-333340227/1000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(11140799/6400000) = (11140799/3200000) by norm_num] at h7
  have hr := trig_reduce (22867/1024) (11140799/3200000) (-471397647/500000000) (-117837879/125000000) (-333644077/1000000000) (-333340227/1000000000) (3001/1000000000) 3 h7 (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr.1.1, hr.1.2, hr.2.1, hr.2.2]
theorem cs_9_34_11 : ((192636749/200000000) ≤ Real.cos (101829/4096) ∧ Real.cos (101829/4096) ≤ (192656833/200000000)) ∧ ((-268844487/1000000000) ≤ Real.sin (101829/4096) ∧ Real.sin (101829/4096) ≤ (-67117751/250000000)) := by
  have h0 := trig_base (76941321/3276800000) (499862157/500000000) (499862173/500000000) (11739227/500000000) (11739243/500000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have h1 := trig_dbl (76941321/3276800000) (499862157/500000000) (499862173/500000000) (11739227/500000000) (11739243/500000000) (7808193/7812500) (15616387/15625000) (3901943/3906250) (7803887/7812500) (23471981/500000000) (46944029/1000000000) h0.1 h0.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/3276800000) = (76941321/1638400000) by norm_num] at h1
  have h2 := trig_dbl (76941321/1638400000) (3901943/3906250) (7803887/7812500) (23471981/500000000) (46944029/1000000000) (997796031/1000000000) (15590567/15625000) (497796031/500000000) (7778067/7812500) (93784403/1000000000) (1875691/20000000) h1.1 h1.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/1638400000) = (76941321/819200000) by norm_num] at h2
  have h3 := trig_dbl (76941321/819200000) (497796031/500000000) (7778067/7812500) (93784403/1000000000) (1875691/20000000) (991203553/1000000000) (495602289/500000000) (491203553/500000000) (245602289/250000000) (93371007/500000000) (46685601/250000000) h2.1 h2.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/819200000) = (76941321/409600000) by norm_num] at h3
  have h4 := trig_dbl (76941321/409600000) (491203553/500000000) (245602289/250000000) (93371007/500000000) (46685601/250000000) (965123721/1000000000) (3860511/4000000) (465123721/500000000) (1860511/2000000) (366913363/1000000000) (22932181/62500000) h3.1 h3.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/409600000) = (76941321/204800000) by norm_num] at h4
  have h5 := trig_dbl (76941321/204800000) (465123721/500000000) (1860511/2000000) (366913363/1000000000) (22932181/62500000) (865360303/1000000000) (13521489/15625000) (365360303/500000000) (5708989/7812500) (341320217/500000000) (682649201/1000000000) h4.1 h4.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/204800000) = (76941321/102400000) by norm_num] at h5
  have h6 := trig_dbl (76941321/102400000) (365360303/500000000) (5708989/7812500) (341320217/500000000) (682649201/1000000000) (133488151/250000000) (133499107/250000000) (8488151/125000000) (8499107/125000000) (997638863/1000000000) (124711577/125000000) h5.1 h5.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/102400000) = (76941321/51200000) by norm_num] at h6
  have h7 := trig_dbl (76941321/51200000) (8488151/125000000) (8499107/125000000) (997638863/1000000000) (124711577/125000000) (4611117/1000000000) (4623029/1000000000) (-495388883/500000000) (-495376971/500000000) (135489749/1000000000) (135671941/1000000000) h6.1 h6.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/51200000) = (76941321/25600000) by norm_num] at h7
  have h8 := trig_dbl (76941321/25600000) (-495388883/500000000) (-495376971/500000000) (135489749/1000000000) (135671941/1000000000) (981593373/1000000000) (490820291/500000000) (481593373/500000000) (240820291/250000000) (-134420743/500000000) (-53694801/200000000) h7.1 h7.2 (Or.inl ⟨by norm_num, by norm_num, by norm_num⟩) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [show (2:ℝ)*(76941321/25600000) = (76941321/12800000) by norm_num] at h8
  have hr := trig_reduce (101829/4096) (76941321/12800000) (481593373/500000000) (240820291/250000000) (-134420743/500000000) (-53694801/200000000) (3001/1000000000) 3 h8 (by norm_num) (by norm_num)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;> linarith [hr.1.1, hr.1.2, hr.2.1, hr.2.2]
set_option maxHeartbeats 4000000 in
theorem rcbox_34_11 : CERT4 5 (835729/1000000) (548959/1000000) (1397884711383/1000000000000) (37/64) (19/32) (277/20) (139/10) := by
  unfold CERT4
  intro s h1 h2 h3 h4
  have hq := box_quad s.re s.im (37/64) (19/32) (277/20) (139/10) (by norm_num) h1 h2 (by norm_num) h3 h4
  have hρ2 := rpowN_encl 2 (by norm_num) s.re 37 38 (8282729/12500000) (167458441/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx2 := phase_boundN 2 (6931471803/10000000000) (6931471808/10000000000) log2_encl s.im (277/20) (139/10) (39393/4096) (1734319347/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc2 := trig_shift (s.im * Real.log ((2:ℕ):ℝ)) (39393/4096) _ _ _ _ (1734319347/100000000000) cs_5_34_11.1 cs_5_34_11.2 hx2.1 hx2.2
  have t2 := tproj_lb (835729/1000000) (548959/1000000) 2 (s.re - 1) s.im s.re s.im (8282729/12500000) (167458441/250000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (-1820655419603/250000000000) (-9906349861/4000000000) (-6537047794363/1000000000000) hρ2 (by norm_num) hc2.1 hc2.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ3 := rpowN_encl 3 (by norm_num) s.re 37 38 (104169181/200000000) (66232979/125000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx3 := phase_boundN 3 (10986122883/10000000000) (10986122890/10000000000) log3n_encl s.im (277/20) (139/10) (15609/1024) (137733773/5000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc3 := trig_shift (s.im * Real.log ((3:ℕ):ℝ)) (15609/1024) _ _ _ _ (137733773/5000000000) cs_6_34_11.1 cs_6_34_11.2 hx3.1 hx3.2
  have t3 := tproj_lb (835729/1000000) (548959/1000000) 3 (s.re - 1) s.im s.re s.im (104169181/200000000) (66232979/125000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (-6718766579123/1000000000000) (2480909272223/500000000000) (-930943218279/1000000000000) hρ3 (by norm_num) hc3.1 hc3.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ4 := rpowN_encl 4 (by norm_num) s.re 37 38 (439063039/1000000000) (44867727/100000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx4 := phase_boundN 4 (13862943606/10000000000) (13862943616/10000000000) log4_encl s.im (277/20) (139/10) (39393/2048) (1734319347/50000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc4 := trig_shift (s.im * Real.log ((4:ℕ):ℝ)) (39393/2048) _ _ _ _ (1734319347/50000000000) cs_7_34_11.1 cs_7_34_11.2 hx4.1 hx4.2
  have t4 := tproj_lb (835729/1000000) (548959/1000000) 4 (s.re - 1) s.im s.re s.im (439063039/1000000000) (44867727/100000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (6466213178067/1000000000000) (1005944123169/250000000000) (921153348783/200000000000) hρ4 (by norm_num) hc4.1 hc4.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ5 := rpowN_encl 5 (by norm_num) s.re 37 38 (384579879/1000000000) (394373721/1000000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx5 := phase_boundN 5 (16094379118/10000000000) (16094379131/10000000000) log5n_encl s.im (277/20) (139/10) (22867/1024) (4033960907/100000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc5 := trig_shift (s.im * Real.log ((5:ℕ):ℝ)) (22867/1024) _ _ _ _ (4033960907/100000000000) cs_8_34_11.1 cs_8_34_11.2 hx5.1 hx5.2
  have t5 := tproj_lb (835729/1000000) (548959/1000000) 5 (s.re - 1) s.im s.re s.im (384579879/1000000000) (394373721/1000000000) _ _ _ _ (2320162873/320000000) (1166562431/160000000) (1887657799/160000000) (3791432057/320000000) (-3584036698063/500000000000) (-4431078482027/1000000000000) (-571800085829/125000000000) hρ5 (by norm_num) hc5.1 hc5.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hρ6 := rpowN_encl 6 (by norm_num) s.re 37 38 (345122039/1000000000) (88730171/250000000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by push_cast; linarith) (by push_cast; linarith)
  have hx6 := phase_boundN 6 (17917594686/10000000000) (17917594698/10000000000) log6_encl s.im (277/20) (139/10) (101829/4096) (8972185419/200000000000) h3 h4 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hc6 := trig_shift (s.im * Real.log ((6:ℕ):ℝ)) (101829/4096) _ _ _ _ (8972185419/200000000000) cs_9_34_11.1 cs_9_34_11.2 hx6.1 hx6.2
  have t6 := tproj_lb (835729/1000000) (548959/1000000) 6 ((s.re - 1)/2 + 6 + (s.re^2 - s.re - s.im^2)/(12*6)) (s.im/2 + (2*s.re*s.im - s.im)/(12*6)) s.re s.im (345122039/1000000000) (88730171/250000000) _ _ _ _ (256425667413/40000000000) (6450402587371/1000000000000) (255917004563/62500000000) (516948254651/125000000000) (2943519268523/500000000000) (-162169466291/125000000000) (1584000688617/1000000000000) hρ6 (by norm_num) hc6.1 hc6.2 ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ ⟨by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2], by linarith [hq.1.1, hq.1.2, hq.2.1.1, hq.2.1.2, hq.2.2.1, hq.2.2.2]⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine ⟨?_, ?_⟩
  · simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.reduceAdd, Nat.cast_ofNat, tproj_one]
    linarith [t2, t3, t4, t5, t6]
  · exact K_box4 6 (by norm_num) s.re s.im (37/64) (19/32) (139/10) (88730171/250000000) (1397884711383/1000000000000) (by norm_num) h1 h2 (by norm_num) (by linarith) h4 hρ6.2 (by norm_num)

end EM

#print axioms EM.rcbox_34_11
