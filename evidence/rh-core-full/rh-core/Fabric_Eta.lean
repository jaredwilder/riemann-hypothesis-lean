import Mathlib

open Complex



noncomputable def etaSeries (s : ℂ) : ℂ := ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s

theorem etaSeries_summable {s : ℂ} (hs : 1 < s.re) :
    Summable (fun n : ℕ => (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s) := by
  have h1 : Summable (fun n : ℕ => 1 / (n : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
  have h2 : Summable (fun n : ℕ => 1 / ((n + 1 : ℕ) : ℂ) ^ s) := (summable_nat_add_iff 1).mpr h1
  have h3 : Summable (fun n : ℕ => ‖1 / ((n + 1 : ℕ) : ℂ) ^ s‖) := summable_norm_iff.mpr h2
  have key : ∀ n : ℕ, ‖(-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s‖ = ‖1 / ((n + 1 : ℕ) : ℂ) ^ s‖ := by
    intro n
    push_cast
    simp [norm_div, norm_pow]
  apply Summable.of_norm
  exact Summable.of_nonneg_of_le (fun n => norm_nonneg _) (fun n => (key n).le) h3



set_option maxHeartbeats 1000000

theorem r2_even_split {s : ℂ} (k : ℕ) :
    1 / ((2 * k : ℕ) : ℂ) ^ s = (1 / (2 : ℂ) ^ s) * (1 / (k : ℂ) ^ s) := by
  have h : ((2 * k : ℕ) : ℂ) = ((2 : ℕ) : ℂ) * (k : ℂ) := by simp
  have h2 : ((2 : ℕ) : ℂ) = (2 : ℂ) := by norm_num
  rw [h, Complex.natCast_mul_natCast_cpow, h2]
  simp only [one_div, mul_inv]

theorem r2_identity {s : ℂ} (hs : 1 < s.re) :
    (1 - 2 ^ (1 - s)) * riemannZeta s = ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s := by
  have hs0 : s ≠ 0 := by
    intro h
    rw [h] at hs
    norm_num at hs
  have hf : Summable (fun m : ℕ => 1 / (m : ℂ) ^ s) := Complex.summable_one_div_nat_cpow.mpr hs
  have hz : riemannZeta s = ∑' m : ℕ, 1 / (m : ℂ) ^ s := zeta_eq_tsum_one_div_nat_cpow hs
  have hG : Summable (fun m : ℕ => (-1 : ℂ) ^ (m + 1) * (1 / (m : ℂ) ^ s)) := by
    apply Summable.of_norm
    exact Summable.of_nonneg_of_le (fun m => norm_nonneg _)
      (fun m => le_of_eq (by simp [norm_mul])) (summable_norm_iff.mpr hf)
  -- eta as a sum over m with G m = (-1)^(m+1) * f m
  have hEta : ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s
      = ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (1 / (m : ℂ) ^ s) := by
    rw [hG.tsum_eq_zero_add]
    have h0 : (-1 : ℂ) ^ (0 + 1) * (1 / ((0 : ℕ) : ℂ) ^ s) = 0 := by
      simp [Complex.zero_cpow hs0]
    rw [h0, zero_add]
    refine tsum_congr (fun n => ?_)
    push_cast
    ring
  have inj2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simp only at h; omega
  have inj2' : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp only at h; omega
  have hev : Summable (fun k : ℕ => 1 / ((2 * k : ℕ) : ℂ) ^ s) :=
    hf.comp_injective (i := fun k : ℕ => 2 * k) inj2
  have hod : Summable (fun k : ℕ => 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s) :=
    hf.comp_injective (i := fun k : ℕ => 2 * k + 1) inj2'
  have hZ : ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℂ) ^ s + ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s
      = ∑' m : ℕ, 1 / (m : ℂ) ^ s :=
    tsum_even_add_odd (f := fun m : ℕ => 1 / (m : ℂ) ^ s) hev hod
  have hGe : Summable (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1) * (1 / ((2 * k : ℕ) : ℂ) ^ s)) :=
    hG.comp_injective (i := fun k : ℕ => 2 * k) inj2
  have hGo : Summable (fun k : ℕ => (-1 : ℂ) ^ (2 * k + 1 + 1) * (1 / ((2 * k + 1 : ℕ) : ℂ) ^ s)) :=
    hG.comp_injective (i := fun k : ℕ => 2 * k + 1) inj2'
  have hsplit : ∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1) * (1 / ((2 * k : ℕ) : ℂ) ^ s)
      + ∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1 + 1) * (1 / ((2 * k + 1 : ℕ) : ℂ) ^ s)
      = ∑' m : ℕ, (-1 : ℂ) ^ (m + 1) * (1 / (m : ℂ) ^ s) :=
    tsum_even_add_odd (f := fun m : ℕ => (-1 : ℂ) ^ (m + 1) * (1 / (m : ℂ) ^ s)) hGe hGo
  have hev_sign : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k + 1) = -1 := fun k => by
    rw [pow_succ, pow_mul]; norm_num
  have hod_sign : ∀ k : ℕ, (-1 : ℂ) ^ (2 * k + 1 + 1) = 1 := fun k => by
    rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pow_mul]; norm_num
  have hA : ∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1) * (1 / ((2 * k : ℕ) : ℂ) ^ s)
      = -∑' k : ℕ, 1 / ((2 * k : ℕ) : ℂ) ^ s := by
    rw [← tsum_neg]
    exact tsum_congr (fun k => by rw [hev_sign]; ring)
  have hB : ∑' k : ℕ, (-1 : ℂ) ^ (2 * k + 1 + 1) * (1 / ((2 * k + 1 : ℕ) : ℂ) ^ s)
      = ∑' k : ℕ, 1 / ((2 * k + 1 : ℕ) : ℂ) ^ s :=
    tsum_congr (fun k => by rw [hod_sign]; ring)
  rw [hA, hB] at hsplit
  have hE : ∑' k : ℕ, 1 / ((2 * k : ℕ) : ℂ) ^ s = (1 / (2 : ℂ) ^ s) * ∑' m : ℕ, 1 / (m : ℂ) ^ s := by
    rw [tsum_congr (fun k => r2_even_split (s := s) k), tsum_mul_left]
  have hpow : (2 : ℂ) ^ (1 - s) = 2 * (1 / (2 : ℂ) ^ s) := by
    rw [Complex.cpow_sub (x := (2 : ℂ)) (1 : ℂ) s two_ne_zero, Complex.cpow_one]
    ring
  rw [hz, hpow, hEta]
  linear_combination (-1 : ℂ) * hZ + 2 * hE + hsplit



theorem eta_term_cast (x : ℝ) (n : ℕ) :
    (((-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ x : ℝ) : ℂ) = (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ (x : ℂ) := by
  have hp : (0:ℝ) ≤ (n:ℝ) + 1 := by positivity
  have := Complex.ofReal_cpow hp x
  rw [Complex.ofReal_div, Complex.ofReal_pow, this]
  push_cast
  rfl

theorem one_lt_re_ofReal {x : ℝ} (hx : 1 < x) : 1 < ((x : ℂ)).re := by
  rw [Complex.ofReal_re]; exact hx

theorem dirichlet_eta_real {x : ℝ} (hx : 1 < x) :
    (1 - (((2 : ℝ) ^ (1 - x) : ℝ) : ℂ)) * riemannZeta (x : ℂ)
      = ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ x : ℝ) : ℂ) := by
  have h := r2_identity (s := (x : ℂ)) (one_lt_re_ofReal hx)
  have e : (2 : ℂ) ^ (1 - (x : ℂ)) = (((2 : ℝ) ^ (1 - x) : ℝ) : ℂ) := by
    have := Complex.ofReal_cpow (x := 2) (by norm_num) (1 - x)
    rw [this]; push_cast; rfl
  have et : ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ (x : ℂ)
      = ((∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ x : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    exact tsum_congr (fun n => (eta_term_cast x n).symm)
  rw [e, et] at h
  exact h

theorem eta_summable_real {x : ℝ} (hx : 1 < x) :
    Summable (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ x) := by
  have h := etaSeries_summable (one_lt_re_ofReal hx)
  have h2 : Summable (fun n : ℕ => (((-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ x : ℝ) : ℂ)) :=
    h.congr (fun n => (eta_term_cast x n).symm)
  exact Complex.summable_ofReal.mp h2

theorem eta_pair_pos {x : ℝ} (hx : 1 < x) (k : ℕ) :
    0 < (-1 : ℝ) ^ (2 * k) / (((2 * k : ℕ) : ℝ) + 1) ^ x
      + (-1 : ℝ) ^ (2 * k + 1) / (((2 * k + 1 : ℕ) : ℝ) + 1) ^ x := by
  have e1 : (-1 : ℝ) ^ (2 * k) = 1 := by rw [pow_mul]; norm_num
  have e2 : (-1 : ℝ) ^ (2 * k + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have ea : ((2 * k : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 1 := by push_cast; ring
  have eb : ((2 * k + 1 : ℕ) : ℝ) + 1 = 2 * (k : ℝ) + 2 := by push_cast; ring
  rw [e1, e2, ea, eb]
  have k0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have a : (0 : ℝ) < 2 * (k : ℝ) + 1 := by linarith
  have lt : (2 * (k : ℝ) + 1) ^ x < (2 * (k : ℝ) + 2) ^ x :=
    Real.rpow_lt_rpow a.le (by linarith) (by linarith)
  have p : 0 < (2 * (k : ℝ) + 1) ^ x := Real.rpow_pos_of_pos a x
  have h := one_div_lt_one_div_of_lt p lt
  rw [one_div, one_div] at h
  rw [neg_div, ← sub_eq_add_neg]
  simp only [one_div]
  linarith

theorem tsum_pos_of_pairs (f : ℕ → ℝ) (hs : Summable f) (h : ∀ k : ℕ, 0 < f (2 * k) + f (2 * k + 1)) :
    0 < ∑' n : ℕ, f n := by
  have inj2 : Function.Injective (fun k : ℕ => 2 * k) := fun a b h => by simp only at h; omega
  have inj2' : Function.Injective (fun k : ℕ => 2 * k + 1) := fun a b h => by simp only at h; omega
  have hev : Summable (fun k : ℕ => f (2 * k)) := hs.comp_injective inj2
  have hod : Summable (fun k : ℕ => f (2 * k + 1)) := hs.comp_injective inj2'
  have h1 : ∑' k : ℕ, f (2 * k) + ∑' k : ℕ, f (2 * k + 1) = ∑' n : ℕ, f n := tsum_even_add_odd hev hod
  have h2 : ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) = ∑' k : ℕ, f (2 * k) + ∑' k : ℕ, f (2 * k + 1) :=
    Summable.tsum_add hev hod
  have h3 : 0 < ∑' k : ℕ, (f (2 * k) + f (2 * k + 1)) :=
    (hev.add hod).tsum_pos (fun k => (h k).le) 0 (h 0)
  linarith

theorem dirichlet_eta_pos {x : ℝ} (hx : 1 < x) :
    0 < ∑' n : ℕ, (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ x :=
  tsum_pos_of_pairs (fun n : ℕ => (-1 : ℝ) ^ n / ((n : ℝ) + 1) ^ x) (eta_summable_real hx)
    (fun k => eta_pair_pos hx k)

theorem dirichlet_eta_factor_pos {x : ℝ} (hx : 1 < x) : 0 < 1 - (2:ℝ) ^ (1 - x) := by
  have : (2:ℝ) ^ (1 - x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

#print axioms dirichlet_eta_real
#print axioms dirichlet_eta_pos
#print axioms dirichlet_eta_factor_pos
