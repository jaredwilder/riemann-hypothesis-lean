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

theorem r2_identity {s : ℂ} (hs : 1 < s.re) :
    (1 - 2 ^ (1 - s)) * riemannZeta s = ∑' n : ℕ, (-1 : ℂ) ^ n / ((n : ℂ) + 1) ^ s := by
  sorry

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

theorem dirichlet_eta_factor_pos {x : ℝ} (hx : 1 < x) : 0 < 1 - (2:ℝ) ^ (1 - x) := by
  have : (2:ℝ) ^ (1 - x) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  linarith

#print axioms dirichlet_eta_real
#print axioms dirichlet_eta_pos
#print axioms dirichlet_eta_factor_pos
