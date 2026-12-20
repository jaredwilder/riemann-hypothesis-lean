import Mathlib

/-! ON THE ACTUAL CLOSE (10-28, Frontier Formalizer): one direction of the bridge between Robin's inequality and the
Lagarias inequality, for EVERY n. Robin (1984): RH <-> sigma(n) < e^gamma n log log n for all n >= 5041. Lagarias (2002):
RH <-> Lag n for all n >= 1. Here: Robin's bound for n >= 5041, plus the finite check n <= 5040 (kernel-CLEAN in
LagariasUpTo5040.CLEAN.lean), plus the harmonic lower bound H_n >= log n + gamma, give Lag n for every n >= 1.
The two inputs are explicit hypotheses so the kernel judges exactly this step. -/

noncomputable def Hs (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)

def Lag (n : ℕ) : Prop :=
  ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ Hs n + Real.exp (Hs n) * Real.log (Hs n)

theorem lag_of_robin_at (n : ℕ) (hn : 5041 ≤ n)
    (hH : Real.log n + Real.eulerMascheroniConstant ≤ Hs n)
    (hR : ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    Lag n := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hγ : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hHpos : 0 < Hs n := by linarith
  -- log n > 1 (n > e), so log log n > 0
  have he : Real.exp 1 < (n:ℝ) := by
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hlog1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hll : 0 < Real.log (Real.log n) := Real.log_pos hlog1
  -- exp(H_n) >= e^gamma * n
  have hexp : Real.exp Real.eulerMascheroniConstant * n ≤ Real.exp (Hs n) := by
    have : Real.exp (Real.log n + Real.eulerMascheroniConstant) ≤ Real.exp (Hs n) := Real.exp_le_exp.mpr hH
    rw [Real.exp_add, Real.exp_log (by linarith)] at this
    linarith
  -- log(H_n) >= log(log n)
  have hlogH : Real.log (Real.log n) ≤ Real.log (Hs n) :=
    Real.log_le_log hlogn (by linarith)
  have hprod : Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤
      Real.exp (Hs n) * Real.log (Hs n) := by
    have h1 : 0 ≤ Real.exp Real.eulerMascheroniConstant * n := by positivity
    calc Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)
        ≤ Real.exp (Hs n) * Real.log (Real.log n) := by
          exact mul_le_mul_of_nonneg_right hexp hll.le
      _ ≤ Real.exp (Hs n) * Real.log (Hs n) := by
          exact mul_le_mul_of_nonneg_left hlogH (Real.exp_pos _).le
  unfold Lag
  linarith

/-- Robin's bound for n >= 5041 + the finite range + the harmonic lower bound  =>  Lagarias for EVERY n >= 1. -/
theorem lagarias_all_of_robin
    (hfin : ∀ n : ℕ, 1 ≤ n → n ≤ 5040 → Lag n)
    (hH : ∀ n : ℕ, 1 ≤ n → Real.log n + Real.eulerMascheroniConstant ≤ Hs n)
    (hRobin : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    ∀ n : ℕ, 1 ≤ n → Lag n := by
  intro n hn
  rcases le_or_gt n 5040 with h | h
  · exact hfin n hn h
  · exact lag_of_robin_at n (by omega) (hH n hn) (hRobin n (by omega))

#print axioms lagarias_all_of_robin
