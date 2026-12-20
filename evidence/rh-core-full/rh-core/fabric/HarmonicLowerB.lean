import Mathlib

/-! Rung 2 of the close ladder (10-28): H_n >= log n + gamma for every n >= 1, from Mathlib's Euler-Mascheroni facts
(eulerMascheroniSeq' n = H_n - log n strictly decreases to gamma). Same Hs as RobinToLagarias.lean / LagHead. -/

noncomputable def Hs (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)

theorem Hs_eq_harmonic (n : ℕ) : Hs n = (harmonic n : ℝ) := by
  unfold Hs
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

theorem harmonic_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n + Real.eulerMascheroniConstant ≤ Hs n := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn0 : n ≠ 0 := by omega
  rw [Real.eulerMascheroniSeq', if_neg hn0] at h
  rw [Hs_eq_harmonic]
  linarith

#print axioms harmonic_lower
