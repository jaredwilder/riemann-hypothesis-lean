import Mathlib

theorem mg_bd_radical_critical_strip_coef_606773818d  : ∀ k : ℕ, 0 ≤ (Nat.choose k 0 : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
