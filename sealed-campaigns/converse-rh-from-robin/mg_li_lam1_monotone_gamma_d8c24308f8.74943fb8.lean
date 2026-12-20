import Mathlib

theorem mg_li_lam1_monotone_gamma_d8c24308f8 (L : ℝ) : ∀ a b : ℝ, a ≤ b → 1 + a / 2 - L / 2 ≤ 1 + b / 2 - L / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
