import Mathlib

theorem mg_li_gamma_window_radical_807d59dfad  : ∀ c : ℝ, 0.5772 < c → c < 0.5773 → 0.02 < 1 + c / 2 - 2.5311 / 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
