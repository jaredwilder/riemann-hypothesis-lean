import Mathlib

theorem mg_li_gamma_window_radical_9790d53295  : ∀ c : ℝ, 0.5772 < c → c < 0.5773 → 0.02 < 1 + c / 1 - 2.5311 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
