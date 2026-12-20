import Mathlib

theorem mg_L16_no_re_between_4b7b4c3144  : ∀ s : ℂ, 1 < s.re → ¬ (s.re < 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
