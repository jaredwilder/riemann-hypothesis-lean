import Mathlib

theorem mg_L11_one_div_sub_zero_fd6cc3f947  : ∀ a : ℂ, 1 / a - 0 = 1 / a := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
