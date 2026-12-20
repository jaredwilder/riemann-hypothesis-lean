import Mathlib

theorem mg_L16_div_one_a23ac4065d  : ∀ a : ℂ, a / 1 = a := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
