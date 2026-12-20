import Mathlib

theorem mg_L18_one_div_neg_5de964d00a  : ∀ a : ℂ, 1 / (-a) = -(1 / a) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
