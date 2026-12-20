import Mathlib

theorem mg_li_lambda1_below_one_plus_gamm_f357ec61bd (γ L : ℝ) (hL : 0 < L) : 1 + γ / 2 - L / 2 < 1 + γ / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
