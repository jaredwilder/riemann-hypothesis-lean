import Mathlib

theorem mg_li_log_inv_5d822ea7d7 (x : ℝ) (hx : 0 < x) : Real.log (1 / x) = - Real.log x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
