import Mathlib

theorem mg_rpow_pos_base_e3d23839fb (x θ : ℝ) (hx : 0 < x) : 0 < x ^ θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
