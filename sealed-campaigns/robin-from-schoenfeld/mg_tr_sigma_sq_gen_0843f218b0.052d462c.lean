import Mathlib

theorem mg_tr_sigma_sq_gen_0843f218b0 (x : ℝ) (hx : 0 < x) : 0 < Real.sqrt x * Real.sqrt x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
