import Mathlib

theorem mg_node_STRIP_st_mono_in_lam_2bb144267b (lam mu : ℝ) (h : lam ≤ mu) : max 0 (1 - 2 * mu) ≤ max 0 (1 - 2 * lam) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
