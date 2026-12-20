import Mathlib

theorem mg_rpos_pos_lam_e33d203e1d (lam : ℝ) (h : (1:ℝ)/2 ≤ lam) : 0 < lam := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
