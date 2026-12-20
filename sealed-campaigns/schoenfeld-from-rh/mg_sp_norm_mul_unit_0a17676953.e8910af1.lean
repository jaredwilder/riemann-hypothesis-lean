import Mathlib

theorem mg_sp_norm_mul_unit_0a17676953 (z w : ℂ) (hw : ‖w‖ = 1) : ‖z * w‖ = ‖z‖ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
