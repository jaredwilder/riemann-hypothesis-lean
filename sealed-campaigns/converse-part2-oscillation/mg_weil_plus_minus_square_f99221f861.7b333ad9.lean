import Mathlib

theorem mg_weil_plus_minus_square_f99221f861 (a b : ℝ) : 0 ≤ (a + b) * (a + b) + (a - b) * (a - b) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
