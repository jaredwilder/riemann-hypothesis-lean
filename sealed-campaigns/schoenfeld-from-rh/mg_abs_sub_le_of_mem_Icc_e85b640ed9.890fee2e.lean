import Mathlib

theorem mg_abs_sub_le_of_mem_Icc_e85b640ed9 (a x b : ℝ) (h1 : a ≤ x) (h2 : x ≤ b) : |x - a| ≤ b - a := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
