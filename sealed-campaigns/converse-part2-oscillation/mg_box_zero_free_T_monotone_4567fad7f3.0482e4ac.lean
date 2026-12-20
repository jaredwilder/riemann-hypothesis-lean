import Mathlib

theorem mg_box_zero_free_T_monotone_4567fad7f3 (s : ℂ) (T₁ T₂ : ℝ) (hT : T₁ ≤ T₂) (h : |s.im| ≤ T₁) : |s.im| ≤ T₂ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
