import Mathlib

theorem mg_L12_two_nonneg_add_3938e538b9  : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → 0 ≤ a + b := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
