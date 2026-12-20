import Mathlib

theorem mg_li_sign_iff_9288677d3a (γ : ℝ) : (0 ≤ 1 + γ / 2 - Real.log Real.pi / 2) ↔ (Real.log Real.pi ≤ 2 + γ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
