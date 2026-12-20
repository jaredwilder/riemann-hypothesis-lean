import Mathlib

theorem mg_L11_conditional_identity_2b2b2d59ca  : ∀ s : ℂ, (∀ t : ℂ, riemannZeta t ≠ 0) → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
