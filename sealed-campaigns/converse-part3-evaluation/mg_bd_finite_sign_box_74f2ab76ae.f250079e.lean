import Mathlib

theorem mg_bd_finite_sign_box_74f2ab76ae  : ∀ k ∈ Finset.range 3, 0 ≤ (1 : ℤ) + (k : ℤ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
