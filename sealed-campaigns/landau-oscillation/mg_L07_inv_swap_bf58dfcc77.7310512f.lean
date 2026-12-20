import Mathlib

theorem mg_L07_inv_swap_bf58dfcc77  : ∀ a b : ℂ, 1 / a - 1 / b = -(1 / b - 1 / a) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
