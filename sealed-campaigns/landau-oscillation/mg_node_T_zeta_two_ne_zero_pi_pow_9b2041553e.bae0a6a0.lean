import Mathlib

theorem mg_node_T_zeta_two_ne_zero_pi_pow_9b2041553e  : ∀ k : ℕ, (Real.pi : ℂ) ^ k ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
