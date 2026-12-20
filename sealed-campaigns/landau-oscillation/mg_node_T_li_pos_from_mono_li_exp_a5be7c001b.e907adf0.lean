import Mathlib

theorem mg_node_T_li_pos_from_mono_li_exp_a5be7c001b (lam : ℕ → ℝ) (n : ℕ) : 0 < Real.exp (lam n) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
