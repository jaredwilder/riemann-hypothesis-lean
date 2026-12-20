import Mathlib

theorem mg_node_T_psi_partial_range_two_b_d8c4f00f70 (θ : ℝ) (hθ : θ < 1) (h0 : 0 ≤ θ) : θ < (θ + 1) / 2 ∧ (θ + 1) / 2 < 1 ∧ 0 < (θ + 1) / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
