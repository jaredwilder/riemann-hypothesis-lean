import Mathlib

theorem mg_node_T_lag_rhs_at_3_2_floor_we_ad702047a3  : ∀ t : ℝ, 0 ≤ Real.exp (-(t ^ 2)) * ((1 + Real.cos t) ^ 2 + (1 - Real.cos t) ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
