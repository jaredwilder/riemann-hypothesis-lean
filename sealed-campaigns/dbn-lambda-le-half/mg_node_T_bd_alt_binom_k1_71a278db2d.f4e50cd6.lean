import Mathlib

theorem mg_node_T_bd_alt_binom_k1_71a278db2d  : ∑ j ∈ Finset.range 2, (-1:ℤ) ^ j * ((Nat.choose 1 j : ℕ) : ℤ) = 0 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
