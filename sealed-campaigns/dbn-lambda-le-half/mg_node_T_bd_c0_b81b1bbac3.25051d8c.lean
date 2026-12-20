import Mathlib

theorem mg_node_T_bd_c0_b81b1bbac3  : (∑ j ∈ Finset.range 1, (-1:ℂ) ^ j * ((Nat.choose 0 j : ℕ) : ℂ) / riemannZeta (2 + 2 * (j:ℂ))) = 1 / riemannZeta 2 := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; positivity); done))
