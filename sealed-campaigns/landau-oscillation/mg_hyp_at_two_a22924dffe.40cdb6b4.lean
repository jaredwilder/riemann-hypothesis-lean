import Mathlib

theorem mg_hyp_at_two_a22924dffe (θ C : ℝ) (h : ∀ x : ℝ, 2 ≤ x → (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) : (∑ n ∈ Finset.range (⌊(2 : ℝ)⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - 2 ≤ C * (2 : ℝ) ^ θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
