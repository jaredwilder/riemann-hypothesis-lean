import Mathlib

theorem mg_bd_c0_a9b867bf2c  : ∑ j ∈ Finset.range (0+1), ((-1:ℝ)^j * (Nat.choose 0 j : ℝ)) / (riemannZeta (1*(j:ℂ)+2)).re = 1 / (riemannZeta 2).re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
