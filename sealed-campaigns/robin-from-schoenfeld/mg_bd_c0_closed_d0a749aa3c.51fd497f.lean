import Mathlib

theorem mg_bd_c0_closed_d0a749aa3c  : ∑ j ∈ Finset.range 1, (-1 : ℂ) ^ j * ((Nat.choose 0 j : ℕ) : ℂ) / riemannZeta (2 + 1 * (j : ℂ)) = 1 / riemannZeta 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
