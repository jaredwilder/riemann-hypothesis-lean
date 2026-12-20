import Mathlib

theorem mg_sp_geom_sum_pos_01a0e9a78e (x : ℝ) (hx : 0 < x) (k : ℕ) : 0 < ∑ i ∈ Finset.range (k + 1), x ^ i := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
