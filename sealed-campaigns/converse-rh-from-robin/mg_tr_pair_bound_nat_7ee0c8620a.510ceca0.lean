import Mathlib

theorem mg_tr_pair_bound_nat_7ee0c8620a (d e : ℕ) (hd : 1 ≤ d) (he : 1 ≤ e) : d + e ≤ d * e + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
