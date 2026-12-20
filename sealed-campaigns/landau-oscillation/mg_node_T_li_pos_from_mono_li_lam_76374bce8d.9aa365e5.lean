import Mathlib

theorem mg_node_T_li_pos_from_mono_li_lam_76374bce8d (lam : ℕ → ℝ) (c : ℝ) (h1 : lam 1 = c) (hm : Monotone lam) : c ≤ lam 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
