import Mathlib

theorem mg_node_T_li_pos_from_mono_li_lam_8b77b4da45 (lam : ℕ → ℝ) (c : ℝ) (h1 : lam 1 = c) (hm : Monotone lam) : c ≤ lam 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
