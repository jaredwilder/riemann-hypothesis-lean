import Mathlib

theorem mg_node_T_box_re_eq_one_box_exp_n_e728890053 (s : ℂ) : Complex.exp s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
