import Mathlib

theorem mg_node_T_bd_zeta2_re_pos_re_add_644656c665  : ∀ z w : ℂ, (z + w).re = z.re + w.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
