import Mathlib

theorem mg_node_T_box_mono_T_a983299a23 (a T T' : ℝ) (h : T ≤ T') (H : ∀ s : ℂ, a ≤ s.re → s.re < 1 → |s.im| ≤ T' → riemannZeta s ≠ 0) : ∀ s : ℂ, a ≤ s.re → s.re < 1 → |s.im| ≤ T → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
