import Mathlib

theorem mg_node_EVEN_ev_integral_congr_fu_8a6abd1e16 (f g : ℝ → ℂ) (h : ∀ u, f u = g u) : ∫ u in Set.Ioi (0:ℝ), f u = ∫ u in Set.Ioi (0:ℝ), g u := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
