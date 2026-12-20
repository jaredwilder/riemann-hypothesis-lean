import Mathlib

theorem mg_rl_integral_ofReal_im_05f079236f (g : ℝ → ℝ) : (((∫ u in Set.Ioi (0:ℝ), g u):ℝ):ℂ).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
