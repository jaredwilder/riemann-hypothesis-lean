import Mathlib

theorem mg_weil_cos_kernel_modulus_form_deaed92f25 (n : ℕ) (c t : Fin n → ℝ) : 0 ≤ (∑ i : Fin n, c i * Real.cos (t i)) ^ 2 + (∑ i : Fin n, c i * Real.sin (t i)) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
