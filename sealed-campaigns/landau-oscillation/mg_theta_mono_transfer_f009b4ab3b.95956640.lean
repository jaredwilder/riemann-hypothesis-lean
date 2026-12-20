import Mathlib

theorem mg_theta_mono_transfer_f009b4ab3b (θ θ' : ℝ) (h : θ ≤ θ') : ∀ s : ℂ, θ' < s.re → θ < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
