import Mathlib

theorem mg_weil_cos_kernel_diag_b64fdd0e27 (ι : Type) (s : Finset ι) (c : ι → ℝ) : 0 ≤ ∑ i ∈ s, c i ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
