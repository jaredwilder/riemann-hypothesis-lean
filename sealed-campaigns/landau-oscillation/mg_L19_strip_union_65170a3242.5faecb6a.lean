import Mathlib

theorem mg_L19_strip_union_65170a3242  : ∀ s : ℂ, s.re < 1 → 1 / 4 < s.re ∨ s.re ≤ 1 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
