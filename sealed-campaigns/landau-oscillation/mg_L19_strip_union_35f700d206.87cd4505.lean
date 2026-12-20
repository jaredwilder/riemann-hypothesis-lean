import Mathlib

theorem mg_L19_strip_union_35f700d206  : ∀ s : ℂ, s.re < 1 → 1 / 1 < s.re ∨ s.re ≤ 1 / 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
