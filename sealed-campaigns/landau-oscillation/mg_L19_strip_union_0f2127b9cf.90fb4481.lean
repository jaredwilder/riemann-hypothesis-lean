import Mathlib

theorem mg_L19_strip_union_0f2127b9cf  : ∀ s : ℂ, s.re < 1 → 1 / 4 < s.re ∨ s.re ≤ 1 / 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
