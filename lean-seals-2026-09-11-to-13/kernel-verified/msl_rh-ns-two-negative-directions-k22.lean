import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_two_negative_directions_k22  : ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (c1 c2 s1 s2 : E) (α β : ℝ), inner ℝ s1 s1 = 1 → inner ℝ s2 s2 = 1 → inner ℝ s1 s2 = 0 → inner ℝ c1 s1 = 0 → inner ℝ c1 s2 = 0 → inner ℝ c2 s1 = 0 → inner ℝ c2 s2 = 0 → (α ≠ 0 ∨ β ≠ 0) → 2 * ((inner ℝ c1 (α • s1 + β • s2)) ^ 2 + (inner ℝ c2 (α • s1 + β • s2)) ^ 2) - 2 * ((inner ℝ s1 (α • s1 + β • s2)) ^ 2 + (inner ℝ s2 (α • s1 + β • s2)) ^ 2) < 0 := by
  intro E _ _ c1 c2 s1 s2 α β h11 h22 h12 hc11 hc12 hc21 hc22 hne
  have h21 : inner ℝ s2 s1 = (0:ℝ) := by rw [real_inner_comm]; exact h12
  simp only [inner_add_right, inner_smul_right, h11, h22, h12, h21, hc11, hc12, hc21, hc22, mul_zero, mul_one, add_zero, zero_add]
  rcases hne with h | h
  · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_nonneg β, sq_abs α]
  · have := pow_pos (abs_pos.mpr h) 2; nlinarith [sq_nonneg α, sq_abs β]
