import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_second_moment_spread_d21  : ∀ (n : ℕ) (x y : Fin n → ℝ) (A : ℝ), 0 < n → A ≤ ∑ i, y i ^ 2 → ∑ i, y i ^ 2 ≤ ∑ i, x i ^ 2 → ∃ i, A ≤ (n : ℝ) * x i ^ 2 := by
  intro n x y A hn hA hxy
  by_contra h
  push_neg at h
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hn⟩⟩
  have hlt : ∑ i, (n : ℝ) * x i ^ 2 < ∑ _i : Fin n, A := Finset.sum_lt_sum_of_nonempty hne (fun i _ => h i)
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hlt
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have : ∑ i, x i ^ 2 < A := by
    by_contra h2; push_neg at h2; nlinarith
  linarith
