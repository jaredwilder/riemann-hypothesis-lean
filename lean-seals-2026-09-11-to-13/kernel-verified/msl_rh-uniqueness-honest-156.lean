import Mathlib

set_option autoImplicit false

theorem msl_rh_uniqueness_honest_156 (A B : Multiset ℂ) (h : ∀ k : ℕ, 1 ≤ k → (A.map (fun z => z^k)).sum = (B.map (fun z => z^k)).sum) (hcard : Multiset.card A = Multiset.card B) : ∀ k : ℕ, (A.map (fun z => z^k)).sum = (B.map (fun z => z^k)).sum := by
  intro k
  rcases Nat.eq_zero_or_pos k with hk | hk
  · subst hk
    simp [hcard]
  · exact h k hk
