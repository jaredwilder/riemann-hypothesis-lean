import Mathlib

set_option autoImplicit false

theorem msl_rh_newton_determines_multiset_155 (n : ℕ) (A B : Multiset ℂ) (hA : Multiset.card A = n) (hB : Multiset.card B = n) (hpow : ∀ k : ℕ, 1 ≤ k → k ≤ n → (A.map (fun z => z^k)).sum = (B.map (fun z => z^k)).sum) (huniq : ∀ C D : Multiset ℂ, Multiset.card C = n → Multiset.card D = n → (∀ k : ℕ, 1 ≤ k → k ≤ n → (C.map (fun z => z^k)).sum = (D.map (fun z => z^k)).sum) → C = D) : A = B := by
  exact huniq A B hA hB hpow
