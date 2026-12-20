import Mathlib

set_option autoImplicit false

theorem msl_rh_newton_general_161b (n : ℕ) (A B : Multiset ℂ) (hA : Multiset.card A = n) (hB : Multiset.card B = n) (he : ∀ k : ℕ, A.esymm k = B.esymm k) : A = B := by
  have hprod : (A.map (fun a => Polynomial.X - Polynomial.C a)).prod = (B.map (fun b => Polynomial.X - Polynomial.C b)).prod := by
    ext k
    rw [Multiset.prod_X_sub_C_coeff A (by omega : k ≤ Multiset.card A), Multiset.prod_X_sub_C_coeff B (by omega : k ≤ Multiset.card B), hA, hB, he]
  have rA := Polynomial.roots_multiset_prod_X_sub_C A
  have rB := Polynomial.roots_multiset_prod_X_sub_C B
  rw [← rA, ← rB, hprod]
