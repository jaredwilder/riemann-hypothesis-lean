import Mathlib

set_option autoImplicit false

theorem msl_rh_newton_general_161 (n : ℕ) (A B : Multiset ℂ) (hA : Multiset.card A = n) (hB : Multiset.card B = n) (he : ∀ k : ℕ, k ≤ n → (A.esymm k) = (B.esymm k)) : A = B := by
  have hpA := Multiset.prod_X_sub_C_eq_sum_esymm A
  have hpB := Multiset.prod_X_sub_C_eq_sum_esymm B
  have hprod : (A.map (fun a => Polynomial.X - Polynomial.C a)).prod = (B.map (fun b => Polynomial.X - Polynomial.C b)).prod := by
    rw [hpA, hpB, hA, hB]
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [he i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  have rA := Polynomial.roots_multiset_prod_X_sub_C A
  have rB := Polynomial.roots_multiset_prod_X_sub_C B
  rw [← rA, ← rB, hprod]
