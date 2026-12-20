import Mathlib

set_option autoImplicit false

theorem msl_rh_roots_determine_multiset_157b (A B : Multiset ℂ) (h : (A.map (fun a => Polynomial.X - Polynomial.C a)).prod = (B.map (fun b => Polynomial.X - Polynomial.C b)).prod) : A = B := by
  have hA := Polynomial.roots_multiset_prod_X_sub_C A
  have hB := Polynomial.roots_multiset_prod_X_sub_C B
  rw [← hA, ← hB, h]
