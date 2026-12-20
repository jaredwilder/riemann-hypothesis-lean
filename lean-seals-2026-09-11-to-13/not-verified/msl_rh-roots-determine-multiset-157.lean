import Mathlib

set_option autoImplicit false

theorem msl_rh_roots_determine_multiset_157 (A B : Multiset ℂ) (h : (A.map (fun a => Polynomial.X - Polynomial.C a)).prod = (B.map (fun b => Polynomial.X - Polynomial.C b)).prod) : A = B := by
  exact Multiset.prod_X_sub_C_injective A B h
