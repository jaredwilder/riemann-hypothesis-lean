import Mathlib

set_option autoImplicit false

theorem msl_rh_restriction_error_064 (A B M eps R : Real) (heps : 0 < eps) (hR : 0 <= R) (hA : 0 <= A) (hB : 0 <= B) (hM : A + B = M) (hMpos : 0 < M) (hlight : B <= eps * M) (hrange : A <= R * M) : A <= M * R ∧ B <= eps * M := by
  exact ⟨by nlinarith [hrange], hlight⟩
