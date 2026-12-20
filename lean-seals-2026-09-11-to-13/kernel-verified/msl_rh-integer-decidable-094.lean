import Mathlib

set_option autoImplicit false

theorem msl_rh_integer_decidable_094 (n m : Int) (x : Real) (hn : |x - (n:Real)| < 1/2) (hm : |x - (m:Real)| < 1/2) : n = m := by
  by_contra hne
  have h1 : (1:Real) ≤ |((n:Real) - (m:Real))| := by
    have : (1:Int) ≤ |n - m| := Int.one_le_abs (sub_ne_zero.mpr hne)
    calc (1:Real) = ((1:Int):Real) := by norm_num
    _ ≤ ((|n - m|:Int):Real) := by exact_mod_cast this
    _ = |((n:Real) - (m:Real))| := by push_cast [Int.cast_abs]; ring_nf
  have h2 : |((n:Real) - (m:Real))| ≤ |x - (m:Real)| + |x - (n:Real)| := by
    calc |((n:Real) - (m:Real))| = |(x - (m:Real)) - (x - (n:Real))| := by ring_nf
    _ ≤ |x - (m:Real)| + |x - (n:Real)| := abs_sub _ _
  linarith
