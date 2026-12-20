import Mathlib

set_option autoImplicit false

theorem msl_rh_equal_weights_annihilate_133 (w1 w2 c d : Real) : (w1*(c+d) + w2*(c-d)) - (w1+w2)*c = (w1 - w2)*d := by ring
