import Mathlib
open Complex
example : True := by
  have := @Complex.borelCaratheodory
  trivial
#check @Complex.borelCaratheodory
#check @Complex.norm_deriv_le_of_forall_mem_sphere_norm_le
