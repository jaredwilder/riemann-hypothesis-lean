import Mathlib

set_option autoImplicit false

theorem msl_rh_newton_two_determines_160 (u v u' v' : ℂ) (h1 : u + v = u' + v') (h2 : u^2 + v^2 = u'^2 + v'^2) : u * v = u' * v' := by
  have e : 2*(u*v) = (u+v)^2 - (u^2+v^2) := by ring
  have e' : 2*(u'*v') = (u'+v')^2 - (u'^2+v'^2) := by ring
  have : 2*(u*v) = 2*(u'*v') := by rw [e, e', h1, h2]
  linear_combination this / 2
