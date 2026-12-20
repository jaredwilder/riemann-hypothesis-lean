import Mathlib

set_option autoImplicit false

example : True := by
  have h1 := @AnalyticOnNhd.finite_setOf_eq_zero
  have h2 := @AnalyticAt.eventually_eq_zero_or_eventually_ne_zero
  have h3 := @AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
  have h4 := @AnalyticOnNhd.codiscreteWithin
  have h5 := @Set.Finite.ofFinset
  have h6 := @IsCompact.finite_of_discrete
  trivial

theorem msl_rh_probe_isolation_names_189  : True := by trivial
