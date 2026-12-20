import Mathlib

set_option autoImplicit false

example : True := by
  have h0 := @AnalyticAt.eventually_eq_zero_or_eventually_ne_zero
  trivial

example : True := by
  have h1 := @AnalyticOnNhd.eqOn_zero_of_preconnected_of_frequently_eq_zero
  trivial

example : True := by
  have h2 := @AnalyticOnNhd.codiscreteWithin
  trivial

example : True := by
  have h3 := @IsCompact.finite_of_discrete
  trivial

example : True := by
  have h4 := @Set.Finite.ofFinset
  trivial

example : True := by
  have h5 := @AnalyticOnNhd.preimage_zero_mem_codiscreteWithin
  trivial

theorem msl_rh_probe_isolation_names_189b  : True := by trivial
