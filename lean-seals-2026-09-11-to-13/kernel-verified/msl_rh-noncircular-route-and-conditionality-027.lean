set_option autoImplicit false

theorem msl_rh_noncircular_route_and_conditionality_027 (RiemannHyp InFamily MomentIneqs AllMinorsPos : Prop) (hFamily : InFamily <-> RiemannHyp) (hConditional : InFamily -> AllMinorsPos) (hMoments : MomentIneqs -> AllMinorsPos) (hCriterion : AllMinorsPos -> RiemannHyp) : (MomentIneqs -> RiemannHyp) ∧ (RiemannHyp -> AllMinorsPos) := by
  constructor
  · intro hm
    exact hCriterion (hMoments hm)
  · intro hr
    exact hConditional (hFamily.mpr hr)
