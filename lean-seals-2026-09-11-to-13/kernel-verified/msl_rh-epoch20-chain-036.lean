set_option autoImplicit false

theorem msl_rh_epoch20_chain_036 (GammaRow GammaMono Row Mono AllMinorsPos RiemannHyp : Prop) (hRow : GammaRow -> Row) (hMono : GammaMono -> Mono) (hLattice : Row -> Mono -> AllMinorsPos) (hCrit : AllMinorsPos -> RiemannHyp) : GammaRow -> GammaMono -> RiemannHyp := by
  intro hg1 hg2
  exact hCrit (hLattice (hRow hg1) (hMono hg2))
