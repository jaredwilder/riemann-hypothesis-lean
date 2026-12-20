import Mathlib

set_option autoImplicit false

theorem msl_rh_interval_rules_048 (pl p ph ml m mh sl s sh : Real) (hp : pl <= p ∧ p <= ph) (hm : ml <= m ∧ m <= mh) (hs : sl <= s ∧ s <= sh) : (pl - mh <= p - m ∧ p - m <= ph - ml) ∧ (pl + sl <= p + s) ∧ (p + s <= ph + sh) := by
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hm
  obtain ⟨h5, h6⟩ := hs
  refine ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
