import Mathlib

-- Fearless whole-problem shot: RiemannHypothesis itself, no hypotheses.
theorem RM27_RH_whole : RiemannHypothesis := by
  intro s hs htriv hone
  norm_num at *
  aesop

#print axioms RM27_RH_whole
