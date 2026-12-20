import Mathlib

open scoped Real





set_option maxHeartbeats 400000 in
theorem check_me (p q r x y : ℝ) (hp : 0 < p) (hd : 0 ≤ p * r - q ^ 2) : 0 ≤ p * x ^ 2 + 2 * q * x * y + r * y ^ 2 := by
  exact SeqAttack_landau_oscillation_T_w0L5_weil_gram2_psd_0 p q r x y hp hd

#print axioms check_me
