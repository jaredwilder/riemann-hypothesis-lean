import Mathlib
#check @Complex.exp_bound'
#check @Complex.abs_re_le_norm
#check @Complex.abs_im_le_norm
#check @Real.pi_gt_d2
#check @Real.abs_log_sub_add_sum_range_le
#check @Real.cos_le_cos_of_nonneg_of_le_pi
#check @Real.sin_le_sin_of_le_of_le_pi_div_two
#check @Complex.exp_mul_I
#check @Complex.ofReal_cos
#check @Complex.re_sum
#check @Real.rpow_le_rpow_of_exponent_le
example : Nat.factorial 7 = 5040 := by norm_num [Nat.factorial]
