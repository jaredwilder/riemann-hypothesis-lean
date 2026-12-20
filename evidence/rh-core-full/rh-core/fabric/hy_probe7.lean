import Mathlib
#check @iteratedDeriv_sub
#check @iteratedDeriv_add
#check @iteratedDeriv_const_mul
#check @iteratedDeriv_const_smul
#check @iteratedDeriv_exp_const_mul
#check @iteratedDeriv_cexp_const_mul
#check @tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
#check @Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
#check @DifferentiableOn.diffContOnCl
#check @Differentiable.diffContOnCl
#check @closure_ball
#check @iteratedDeriv_comp_const_mul
#check @ContDiff.iteratedDeriv_sub
#check @iteratedDerivWithin_sub
example (m : ℕ) (a : ℂ) : iteratedDeriv m (fun z : ℂ => Complex.exp (a * z)) = fun z => a^m * Complex.exp (a*z) := by exact?
example (m : ℕ) (f g : ℂ → ℂ) (hf : ContDiff ℂ ⊤ f) (hg : ContDiff ℂ ⊤ g) : iteratedDeriv m (f - g) = iteratedDeriv m f - iteratedDeriv m g := by exact?
