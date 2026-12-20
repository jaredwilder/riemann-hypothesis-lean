import Mathlib
open HurwitzZeta
#print WeakFEPair.Λ₀
#print WeakFEPair
#check @WeakFEPair.hf_modif_int
#check @WeakFEPair.hasMellin
#check @HurwitzZeta.evenKernel_def
#check @HurwitzZeta.cosKernel_def
#check @HurwitzZeta.evenKernel_eq_cosKernel_of_zero
#check @HurwitzZeta.completedHurwitzZetaEven₀
#print HurwitzZeta.completedHurwitzZetaEven₀
#check @HurwitzZeta.isBigO_atTop_evenKernel_sub
#check @HurwitzZeta.evenKernel_undef
#check @jacobiTheta_eq_jacobiTheta₂
#check @HurwitzZeta.evenKernel_eq_jacobiTheta
example : cosKernel 0 = evenKernel 0 := by
  ext x; simp [cosKernel, evenKernel]
#check @Real.fourierIntegral
#check @Continuous.fourier_inversion
#check @MeasureTheory.Integrable.fourier_inversion
#check @mellin_comp_inv
#check @mellin_comp_rpow
#check @integral_comp_inv_Ioi
