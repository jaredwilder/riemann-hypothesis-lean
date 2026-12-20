import Mathlib

theorem zeta_345_ge_one {x : ℝ} (hx : 0 < x) (y : ℝ) :
    1 ≤ ‖riemannZeta (1 + (x:ℂ))‖ ^ 3 * ‖riemannZeta (1 + (x:ℂ) + Complex.I * y)‖ ^ 4 *
        ‖riemannZeta (1 + (x:ℂ) + 2 * Complex.I * y)‖ := by
  have h := DirichletCharacter.norm_LFunction_product_ge_one (1 : DirichletCharacter ℂ 1) hx y
  have e1 : DirichletCharacter.LFunctionTrivChar 1 = riemannZeta := by
    funext s
    simp [DirichletCharacter.LFunctionTrivChar, DirichletCharacter.LFunction_modOne_eq]
  have e2 : ((1 : DirichletCharacter ℂ 1) ^ 2) = 1 := by simp
  rw [e2, e1, DirichletCharacter.LFunction_modOne_eq] at h
  simpa [norm_mul, norm_pow, mul_assoc] using h

theorem zeta_345_sigma {σ : ℝ} (hσ : 1 < σ) (t : ℝ) :
    1 ≤ ‖riemannZeta (σ:ℂ)‖ ^ 3 * ‖riemannZeta ((σ:ℂ) + Complex.I * t)‖ ^ 4 *
        ‖riemannZeta ((σ:ℂ) + 2 * Complex.I * t)‖ := by
  have h := zeta_345_ge_one (x := σ - 1) (by linarith) t
  have e : (1 : ℂ) + ((σ - 1 : ℝ) : ℂ) = (σ:ℂ) := by push_cast; ring
  rwa [e] at h

#print axioms zeta_345_ge_one
#print axioms zeta_345_sigma
