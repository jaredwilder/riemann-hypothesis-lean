import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_cone_reduction_sylvester_k60b  : ∀ (m n : ℕ) (V : Matrix (Fin n) (Fin m) ℂ) (J : Matrix (Fin m) (Fin m) ℂ) (t : ℂ), Matrix.det (1 + t • (V * J * V.conjTranspose)) = Matrix.det (1 + t • (V.conjTranspose * V * J)) := by
  intro m n V J t
  have h := Matrix.det_one_add_mul_comm (t • (V * J)) V.conjTranspose
  have e1 : t • (V * J * V.conjTranspose) = (t • (V * J)) * V.conjTranspose := by rw [Matrix.smul_mul]
  have e2 : t • (V.conjTranspose * V * J) = V.conjTranspose * (t • (V * J)) := by rw [Matrix.mul_smul, Matrix.mul_assoc]
  rw [e1, e2]
  exact h
