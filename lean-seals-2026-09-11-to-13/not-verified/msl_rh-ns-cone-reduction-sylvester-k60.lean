import Mathlib

set_option autoImplicit false

theorem msl_rh_ns_cone_reduction_sylvester_k60  : ∀ (m n : ℕ) (V : Matrix (Fin n) (Fin m) ℂ) (J : Matrix (Fin m) (Fin m) ℂ) (t : ℂ), Matrix.det (1 + t • (V * J * V.conjTranspose)) = Matrix.det (1 + t • (J * V.conjTranspose * V)) := by
  intro m n V J t
  have h := Matrix.det_one_add_mul_comm (t • (V * J)) V.conjTranspose
  simpa [Matrix.smul_mul, Matrix.mul_assoc] using h
