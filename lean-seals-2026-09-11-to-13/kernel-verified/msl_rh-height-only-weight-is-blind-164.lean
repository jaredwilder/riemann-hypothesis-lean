import Mathlib

set_option autoImplicit false

theorem msl_rh_height_only_weight_is_blind_164 (w : ℂ → ℝ) (hw : ∀ z z' : ℂ, z.im = z'.im → w z = w z') (d t : ℝ) : w (Complex.mk (1/2+d) t) + w (Complex.mk (1/2+d) (-t)) + w (Complex.mk (1/2-d) t) + w (Complex.mk (1/2-d) (-t)) = w (Complex.mk (1/2) t) + w (Complex.mk (1/2) (-t)) + w (Complex.mk (1/2) t) + w (Complex.mk (1/2) (-t)) := by
  have h1 : w (Complex.mk (1/2+d) t) = w (Complex.mk (1/2) t) := hw _ _ rfl
  have h2 : w (Complex.mk (1/2-d) t) = w (Complex.mk (1/2) t) := hw _ _ rfl
  have h3 : w (Complex.mk (1/2+d) (-t)) = w (Complex.mk (1/2) (-t)) := hw _ _ rfl
  have h4 : w (Complex.mk (1/2-d) (-t)) = w (Complex.mk (1/2) (-t)) := hw _ _ rfl
  rw [h1, h2, h3, h4]
