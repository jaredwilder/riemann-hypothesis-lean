import Mathlib

set_option autoImplicit false

theorem msl_rh_integer_gap_no_small_answer_120 (a b : Nat) (hle : a ≤ b) (hne : a ≠ b) (hpar : ∃ d : Nat, b = a + 2*d) : a + 2 ≤ b := by
  obtain ⟨d, hd⟩ := hpar
  subst hd
  rcases Nat.eq_zero_or_pos d with h | h
  · simp [h] at hne
  · omega
