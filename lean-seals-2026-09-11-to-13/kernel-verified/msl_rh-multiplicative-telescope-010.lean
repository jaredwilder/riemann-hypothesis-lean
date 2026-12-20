set_option autoImplicit false

def prodTo (g : Nat → Nat) : Nat → Nat
  | 0 => 1
  | (n+1) => prodTo g n * g n

theorem msl_rh_multiplicative_telescope_010 (f g : Nat → Nat) (h : ∀ n, f (n+1) = f n * g n) (n : Nat) : f n = f 0 * prodTo g n := by
  induction n with
  | zero => simp [prodTo]
  | succ n ih =>
    rw [h n, ih, prodTo, Nat.mul_assoc]
