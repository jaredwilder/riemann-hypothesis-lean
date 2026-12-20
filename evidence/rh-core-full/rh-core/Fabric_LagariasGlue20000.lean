import Mathlib

noncomputable def Hs (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)

def Lag (n : ℕ) : Prop :=
  ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ Hs n + Real.exp (Hs n) * Real.log (Hs n)

/-- Glue: the six kernel-sealed stretch theorems (same Hs/Lag text in each file) give all n ≤ 20000.
  Hypotheses = lagarias_upto_5040, lagarias_5041_to_9000, lagarias_9001_to_13000,
  lagarias_13001_to_16500, lagarias_16501_to_18300, lagarias_18301_to_20000. -/
theorem lagarias_upto_20000
    (h1 : ∀ n : ℕ, 1 ≤ n → n ≤ 5040 → Lag n)
    (h2 : ∀ n : ℕ, 5041 ≤ n → n ≤ 9000 → Lag n)
    (h3 : ∀ n : ℕ, 9001 ≤ n → n ≤ 13000 → Lag n)
    (h4 : ∀ n : ℕ, 13001 ≤ n → n ≤ 16500 → Lag n)
    (h5 : ∀ n : ℕ, 16501 ≤ n → n ≤ 18300 → Lag n)
    (h6 : ∀ n : ℕ, 18301 ≤ n → n ≤ 20000 → Lag n) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 20000 → Lag n := by
  intro n a b
  rcases Nat.lt_or_ge n 5041 with c | c
  · exact h1 n a (by omega)
  rcases Nat.lt_or_ge n 9001 with d | d
  · exact h2 n c (by omega)
  rcases Nat.lt_or_ge n 13001 with e | e
  · exact h3 n d (by omega)
  rcases Nat.lt_or_ge n 16501 with f | f
  · exact h4 n e (by omega)
  rcases Nat.lt_or_ge n 18301 with g | g
  · exact h5 n f (by omega)
  exact h6 n g b

#print axioms lagarias_upto_20000
