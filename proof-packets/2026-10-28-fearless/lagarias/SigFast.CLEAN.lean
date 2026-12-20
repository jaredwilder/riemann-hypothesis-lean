import Mathlib

def sl (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sl n k + (if n % (k + 1) = 0 then k + 1 else 0)

theorem sl_eq (n k : ℕ) : sl n k = ∑ d ∈ Finset.range (k + 1), (if d ∣ n then d else 0) := by
  induction k with
  | zero => simp [sl]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, sl]
    simp [Nat.dvd_iff_mod_eq_zero]

theorem sigma_eq_sl (n : ℕ) : (∑ d ∈ n.divisors, d) = sl n n := by
  rw [sl_eq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), ← Finset.sum_filter]
  simp only [zero_dvd_iff, ite_self]
  rw [zero_add]
  rfl

def allOK (m len c : ℕ) : Bool := (List.range' m len).all (fun n => decide (sl n n ≤ c))

theorem allOK_spec (m e c : ℕ) (h : allOK m (e + 1 - m) c = true) :
    ∀ n ∈ Finset.Icc m e, (∑ d ∈ n.divisors, d) ≤ c := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [sigma_eq_sl]
  unfold allOK at h
  rw [List.all_eq_true] at h
  have := h n (by rw [List.mem_range']; refine ⟨n - m, by omega, by omega⟩)
  simpa using this

theorem tfast : ∀ n ∈ Finset.Icc (1080:ℕ) 1200, (∑ d ∈ n.divisors, d) ≤ 3844 :=
  allOK_spec 1080 1200 3844 (by decide +kernel)

#print axioms tfast
