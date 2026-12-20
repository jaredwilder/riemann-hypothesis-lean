import Mathlib

set_option autoImplicit false

theorem msl_rh_aggregate_sees_one_displacement_198 {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (sg : I → I) (hmem : ∀ j ∈ s, sg j ∈ s) (hrefl : ∀ j ∈ s, f (sg j) = 1 - f j) (i : I) (hi : i ∈ s) (hoff : f i ≠ 1/2) : 2 * (f i - 1/2)^2 ≤ ∑ j ∈ s, (f j - 1/2)^2 := by
  classical
  have hne : sg i ≠ i := by
    intro h
    apply hoff
    have := hrefl i hi
    rw [h] at this
    linarith
  have hpair : ({i, sg i} : Finset I) ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hi
    · exact hmem i hi
  have hnn : ∀ j ∈ s, j ∉ ({i, sg i} : Finset I) → (0:ℝ) ≤ (f j - 1/2)^2 :=
    fun j _ _ => sq_nonneg _
  have hsub : ∑ j ∈ ({i, sg i} : Finset I), (f j - 1/2)^2 ≤ ∑ j ∈ s, (f j - 1/2)^2 :=
    Finset.sum_le_sum_of_subset_of_nonneg hpair hnn
  have hval : ∑ j ∈ ({i, sg i} : Finset I), (f j - 1/2)^2
      = (f i - 1/2)^2 + (f (sg i) - 1/2)^2 := by
    rw [Finset.sum_insert (by simpa using (Ne.symm hne)), Finset.sum_singleton]
  have hmirror : (f (sg i) - 1/2)^2 = (f i - 1/2)^2 := by
    have := hrefl i hi
    rw [this]; ring
  rw [hval, hmirror] at hsub
  linarith
