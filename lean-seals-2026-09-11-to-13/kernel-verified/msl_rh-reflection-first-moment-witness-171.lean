import Mathlib

set_option autoImplicit false

theorem refl_first_moment
    {I : Type*} [DecidableEq I] (s : Finset I) (f : I → ℝ) (sg : ∀ i ∈ s, I)
    (hmem : ∀ i (hi : i ∈ s), sg i hi ∈ s)
    (hinv : ∀ i (hi : i ∈ s), sg (sg i hi) (hmem i hi) = i)
    (hrefl : ∀ i (hi : i ∈ s), f (sg i hi) = 1 - f i) :
    ∑ i ∈ s, (f i - 1/2) = 0 := by
  refine Finset.sum_involution sg ?_ ?_ hmem hinv
  · intro i hi
    have := hrefl i hi
    rw [this]
    ring
  · intro i hi hne
    intro hfix
    apply hne
    have h1 := hrefl i hi
    rw [hfix] at h1
    linarith

noncomputable def wf : Bool → ℝ := fun b => if b then 0.7 else 0.3

theorem wf_off_line : wf true ≠ 1/2 ∧ wf false ≠ 1/2 := by
  constructor
  · simp only [wf, if_pos]; norm_num
  · simp only [wf]; norm_num

theorem wf_reflects : ∀ i : Bool, wf (!i) = 1 - wf i := by
  intro i; cases i <;> · simp only [wf]; norm_num

theorem msl_rh_reflection_first_moment_witness_171  : ∑ i ∈ (Finset.univ : Finset Bool), (wf i - 1/2) = 0 ∧ (Finset.univ : Finset Bool).card = 2 ∧ wf true ≠ 1/2 := by
  refine ⟨?_, by decide, wf_off_line.1⟩
  exact refl_first_moment _ wf (fun i _ => !i) (fun i _ => Finset.mem_univ _) (fun i _ => by simp) (fun i _ => wf_reflects i)
