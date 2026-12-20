import Mathlib

set_option maxHeartbeats 800000

open Finset Filter Topology

/-- T's Abel identity in the limit, whole: if the boundary term w(N-1)·A(N) → 0 and the weight-difference series
Σ (w(i+1) - w(i)) A(i+1) converges, the partial sums of Σ w_i a_i converge to minus that series. -/
theorem RM08_T_abel_limit (a w : ℕ → ℂ)
    (hbd : Tendsto (fun N : ℕ => w (N - 1) * ∑ j ∈ range N, a j) atTop (𝓝 0))
    (hsum : Summable (fun i : ℕ => (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)) :
    Tendsto (fun N : ℕ => ∑ i ∈ range N, w i * a i) atTop
      (𝓝 (-(∑' i : ℕ, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j))) := by
  have hfin : ∀ N : ℕ, ∑ i ∈ range N, w i * a i
      = w (N - 1) * (∑ j ∈ range N, a j)
        - ∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j := by
    intro N
    have h := Finset.sum_range_by_parts w a N
    simpa [smul_eq_mul] using h
  have hpart : Tendsto (fun N : ℕ => ∑ i ∈ range (N - 1), (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)
      atTop (𝓝 (∑' i : ℕ, (w (i + 1) - w i) * ∑ j ∈ range (i + 1), a j)) :=
    hsum.hasSum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat 1)
  have := hbd.sub hpart
  rw [zero_sub] at this
  refine this.congr (fun N => ?_)
  exact (hfin N).symm

#print axioms RM08_T_abel_limit
