import Mathlib

theorem mg_x_L05_a1e0e52902 (x : ℝ) (hx : |x| < 1) (n : ℕ) : |(∑ i ∈ Finset.range n, x ^ (i + 1) / (i + 1)) + Real.log (1 - x)| ≤ |x| ^ (n + 1) / (1 - |x|) := by
  exact Real.abs_log_sub_add_sum_range_le hx n
