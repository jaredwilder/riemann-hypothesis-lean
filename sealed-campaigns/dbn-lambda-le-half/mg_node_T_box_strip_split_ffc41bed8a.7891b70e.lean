import Mathlib

theorem mg_node_T_box_strip_split_ffc41bed8a (s : ℂ) : s.re < 1 ∨ 1 ≤ s.re := by
  exact lt_or_ge s.re 1
