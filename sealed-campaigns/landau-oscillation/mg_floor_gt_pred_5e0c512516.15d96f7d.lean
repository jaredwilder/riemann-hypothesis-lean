import Mathlib

theorem mg_floor_gt_pred_5e0c512516 (x : ℝ) : x < (⌊x⌋₊ : ℝ) + 1 := by
  exact Nat.lt_floor_add_one x
