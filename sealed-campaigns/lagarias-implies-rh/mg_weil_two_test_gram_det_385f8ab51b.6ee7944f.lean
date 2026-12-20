import Mathlib

theorem mg_weil_two_test_gram_det_385f8ab51b (x y z w : ℝ) (h11 : 0 ≤ x) (h22 : 0 ≤ w) (hdet : 0 ≤ x*w - y*z) (hsym : y = z) : 0 ≤ x*w - y*y := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
