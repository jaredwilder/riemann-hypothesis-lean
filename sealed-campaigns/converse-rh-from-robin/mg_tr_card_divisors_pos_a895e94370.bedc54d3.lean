import Mathlib

theorem mg_tr_card_divisors_pos_a895e94370 (n : ℕ) (hn : 0 < n) : 0 < n.divisors.card := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)
