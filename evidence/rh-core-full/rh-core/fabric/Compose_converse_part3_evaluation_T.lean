import Mathlib

set_option maxHeartbeats 400000

theorem bank_0  : 0 < Real.log 5041 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_1 (n : ℕ) (hn : 1 ≤ n) : 0 ≤ Real.log (n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_2  : 0 < Real.exp Real.eulerMascheroniConstant := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_3 (n : ℕ) : (0 : ℝ) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_4 (n : ℕ) (hn : 0 < n) : 1 ∈ n.divisors := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_5  : 0 < Real.log 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_6  : ∀ x : ℝ, 0 < x → Real.log x ≤ x - 1 := by
  intros; exact?

theorem bank_7  : 0 < Real.exp Real.eulerMascheroniConstant * Real.log 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_8  : ∀ x : ℝ, 1 ≤ x → 0 ≤ Real.log x := by
  intros; exact?

theorem bank_9  : (3:ℝ) < Real.pi := by
  intros; exact?

theorem bank_10 (s : ℂ) (hs : 1 ≤ s.re) (hne : s ≠ 1) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_11  : riemannZeta 0 = -1 / 2 := by
  intros; exact?

theorem bank_12  : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  intros; exact?

theorem bank_13  : (Real.pi : ℂ) ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_14  : ∀ n ∈ Finset.range 4, Nat.choose 3 n ≤ 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_15  : ∀ n ∈ Finset.range 6, Nat.choose 5 n ≤ 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_16  : ∀ n ∈ Finset.range 4, n * n ≤ 9 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_17 (x : ℝ) (hx : 1 ≤ x) : 0 ≤ x - 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_18  : ∀ n ∈ Finset.Icc 1 5, Nat.Prime n ∨ ¬ Nat.Prime n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_19  : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
  intros; exact?

theorem bank_20  : (0 : ℝ) < Real.pi ^ 2 / 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_21  : (0 : ℝ) < 6 / Real.pi ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_22  : Nat.choose 2 1 = 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_23  : ∀ j ∈ Finset.range 5, Nat.choose 4 j ≤ 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_24  : ∑ j ∈ Finset.range 1, (-1 : ℤ) ^ j * (Nat.choose 0 j : ℤ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_25  : ∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j * (Nat.choose 1 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_26  : ∑ j ∈ Finset.range 3, (-1 : ℤ) ^ j * (Nat.choose 2 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_27  : ∑ j ∈ Finset.range 5, (-1 : ℤ) ^ j * (Nat.choose 4 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_28  : ∀ k ∈ Finset.range 6, 0 ≤ (1 : ℤ) + (k : ℤ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_29  : ∀ k ∈ Finset.range 4, (Nat.choose (k + 1) 0 : ℕ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_30 (x : ℝ) : 0 < Real.exp x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_31 (x : ℝ) (hx : 1 < x) : 0 < Real.log x := by
  intros; exact?

theorem bank_32 (x : ℝ) : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_33 (x : ℝ) : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intros; exact?

theorem bank_34 (x : ℝ) : Real.sin x ≤ 1 := by
  intros; exact?

theorem bank_35 (x : ℝ) : |Real.cos x| ≤ 1 := by
  intros; exact?

theorem bank_36 (x : ℝ) (hx : 0 < x) : Real.exp (Real.log x) = x := by
  intros; exact?

theorem bank_37  : (∑ d ∈ Nat.divisors 6, d) = 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_38  : (∑ d ∈ Nat.divisors 8, d) = 15 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_39  : ∀ p ∈ Finset.filter Nat.Prime (Finset.range 30), 2 ≤ p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_40  : ∀ x ∈ Finset.Icc 2 10, 1 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_41  : ∀ k ∈ Finset.range 6, ∑ j ∈ Finset.range (k + 1), (1 : ℕ) = k + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_42  : Real.cos 0 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_43  : Real.sin (Real.pi / 2) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_44 (x : ℝ) (hx : 0 ≤ x) : 1 ≤ Real.exp x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_45  : (∑ d ∈ Nat.divisors 1, d) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_46  : (∑ d ∈ Nat.divisors 12, d) = 28 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_47  : (∑ d ∈ Nat.divisors 60, d) = 168 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_48  : (∑ d ∈ Nat.divisors 120, d) = 3 * 120 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_49 (p : ℕ) (hp : p.Prime) : ∑ d ∈ p.divisors, d = p + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_50  : (∑ d ∈ Nat.divisors 32, d) = 63 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_51  : ∀ n ∈ Finset.Icc 1 119, ∑ d ∈ n.divisors, d < 3 * n := by
  decide +kernel

theorem bank_52  : ∀ n ∈ Finset.Icc 1 60, ∑ d ∈ n.divisors, d ≤ n * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_53  : (∑ d ∈ Nat.divisors 720, d) = 2418 := by
  decide +kernel

theorem bank_54  : harmonic 1 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_55  : ((∑ d ∈ Nat.divisors 1, d : ℕ) : ℝ) ≤ ((harmonic 1 : ℚ) : ℝ) + Real.exp ((harmonic 1 : ℚ) : ℝ) * Real.log ((harmonic 1 : ℚ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_56  : ∀ n ∈ Finset.Icc 1 12, ∑ d ∈ n.divisors, d < 3 * n + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_57  : ∀ n ∈ Finset.Icc 1 60, ∑ d ∈ n.divisors, d ≤ 5 * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_58  : Nat.choose 1 1 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_59  : (0 : ℝ) < Real.pi ^ 4 / 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_60  : (0 : ℝ) < 3 / Real.pi ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_61  : ∀ n ∈ Finset.range 3, Nat.choose 5 n ≤ 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_62  : ∑ j ∈ Finset.range 6, (-1 : ℤ) ^ j * (Nat.choose 1 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_63  : ∀ n ∈ Finset.Icc 1 10, Nat.Prime n ∨ ¬ Nat.Prime n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_64  : ∀ p ∈ Finset.filter Nat.Prime (Finset.range 15), 2 ≤ p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_65  : ∀ x ∈ Finset.Icc 2 20, 1 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_66  : ∀ n ∈ Finset.Icc 1 30, ∑ d ∈ n.divisors, d ≤ n * n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_67  : ∀ n ∈ Finset.range 8, Nat.choose 1 n ≤ 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_68  : ∀ k ∈ Finset.range 3, ∑ j ∈ Finset.range (k + 1), (1 : ℕ) = k + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_69  : ∀ x ∈ Finset.Icc 4 10, 1 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_70  : ∀ n ∈ Finset.range 3, Nat.choose 2 n ≤ 10 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_71  : ∀ n ∈ Finset.Icc 1 6, ∑ d ∈ n.divisors, d < 3 * n + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_72  : ∀ n ∈ Finset.range 2, n * n ≤ 18 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_73  : ∀ n ∈ Finset.Icc 1 24, ∑ d ∈ n.divisors, d < 3 * n + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_74  : (0 : ℝ) < Real.pi ^ 2 / 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_75  : ∀ j ∈ Finset.range 2, Nat.choose 4 j ≤ 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_76  : ∀ j ∈ Finset.range 10, Nat.choose 2 j ≤ 6 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_77  : ∀ x ∈ Finset.Icc 4 20, 1 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range (x + 1)), 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_78  : 0 < Real.exp Real.eulerMascheroniConstant * Real.log 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_79  : ∑ j ∈ Finset.range 3, (-1 : ℤ) ^ j * (Nat.choose 1 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem compose_converse_part3_evaluation_T (c : ℝ) (hc : 0 < c) (hOsc : ∀ X : ℝ, ∃ x : ℝ, X ≤ x ∧ (∏ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), ((p:ℝ) / ((p:ℝ) - 1))) ≥ Real.exp Real.eulerMascheroniConstant * Real.log (∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) * (1 + c / Real.log x)) : ∃ n : ℕ, 5041 ≤ n ∧ Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤ ((∑ d ∈ n.divisors, d : ℕ) : ℝ) := by
  first
  | (exact bank_0)
  | (simpa using bank_0)
  | (exact bank_0 _)
  | (exact bank_1)
  | (simpa using bank_1)
  | (exact bank_1 _)
  | (exact bank_2)
  | (simpa using bank_2)
  | (exact bank_2 _)
  | (exact bank_3)
  | (simpa using bank_3)
  | (exact bank_3 _)
  | (exact bank_4)
  | (simpa using bank_4)
  | (exact bank_4 _)
  | (exact bank_5)
  | (simpa using bank_5)
  | (exact bank_5 _)
  | (exact bank_6)
  | (simpa using bank_6)
  | (exact bank_6 _)
  | (exact bank_7)
  | (simpa using bank_7)
  | (exact bank_7 _)
  | (exact bank_8)
  | (simpa using bank_8)
  | (exact bank_8 _)
  | (exact bank_9)
  | (simpa using bank_9)
  | (exact bank_9 _)
  | (exact bank_10)
  | (simpa using bank_10)
  | (exact bank_10 _)
  | (exact bank_11)
  | (simpa using bank_11)
  | (exact bank_11 _)
  | (exact bank_12)
  | (simpa using bank_12)
  | (exact bank_12 _)
  | (exact bank_13)
  | (simpa using bank_13)
  | (exact bank_13 _)
  | (exact bank_14)
  | (simpa using bank_14)
  | (exact bank_14 _)
  | (exact bank_15)
  | (simpa using bank_15)
  | (exact bank_15 _)
  | (exact bank_16)
  | (simpa using bank_16)
  | (exact bank_16 _)
  | (exact bank_17)
  | (simpa using bank_17)
  | (exact bank_17 _)
  | (exact bank_18)
  | (simpa using bank_18)
  | (exact bank_18 _)
  | (exact bank_19)
  | (simpa using bank_19)
  | (exact bank_19 _)
  | (exact bank_20)
  | (simpa using bank_20)
  | (exact bank_20 _)
  | (exact bank_21)
  | (simpa using bank_21)
  | (exact bank_21 _)
  | (exact bank_22)
  | (simpa using bank_22)
  | (exact bank_22 _)
  | (exact bank_23)
  | (simpa using bank_23)
  | (exact bank_23 _)
  | (exact bank_24)
  | (simpa using bank_24)
  | (exact bank_24 _)
  | (exact bank_25)
  | (simpa using bank_25)
  | (exact bank_25 _)
  | (exact bank_26)
  | (simpa using bank_26)
  | (exact bank_26 _)
  | (exact bank_27)
  | (simpa using bank_27)
  | (exact bank_27 _)
  | (exact bank_28)
  | (simpa using bank_28)
  | (exact bank_28 _)
  | (exact bank_29)
  | (simpa using bank_29)
  | (exact bank_29 _)
  | (exact bank_30)
  | (simpa using bank_30)
  | (exact bank_30 _)
  | (exact bank_31)
  | (simpa using bank_31)
  | (exact bank_31 _)
  | (exact bank_32)
  | (simpa using bank_32)
  | (exact bank_32 _)
  | (exact bank_33)
  | (simpa using bank_33)
  | (exact bank_33 _)
  | (exact bank_34)
  | (simpa using bank_34)
  | (exact bank_34 _)
  | (exact bank_35)
  | (simpa using bank_35)
  | (exact bank_35 _)
  | (exact bank_36)
  | (simpa using bank_36)
  | (exact bank_36 _)
  | (exact bank_37)
  | (simpa using bank_37)
  | (exact bank_37 _)
  | (exact bank_38)
  | (simpa using bank_38)
  | (exact bank_38 _)
  | (exact bank_39)
  | (simpa using bank_39)
  | (exact bank_39 _)
  | (exact bank_40)
  | (simpa using bank_40)
  | (exact bank_40 _)
  | (exact bank_41)
  | (simpa using bank_41)
  | (exact bank_41 _)
  | (exact bank_42)
  | (simpa using bank_42)
  | (exact bank_42 _)
  | (exact bank_43)
  | (simpa using bank_43)
  | (exact bank_43 _)
  | (exact bank_44)
  | (simpa using bank_44)
  | (exact bank_44 _)
  | (exact bank_45)
  | (simpa using bank_45)
  | (exact bank_45 _)
  | (exact bank_46)
  | (simpa using bank_46)
  | (exact bank_46 _)
  | (exact bank_47)
  | (simpa using bank_47)
  | (exact bank_47 _)
  | (exact bank_48)
  | (simpa using bank_48)
  | (exact bank_48 _)
  | (exact bank_49)
  | (simpa using bank_49)
  | (exact bank_49 _)
  | (exact bank_50)
  | (simpa using bank_50)
  | (exact bank_50 _)
  | (exact bank_51)
  | (simpa using bank_51)
  | (exact bank_51 _)
  | (exact bank_52)
  | (simpa using bank_52)
  | (exact bank_52 _)
  | (exact bank_53)
  | (simpa using bank_53)
  | (exact bank_53 _)
  | (exact bank_54)
  | (simpa using bank_54)
  | (exact bank_54 _)
  | (exact bank_55)
  | (simpa using bank_55)
  | (exact bank_55 _)
  | (exact bank_56)
  | (simpa using bank_56)
  | (exact bank_56 _)
  | (exact bank_57)
  | (simpa using bank_57)
  | (exact bank_57 _)
  | (exact bank_58)
  | (simpa using bank_58)
  | (exact bank_58 _)
  | (exact bank_59)
  | (simpa using bank_59)
  | (exact bank_59 _)
  | (exact bank_60)
  | (simpa using bank_60)
  | (exact bank_60 _)
  | (exact bank_61)
  | (simpa using bank_61)
  | (exact bank_61 _)
  | (exact bank_62)
  | (simpa using bank_62)
  | (exact bank_62 _)
  | (exact bank_63)
  | (simpa using bank_63)
  | (exact bank_63 _)
  | (exact bank_64)
  | (simpa using bank_64)
  | (exact bank_64 _)
  | (exact bank_65)
  | (simpa using bank_65)
  | (exact bank_65 _)
  | (exact bank_66)
  | (simpa using bank_66)
  | (exact bank_66 _)
  | (exact bank_67)
  | (simpa using bank_67)
  | (exact bank_67 _)
  | (exact bank_68)
  | (simpa using bank_68)
  | (exact bank_68 _)
  | (exact bank_69)
  | (simpa using bank_69)
  | (exact bank_69 _)
  | (exact bank_70)
  | (simpa using bank_70)
  | (exact bank_70 _)
  | (exact bank_71)
  | (simpa using bank_71)
  | (exact bank_71 _)
  | (exact bank_72)
  | (simpa using bank_72)
  | (exact bank_72 _)
  | (exact bank_73)
  | (simpa using bank_73)
  | (exact bank_73 _)
  | (exact bank_74)
  | (simpa using bank_74)
  | (exact bank_74 _)
  | (exact bank_75)
  | (simpa using bank_75)
  | (exact bank_75 _)
  | (exact bank_76)
  | (simpa using bank_76)
  | (exact bank_76 _)
  | (exact bank_77)
  | (simpa using bank_77)
  | (exact bank_77 _)
  | (exact bank_78)
  | (simpa using bank_78)
  | (exact bank_78 _)
  | (exact bank_79)
  | (simpa using bank_79)
  | (exact bank_79 _)
  | (exact bank_0 ‹_›)
  | (exact (bank_0).mp ‹_›)
  | (exact (bank_0).mpr ‹_›)
  | (exact bank_0 (by assumption))
  | (simpa using bank_0 ‹_›)
  | (exact bank_1 ‹_›)
  | (exact (bank_1).mp ‹_›)
  | (exact (bank_1).mpr ‹_›)
  | (exact bank_1 (by assumption))
  | (simpa using bank_1 ‹_›)
  | (exact bank_2 ‹_›)
  | (exact (bank_2).mp ‹_›)
  | (exact (bank_2).mpr ‹_›)
  | (exact bank_2 (by assumption))
  | (simpa using bank_2 ‹_›)
  | (exact bank_3 ‹_›)
  | (exact (bank_3).mp ‹_›)
  | (exact (bank_3).mpr ‹_›)
  | (exact bank_3 (by assumption))
  | (simpa using bank_3 ‹_›)
  | (exact bank_4 ‹_›)
  | (exact (bank_4).mp ‹_›)
  | (exact (bank_4).mpr ‹_›)
  | (exact bank_4 (by assumption))
  | (simpa using bank_4 ‹_›)
  | (exact bank_5 ‹_›)
  | (exact (bank_5).mp ‹_›)
  | (exact (bank_5).mpr ‹_›)
  | (exact bank_5 (by assumption))
  | (simpa using bank_5 ‹_›)
  | (exact bank_6 ‹_›)
  | (exact (bank_6).mp ‹_›)
  | (exact (bank_6).mpr ‹_›)
  | (exact bank_6 (by assumption))
  | (simpa using bank_6 ‹_›)
  | (exact bank_7 ‹_›)
  | (exact (bank_7).mp ‹_›)
  | (exact (bank_7).mpr ‹_›)
  | (exact bank_7 (by assumption))
  | (simpa using bank_7 ‹_›)
  | (exact bank_8 ‹_›)
  | (exact (bank_8).mp ‹_›)
  | (exact (bank_8).mpr ‹_›)
  | (exact bank_8 (by assumption))
  | (simpa using bank_8 ‹_›)
  | (exact bank_9 ‹_›)
  | (exact (bank_9).mp ‹_›)
  | (exact (bank_9).mpr ‹_›)
  | (exact bank_9 (by assumption))
  | (simpa using bank_9 ‹_›)
  | (exact bank_10 ‹_›)
  | (exact (bank_10).mp ‹_›)
  | (exact (bank_10).mpr ‹_›)
  | (exact bank_10 (by assumption))
  | (simpa using bank_10 ‹_›)
  | (exact bank_11 ‹_›)
  | (exact (bank_11).mp ‹_›)
  | (exact (bank_11).mpr ‹_›)
  | (exact bank_11 (by assumption))
  | (simpa using bank_11 ‹_›)
  | (exact bank_12 ‹_›)
  | (exact (bank_12).mp ‹_›)
  | (exact (bank_12).mpr ‹_›)
  | (exact bank_12 (by assumption))
  | (simpa using bank_12 ‹_›)
  | (exact bank_13 ‹_›)
  | (exact (bank_13).mp ‹_›)
  | (exact (bank_13).mpr ‹_›)
  | (exact bank_13 (by assumption))
  | (simpa using bank_13 ‹_›)
  | (exact bank_14 ‹_›)
  | (exact (bank_14).mp ‹_›)
  | (exact (bank_14).mpr ‹_›)
  | (exact bank_14 (by assumption))
  | (simpa using bank_14 ‹_›)
  | (exact bank_15 ‹_›)
  | (exact (bank_15).mp ‹_›)
  | (exact (bank_15).mpr ‹_›)
  | (exact bank_15 (by assumption))
  | (simpa using bank_15 ‹_›)
  | (exact bank_16 ‹_›)
  | (exact (bank_16).mp ‹_›)
  | (exact (bank_16).mpr ‹_›)
  | (exact bank_16 (by assumption))
  | (simpa using bank_16 ‹_›)
  | (exact bank_17 ‹_›)
  | (exact (bank_17).mp ‹_›)
  | (exact (bank_17).mpr ‹_›)
  | (exact bank_17 (by assumption))
  | (simpa using bank_17 ‹_›)
  | (exact bank_18 ‹_›)
  | (exact (bank_18).mp ‹_›)
  | (exact (bank_18).mpr ‹_›)
  | (exact bank_18 (by assumption))
  | (simpa using bank_18 ‹_›)
  | (exact bank_19 ‹_›)
  | (exact (bank_19).mp ‹_›)
  | (exact (bank_19).mpr ‹_›)
  | (exact bank_19 (by assumption))
  | (simpa using bank_19 ‹_›)
  | (exact bank_20 ‹_›)
  | (exact (bank_20).mp ‹_›)
  | (exact (bank_20).mpr ‹_›)
  | (exact bank_20 (by assumption))
  | (simpa using bank_20 ‹_›)
  | (exact bank_21 ‹_›)
  | (exact (bank_21).mp ‹_›)
  | (exact (bank_21).mpr ‹_›)
  | (exact bank_21 (by assumption))
  | (simpa using bank_21 ‹_›)
  | (exact bank_22 ‹_›)
  | (exact (bank_22).mp ‹_›)
  | (exact (bank_22).mpr ‹_›)
  | (exact bank_22 (by assumption))
  | (simpa using bank_22 ‹_›)
  | (exact bank_23 ‹_›)
  | (exact (bank_23).mp ‹_›)
  | (exact (bank_23).mpr ‹_›)
  | (exact bank_23 (by assumption))
  | (simpa using bank_23 ‹_›)
  | (exact bank_24 ‹_›)
  | (exact (bank_24).mp ‹_›)
  | (exact (bank_24).mpr ‹_›)
  | (exact bank_24 (by assumption))
  | (simpa using bank_24 ‹_›)
  | (exact bank_25 ‹_›)
  | (exact (bank_25).mp ‹_›)
  | (exact (bank_25).mpr ‹_›)
  | (exact bank_25 (by assumption))
  | (simpa using bank_25 ‹_›)
  | (exact bank_26 ‹_›)
  | (exact (bank_26).mp ‹_›)
  | (exact (bank_26).mpr ‹_›)
  | (exact bank_26 (by assumption))
  | (simpa using bank_26 ‹_›)
  | (exact bank_27 ‹_›)
  | (exact (bank_27).mp ‹_›)
  | (exact (bank_27).mpr ‹_›)
  | (exact bank_27 (by assumption))
  | (simpa using bank_27 ‹_›)
  | (exact bank_28 ‹_›)
  | (exact (bank_28).mp ‹_›)
  | (exact (bank_28).mpr ‹_›)
  | (exact bank_28 (by assumption))
  | (simpa using bank_28 ‹_›)
  | (exact bank_29 ‹_›)
  | (exact (bank_29).mp ‹_›)
  | (exact (bank_29).mpr ‹_›)
  | (exact bank_29 (by assumption))
  | (simpa using bank_29 ‹_›)
  | (exact bank_30 ‹_›)
  | (exact (bank_30).mp ‹_›)
  | (exact (bank_30).mpr ‹_›)
  | (exact bank_30 (by assumption))
  | (simpa using bank_30 ‹_›)
  | (exact bank_31 ‹_›)
  | (exact (bank_31).mp ‹_›)
  | (exact (bank_31).mpr ‹_›)
  | (exact bank_31 (by assumption))
  | (simpa using bank_31 ‹_›)
  | (exact bank_32 ‹_›)
  | (exact (bank_32).mp ‹_›)
  | (exact (bank_32).mpr ‹_›)
  | (exact bank_32 (by assumption))
  | (simpa using bank_32 ‹_›)
  | (exact bank_33 ‹_›)
  | (exact (bank_33).mp ‹_›)
  | (exact (bank_33).mpr ‹_›)
  | (exact bank_33 (by assumption))
  | (simpa using bank_33 ‹_›)
  | (exact bank_34 ‹_›)
  | (exact (bank_34).mp ‹_›)
  | (exact (bank_34).mpr ‹_›)
  | (exact bank_34 (by assumption))
  | (simpa using bank_34 ‹_›)
  | (exact bank_35 ‹_›)
  | (exact (bank_35).mp ‹_›)
  | (exact (bank_35).mpr ‹_›)
  | (exact bank_35 (by assumption))
  | (simpa using bank_35 ‹_›)
  | (exact bank_36 ‹_›)
  | (exact (bank_36).mp ‹_›)
  | (exact (bank_36).mpr ‹_›)
  | (exact bank_36 (by assumption))
  | (simpa using bank_36 ‹_›)
  | (exact bank_37 ‹_›)
  | (exact (bank_37).mp ‹_›)
  | (exact (bank_37).mpr ‹_›)
  | (exact bank_37 (by assumption))
  | (simpa using bank_37 ‹_›)
  | (exact bank_38 ‹_›)
  | (exact (bank_38).mp ‹_›)
  | (exact (bank_38).mpr ‹_›)
  | (exact bank_38 (by assumption))
  | (simpa using bank_38 ‹_›)
  | (exact bank_39 ‹_›)
  | (exact (bank_39).mp ‹_›)
  | (exact (bank_39).mpr ‹_›)
  | (exact bank_39 (by assumption))
  | (simpa using bank_39 ‹_›)
  | (exact bank_40 ‹_›)
  | (exact (bank_40).mp ‹_›)
  | (exact (bank_40).mpr ‹_›)
  | (exact bank_40 (by assumption))
  | (simpa using bank_40 ‹_›)
  | (exact bank_41 ‹_›)
  | (exact (bank_41).mp ‹_›)
  | (exact (bank_41).mpr ‹_›)
  | (exact bank_41 (by assumption))
  | (simpa using bank_41 ‹_›)
  | (exact bank_42 ‹_›)
  | (exact (bank_42).mp ‹_›)
  | (exact (bank_42).mpr ‹_›)
  | (exact bank_42 (by assumption))
  | (simpa using bank_42 ‹_›)
  | (exact bank_43 ‹_›)
  | (exact (bank_43).mp ‹_›)
  | (exact (bank_43).mpr ‹_›)
  | (exact bank_43 (by assumption))
  | (simpa using bank_43 ‹_›)
  | (exact bank_44 ‹_›)
  | (exact (bank_44).mp ‹_›)
  | (exact (bank_44).mpr ‹_›)
  | (exact bank_44 (by assumption))
  | (simpa using bank_44 ‹_›)
  | (exact bank_45 ‹_›)
  | (exact (bank_45).mp ‹_›)
  | (exact (bank_45).mpr ‹_›)
  | (exact bank_45 (by assumption))
  | (simpa using bank_45 ‹_›)
  | (exact bank_46 ‹_›)
  | (exact (bank_46).mp ‹_›)
  | (exact (bank_46).mpr ‹_›)
  | (exact bank_46 (by assumption))
  | (simpa using bank_46 ‹_›)
  | (exact bank_47 ‹_›)
  | (exact (bank_47).mp ‹_›)
  | (exact (bank_47).mpr ‹_›)
  | (exact bank_47 (by assumption))
  | (simpa using bank_47 ‹_›)
  | (exact bank_48 ‹_›)
  | (exact (bank_48).mp ‹_›)
  | (exact (bank_48).mpr ‹_›)
  | (exact bank_48 (by assumption))
  | (simpa using bank_48 ‹_›)
  | (exact bank_49 ‹_›)
  | (exact (bank_49).mp ‹_›)
  | (exact (bank_49).mpr ‹_›)
  | (exact bank_49 (by assumption))
  | (simpa using bank_49 ‹_›)
  | (exact bank_50 ‹_›)
  | (exact (bank_50).mp ‹_›)
  | (exact (bank_50).mpr ‹_›)
  | (exact bank_50 (by assumption))
  | (simpa using bank_50 ‹_›)
  | (exact bank_51 ‹_›)
  | (exact (bank_51).mp ‹_›)
  | (exact (bank_51).mpr ‹_›)
  | (exact bank_51 (by assumption))
  | (simpa using bank_51 ‹_›)
  | (exact bank_52 ‹_›)
  | (exact (bank_52).mp ‹_›)
  | (exact (bank_52).mpr ‹_›)
  | (exact bank_52 (by assumption))
  | (simpa using bank_52 ‹_›)
  | (exact bank_53 ‹_›)
  | (exact (bank_53).mp ‹_›)
  | (exact (bank_53).mpr ‹_›)
  | (exact bank_53 (by assumption))
  | (simpa using bank_53 ‹_›)
  | (exact bank_54 ‹_›)
  | (exact (bank_54).mp ‹_›)
  | (exact (bank_54).mpr ‹_›)
  | (exact bank_54 (by assumption))
  | (simpa using bank_54 ‹_›)
  | (exact bank_55 ‹_›)
  | (exact (bank_55).mp ‹_›)
  | (exact (bank_55).mpr ‹_›)
  | (exact bank_55 (by assumption))
  | (simpa using bank_55 ‹_›)
  | (exact bank_56 ‹_›)
  | (exact (bank_56).mp ‹_›)
  | (exact (bank_56).mpr ‹_›)
  | (exact bank_56 (by assumption))
  | (simpa using bank_56 ‹_›)
  | (exact bank_57 ‹_›)
  | (exact (bank_57).mp ‹_›)
  | (exact (bank_57).mpr ‹_›)
  | (exact bank_57 (by assumption))
  | (simpa using bank_57 ‹_›)
  | (exact bank_58 ‹_›)
  | (exact (bank_58).mp ‹_›)
  | (exact (bank_58).mpr ‹_›)
  | (exact bank_58 (by assumption))
  | (simpa using bank_58 ‹_›)
  | (exact bank_59 ‹_›)
  | (exact (bank_59).mp ‹_›)
  | (exact (bank_59).mpr ‹_›)
  | (exact bank_59 (by assumption))
  | (simpa using bank_59 ‹_›)
  | (exact bank_60 ‹_›)
  | (exact (bank_60).mp ‹_›)
  | (exact (bank_60).mpr ‹_›)
  | (exact bank_60 (by assumption))
  | (simpa using bank_60 ‹_›)
  | (exact bank_61 ‹_›)
  | (exact (bank_61).mp ‹_›)
  | (exact (bank_61).mpr ‹_›)
  | (exact bank_61 (by assumption))
  | (simpa using bank_61 ‹_›)
  | (exact bank_62 ‹_›)
  | (exact (bank_62).mp ‹_›)
  | (exact (bank_62).mpr ‹_›)
  | (exact bank_62 (by assumption))
  | (simpa using bank_62 ‹_›)
  | (exact bank_63 ‹_›)
  | (exact (bank_63).mp ‹_›)
  | (exact (bank_63).mpr ‹_›)
  | (exact bank_63 (by assumption))
  | (simpa using bank_63 ‹_›)
  | (exact bank_64 ‹_›)
  | (exact (bank_64).mp ‹_›)
  | (exact (bank_64).mpr ‹_›)
  | (exact bank_64 (by assumption))
  | (simpa using bank_64 ‹_›)
  | (exact bank_65 ‹_›)
  | (exact (bank_65).mp ‹_›)
  | (exact (bank_65).mpr ‹_›)
  | (exact bank_65 (by assumption))
  | (simpa using bank_65 ‹_›)
  | (exact bank_66 ‹_›)
  | (exact (bank_66).mp ‹_›)
  | (exact (bank_66).mpr ‹_›)
  | (exact bank_66 (by assumption))
  | (simpa using bank_66 ‹_›)
  | (exact bank_67 ‹_›)
  | (exact (bank_67).mp ‹_›)
  | (exact (bank_67).mpr ‹_›)
  | (exact bank_67 (by assumption))
  | (simpa using bank_67 ‹_›)
  | (exact bank_68 ‹_›)
  | (exact (bank_68).mp ‹_›)
  | (exact (bank_68).mpr ‹_›)
  | (exact bank_68 (by assumption))
  | (simpa using bank_68 ‹_›)
  | (exact bank_69 ‹_›)
  | (exact (bank_69).mp ‹_›)
  | (exact (bank_69).mpr ‹_›)
  | (exact bank_69 (by assumption))
  | (simpa using bank_69 ‹_›)
  | (exact bank_70 ‹_›)
  | (exact (bank_70).mp ‹_›)
  | (exact (bank_70).mpr ‹_›)
  | (exact bank_70 (by assumption))
  | (simpa using bank_70 ‹_›)
  | (exact bank_71 ‹_›)
  | (exact (bank_71).mp ‹_›)
  | (exact (bank_71).mpr ‹_›)
  | (exact bank_71 (by assumption))
  | (simpa using bank_71 ‹_›)
  | (exact bank_72 ‹_›)
  | (exact (bank_72).mp ‹_›)
  | (exact (bank_72).mpr ‹_›)
  | (exact bank_72 (by assumption))
  | (simpa using bank_72 ‹_›)
  | (exact bank_73 ‹_›)
  | (exact (bank_73).mp ‹_›)
  | (exact (bank_73).mpr ‹_›)
  | (exact bank_73 (by assumption))
  | (simpa using bank_73 ‹_›)
  | (exact bank_74 ‹_›)
  | (exact (bank_74).mp ‹_›)
  | (exact (bank_74).mpr ‹_›)
  | (exact bank_74 (by assumption))
  | (simpa using bank_74 ‹_›)
  | (exact bank_75 ‹_›)
  | (exact (bank_75).mp ‹_›)
  | (exact (bank_75).mpr ‹_›)
  | (exact bank_75 (by assumption))
  | (simpa using bank_75 ‹_›)
  | (exact bank_76 ‹_›)
  | (exact (bank_76).mp ‹_›)
  | (exact (bank_76).mpr ‹_›)
  | (exact bank_76 (by assumption))
  | (simpa using bank_76 ‹_›)
  | (exact bank_77 ‹_›)
  | (exact (bank_77).mp ‹_›)
  | (exact (bank_77).mpr ‹_›)
  | (exact bank_77 (by assumption))
  | (simpa using bank_77 ‹_›)
  | (exact bank_78 ‹_›)
  | (exact (bank_78).mp ‹_›)
  | (exact (bank_78).mpr ‹_›)
  | (exact bank_78 (by assumption))
  | (simpa using bank_78 ‹_›)
  | (exact bank_79 ‹_›)
  | (exact (bank_79).mp ‹_›)
  | (exact (bank_79).mpr ‹_›)
  | (exact bank_79 (by assumption))
  | (simpa using bank_79 ‹_›)
  | (linarith [bank_60, bank_61, bank_62, bank_63, bank_64, bank_65, bank_66, bank_67, bank_68, bank_69, bank_70, bank_71, bank_72, bank_73, bank_74, bank_75, bank_76, bank_77, bank_78, bank_79])

#print axioms compose_converse_part3_evaluation_T
