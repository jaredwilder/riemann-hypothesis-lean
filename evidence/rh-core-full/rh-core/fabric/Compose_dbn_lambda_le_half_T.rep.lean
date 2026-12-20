import Mathlib

set_option maxHeartbeats 400000

open Classical
theorem bank_0 (lam u : ℝ) : 0 < Real.exp (lam * u^2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_1 (n : ℕ) : 0 < ((n:ℝ)+1)^2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_2 (z : ℂ) : Complex.cos (z * ((0:ℝ):ℂ)) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_3 (x : ℝ) : Complex.cos (x:ℂ) = ((Real.cos x : ℝ) : ℂ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_4 (z : ℂ) : (z - (z.re : ℂ)).re = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_5 (g : ℝ → ℂ) : (∫ u in Set.Ioi (0:ℝ), g u * Complex.cos (((0:ℝ):ℂ) * (u:ℂ))) = ∫ u in Set.Ioi (0:ℝ), g u := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_6  : riemannZeta 2 = (Real.pi:ℂ) ^ 2 / 6 := by
  intros; exact?

theorem bank_7  : riemannZeta 4 = (Real.pi:ℂ) ^ 4 / 90 := by
  intros; exact?

theorem bank_8  : (∑ j ∈ Finset.range 1, (-1:ℂ) ^ j * ((Nat.choose 0 j : ℕ) : ℂ) / riemannZeta (2 + 2 * (j:ℂ))) = 1 / riemannZeta 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_9 (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_10  : ∑ j ∈ Finset.range 2, (-1:ℤ) ^ j * ((Nat.choose 1 j : ℕ) : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_11 (z : ℂ) (hz : z ≠ 0) : 1 / z ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_12 (z : ℂ) (hz : z ≠ 0) : z * (1 / z) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_13 (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_14 (s : ℂ) : |s.re| ≤ ‖s‖ := by
  intros; exact?

theorem bank_15 (s : ℂ) : s.re < 1 ∨ 1 ≤ s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_16 (x : ℝ) (hx : 1 < x) : riemannZeta (x:ℂ) ≠ 0 := by
  intros; exact?

theorem bank_17 (T T' : ℝ) (h : T ≤ T') (s : ℂ) (hs : |s.im| ≤ T) : |s.im| ≤ T' := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_18 (s : ℂ) (hs : 1 ≤ s.re) : 1 / riemannZeta s ≠ 0 ∨ riemannZeta s = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_19  : 0 < Real.log 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_20  : Complex.cos (0:ℂ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_21 (z : ℂ) : (∫ u in Set.Ioi (0:ℝ), (0:ℂ) * Complex.cos (z * u)) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_22 (lam u : ℝ) : Real.exp (lam * u^2) * 0 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_23 (u : ℝ) : 0 < 2 * Real.pi^2 * Real.exp (9*u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_24 (n : ℕ) (u : ℝ) : 0 < ((n:ℝ)+1)^4 * Real.exp (9*u) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_25  : ∑ d ∈ Nat.divisors 1, d = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_26  : ∑ d ∈ Nat.divisors 6, d = 12 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_27 (p : ℕ) (hp : p.Prime) : ∑ d ∈ Nat.divisors p, d = p + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_28  : ∑ k ∈ Finset.range 2, (1:ℝ) / ((k:ℝ) + 1) = 3 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_29  : ∑ k ∈ Finset.range 6, (1:ℝ) / ((k:ℝ) + 1) = 49 / 20 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_30 (a b : ℝ) : 0 ≤ a ^ 2 + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_31 (f : ℝ → ℝ) (x : ℝ) : 0 ≤ f x * f x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_32  : 0 < Real.sqrt Real.pi := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_33  : ∀ t : ℝ, 0 ≤ (∫ x : ℝ, Real.exp (-x ^ 2) * Real.cos (2 * Real.pi * t * x)) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_34 (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_35  : Complex.I.im = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_36 (lam u : ℝ) : 0 < Real.exp (lam * u^1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_37 (f : ℝ → ℂ) (h : ¬ MeasureTheory.Integrable f (MeasureTheory.volume.restrict (Set.Ioi (0:ℝ)))) : ∫ u in Set.Ioi (0:ℝ), f u = 0 := by
  intros; exact?

theorem bank_38 (x : ℝ) : ((x:ℝ):ℂ).im = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_39  : Real.log 1 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_40 (lam u : ℝ) : 0 < Real.exp (lam * u^4) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_41  : (3:ℝ) < Real.pi := by
  intros; exact?

theorem bank_42 (x : ℝ) : Real.cos x ≤ 1 := by
  intros; exact?

theorem bank_43  : 0 < Real.log 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_44 (lam : ℝ) (h : (1:ℝ)/2 ≤ lam) : 0 < lam := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_45 (x : ℝ) : -1 ≤ Real.cos x := by
  intros; exact?

theorem compose_dbn_lambda_le_half_T  : ∀ lam : ℝ, (1:ℝ)/2 ≤ lam → ∀ z : ℂ, (∫ u in Set.Ioi (0:ℝ), (Real.exp (lam * u^2) * (∑' n : ℕ, (2 * Real.pi^2 * ((n:ℝ)+1)^4 * Real.exp (9*u) - 3 * Real.pi * ((n:ℝ)+1)^2 * Real.exp (5*u)) * Real.exp (-Real.pi * ((n:ℝ)+1)^2 * Real.exp (4*u))) : ℂ) * Complex.cos (z * u)) = 0 → z.im = 0 := by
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
  | (linarith [bank_26, bank_27, bank_28, bank_29, bank_30, bank_31, bank_32, bank_33, bank_34, bank_35, bank_36, bank_37, bank_38, bank_39, bank_40, bank_41, bank_42, bank_43, bank_44, bank_45])

#print axioms compose_dbn_lambda_le_half_T
