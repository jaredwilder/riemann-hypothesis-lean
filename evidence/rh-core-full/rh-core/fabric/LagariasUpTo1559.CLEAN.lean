import Mathlib

/-- harmonic number H_n as a real -/
noncomputable def Hs (n : ℕ) : ℝ := ∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)

/-- the Lagarias inequality at n -/
def Lag (n : ℕ) : Prop :=
  ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ Hs n + Real.exp (Hs n) * Real.log (Hs n)

theorem lagarias_of_bounds (n : ℕ) (L : ℝ)
    (h1 : L ≤ Real.exp (∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)) * Real.log (∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)))
    (h2 : ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ (∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)) + L) :
    ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ (∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)) +
      Real.exp (∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)) * Real.log (∑ k ∈ Finset.Icc (1:ℕ) n, (1:ℝ)/(k:ℝ)) := by
  linarith

theorem H_mono {m n : ℕ} (h : m ≤ n) : Hs m ≤ Hs n :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl h) (fun _ _ _ => by positivity)

theorem H_one (m : ℕ) (hm : 1 ≤ m) : 1 ≤ Hs m := by
  have h1 : Hs 1 = 1 := by simp [Hs]
  rw [← h1]; exact H_mono hm

theorem F_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    a + Real.exp a * Real.log a ≤ b + Real.exp b * Real.log b := by
  have h1 := Real.exp_le_exp.2 hab
  have h2 := Real.log_le_log (by linarith) hab
  have h3 := Real.log_nonneg ha
  have h5 := mul_le_mul h1 h2 h3 (Real.exp_pos b).le
  linarith

theorem lag_one : Lag 1 := by
  unfold Lag Hs; simp

theorem H_ge (m D c : ℕ) (hD : 0 < D) (h : c ≤ ∑ k ∈ Finset.Icc (1:ℕ) m, D / k) :
    (c:ℝ)/(D:ℝ) ≤ Hs m := by
  unfold Hs
  have hDr : (0:ℝ) < D := by exact_mod_cast hD
  rw [div_le_iff₀ hDr, Finset.sum_mul]
  calc (c:ℝ) ≤ ((∑ k ∈ Finset.Icc (1:ℕ) m, D / k : ℕ) : ℝ) := by exact_mod_cast h
    _ = ∑ k ∈ Finset.Icc (1:ℕ) m, ((D / k : ℕ) : ℝ) := by rw [Nat.cast_sum]
    _ ≤ ∑ k ∈ Finset.Icc (1:ℕ) m, 1 / (k:ℝ) * D := by
      apply Finset.sum_le_sum
      intro k _
      rw [one_div_mul_eq_div]
      exact Nat.cast_div_le

theorem exp6 (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 - x^6*(7/4320) ≤ Real.exp x ∧
    Real.exp x ≤ 1 + x + x^2/2 + x^3/6 + x^4/24 + x^5/120 + x^6*(7/4320) := by
  have hb := Real.exp_bound (x := x) (by rw [abs_of_nonneg hx0]; exact hx1) (n := 6) (by norm_num)
  rw [abs_of_nonneg hx0] at hb
  obtain ⟨h1, h2⟩ := abs_le.mp hb
  norm_num [Finset.sum_range_succ, Nat.factorial] at h1 h2
  constructor <;> linarith

theorem anchor (L h : ℝ) (k j : ℕ) (s : ℝ) (hh : 0 < h) (hx0 : 0 ≤ h - k) (hx1 : h - k ≤ 1)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hQ : (2.7182818286:ℝ)^j * (1 + s + s^2/2 + s^3/6 + s^4/24 + s^5/120 + s^6*(7/4320)) ≤ h)
    (ht : 0 < (j:ℝ) + s)
    (hL : L ≤ h + (2.7182818283:ℝ)^k * (1 + (h-k) + (h-k)^2/2 + (h-k)^3/6 + (h-k)^4/24 + (h-k)^5/120
      - (h-k)^6*(7/4320)) * ((j:ℝ) + s)) :
    L ≤ h + Real.exp h * Real.log h := by
  have hA : (2.7182818283:ℝ)^k * (1 + (h-k) + (h-k)^2/2 + (h-k)^3/6 + (h-k)^4/24 + (h-k)^5/120
      - (h-k)^6*(7/4320)) ≤ Real.exp h := by
    have e := (exp6 (h-k) hx0 hx1).1
    have hk : Real.exp h = Real.exp 1 ^ k * Real.exp (h - k) := by
      rw [Real.exp_one_pow, ← Real.exp_add]; congr 1; ring
    rw [hk]
    calc _ ≤ (2.7182818283:ℝ)^k * Real.exp (h - k) := mul_le_mul_of_nonneg_left e (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le k) (Real.exp_pos _).le
  have ht2 : (j:ℝ) + s ≤ Real.log h := by
    rw [← Real.log_exp ((j:ℝ)+s)]
    apply Real.log_le_log (Real.exp_pos _)
    have e := (exp6 s hs0 hs1).2
    have hk : Real.exp ((j:ℝ)+s) = Real.exp 1 ^ j * Real.exp s := by
      rw [Real.exp_one_pow, ← Real.exp_add]
    rw [hk]
    calc _ ≤ (2.7182818286:ℝ)^j * (1 + s + s^2/2 + s^3/6 + s^4/24 + s^5/120 + s^6*(7/4320)) :=
          mul_le_mul (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le j) e
            (Real.exp_pos s).le (by positivity)
      _ ≤ h := hQ
  have m1 := mul_le_mul_of_nonneg_right hA ht.le
  have m2 := mul_le_mul_of_nonneg_left ht2 (Real.exp_pos h).le
  linarith

theorem block (m e c : ℕ) (hm : 1 ≤ m)
    (hL : (c:ℝ) ≤ Hs m + Real.exp (Hs m) * Real.log (Hs m))
    (hs : ∀ n ∈ Finset.Icc m e, (∑ d ∈ n.divisors, d) ≤ c) : ∀ n ∈ Finset.Icc m e, Lag n := by
  intro n hn
  have h0 := hs n hn
  have hmn : m ≤ n := (Finset.mem_Icc.mp hn).1
  unfold Lag
  calc ((∑ d ∈ n.divisors, d : ℕ) : ℝ) ≤ c := by exact_mod_cast h0
    _ ≤ _ := hL
    _ ≤ _ := F_mono (H_one m hm) (H_mono hmn)

def sl (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sl n k + (if n % (k + 1) = 0 then k + 1 else 0)

theorem sl_eq (n k : ℕ) : sl n k = ∑ d ∈ Finset.range (k + 1), (if d ∣ n then d else 0) := by
  induction k with
  | zero => simp [sl]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, sl]
    simp [Nat.dvd_iff_mod_eq_zero]

theorem sigma_eq_sl (n : ℕ) : (∑ d ∈ n.divisors, d) = sl n n := by
  rw [sl_eq, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega), ← Finset.sum_filter]
  simp only [zero_dvd_iff, ite_self]
  rw [zero_add]
  rfl

def allOK (m len c : ℕ) : Bool := (List.range' m len).all (fun n => decide (sl n n ≤ c))

theorem allOK_spec (m e c : ℕ) (h : allOK m (e + 1 - m) c = true) :
    ∀ n ∈ Finset.Icc m e, (∑ d ∈ n.divisors, d) ≤ c := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  rw [sigma_eq_sl]
  unfold allOK at h
  rw [List.all_eq_true] at h
  have := h n (by rw [List.mem_range']; refine ⟨n - m, by omega, by omega⟩)
  simpa using this


theorem blk_2_2 : ∀ n ∈ Finset.Icc (2:ℕ) 2, Lag n := by
  apply block 2 2 3 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((1500000:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 2 1000000 1500000 (by norm_num) (by decide +kernel)))
    exact anchor _ (((1500000:ℕ):ℝ)/((1000000:ℕ):ℝ)) 1 0 (4053/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 2 2 3 (by decide +kernel)

theorem blk_3_3 : ∀ n ∈ Finset.Icc (3:ℕ) 3, Lag n := by
  apply block 3 3 4 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((1833333:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 3 1000000 1833333 (by norm_num) (by decide +kernel)))
    exact anchor _ (((1833333:ℕ):ℝ)/((1000000:ℕ):ℝ)) 1 0 (303/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 3 3 4 (by decide +kernel)

theorem blk_4_5 : ∀ n ∈ Finset.Icc (4:ℕ) 5, Lag n := by
  apply block 4 5 7 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2083333:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 4 1000000 2083333 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2083333:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 0 (3669/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 4 5 7 (by decide +kernel)

theorem blk_6_7 : ∀ n ∈ Finset.Icc (6:ℕ) 7, Lag n := by
  apply block 6 7 12 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2449999:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 6 1000000 2449999 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2449999:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 0 (8959/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 6 7 12 (by decide +kernel)

theorem blk_8_9 : ∀ n ∈ Finset.Icc (8:ℕ) 9, Lag n := by
  apply block 8 9 15 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2717856:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 8 1000000 2717856 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2717856:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 0 (9997/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 8 9 15 (by decide +kernel)

theorem blk_10_11 : ∀ n ∈ Finset.Icc (10:ℕ) 11, Lag n := by
  apply block 10 11 18 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2928967:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 10 1000000 2928967 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2928967:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 1 (149/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 10 11 18 (by decide +kernel)

theorem blk_12_15 : ∀ n ∈ Finset.Icc (12:ℕ) 15, Lag n := by
  apply block 12 15 28 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3103209:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 12 1000000 3103209 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3103209:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (1323/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 12 15 28 (by decide +kernel)

theorem blk_16_17 : ∀ n ∈ Finset.Icc (16:ℕ) 17, Lag n := by
  apply block 16 17 31 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3380726:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 16 1000000 3380726 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3380726:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (2179/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 16 17 31 (by decide +kernel)

theorem blk_18_23 : ∀ n ∈ Finset.Icc (18:ℕ) 23, Lag n := by
  apply block 18 23 42 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3495104:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 18 1000000 3495104 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3495104:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (157/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 18 23 42 (by decide +kernel)

theorem blk_24_29 : ∀ n ∈ Finset.Icc (24:ℕ) 29, Lag n := by
  apply block 24 29 60 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3775952:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 24 1000000 3775952 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3775952:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (657/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 24 29 60 (by decide +kernel)

theorem blk_30_35 : ∀ n ∈ Finset.Icc (30:ℕ) 35, Lag n := by
  apply block 30 35 72 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3994979:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 30 1000000 3994979 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3994979:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (3849/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 30 35 72 (by decide +kernel)

theorem blk_36_47 : ∀ n ∈ Finset.Icc (36:ℕ) 47, Lag n := by
  apply block 36 47 96 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4174549:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 36 1000000 4174549 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4174549:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (4289/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 36 47 96 (by decide +kernel)

theorem blk_48_59 : ∀ n ∈ Finset.Icc (48:ℕ) 59, Lag n := by
  apply block 48 59 124 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4458783:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 48 1000000 4458783 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4458783:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (4947/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 48 59 124 (by decide +kernel)

theorem blk_60_71 : ∀ n ∈ Finset.Icc (60:ℕ) 71, Lag n := by
  apply block 60 71 168 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4679850:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 60 1000000 4679850 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4679850:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (5431/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 60 71 168 (by decide +kernel)

theorem blk_72_83 : ∀ n ∈ Finset.Icc (72:ℕ) 83, Lag n := by
  apply block 72 83 195 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4860784:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 72 1000000 4860784 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4860784:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (581/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 72 83 195 (by decide +kernel)

theorem blk_84_95 : ∀ n ∈ Finset.Icc (84:ℕ) 95, Lag n := by
  apply block 84 95 234 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5013942:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 84 1000000 5013942 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5013942:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (6121/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 84 95 234 (by decide +kernel)

theorem blk_96_119 : ∀ n ∈ Finset.Icc (96:ℕ) 119, Lag n := by
  apply block 96 119 280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5146726:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 96 1000000 5146726 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5146726:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (3191/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 96 119 280 (by decide +kernel)

theorem blk_120_143 : ∀ n ∈ Finset.Icc (120:ℕ) 143, Lag n := by
  apply block 120 143 360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5368819:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 120 1000000 5368819 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5368819:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (1361/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 120 143 360 (by decide +kernel)

theorem blk_144_167 : ∀ n ∈ Finset.Icc (144:ℕ) 167, Lag n := by
  apply block 144 167 403 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5550437:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 144 1000000 5550437 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5550437:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (7137/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 144 167 403 (by decide +kernel)

theorem blk_168_179 : ∀ n ∈ Finset.Icc (168:ℕ) 179, Lag n := by
  apply block 168 179 480 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5704081:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 168 1000000 5704081 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5704081:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (741/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 168 179 480 (by decide +kernel)

theorem blk_180_209 : ∀ n ∈ Finset.Icc (180:ℕ) 209, Lag n := by
  apply block 180 209 546 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5772869:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 180 1000000 5772869 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5772869:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (753/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 180 209 546 (by decide +kernel)

theorem blk_210_239 : ∀ n ∈ Finset.Icc (210:ℕ) 239, Lag n := by
  apply block 210 239 600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5926611:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 210 1000000 5926611 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5926611:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (7793/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 210 239 600 (by decide +kernel)

theorem blk_240_287 : ∀ n ∈ Finset.Icc (240:ℕ) 287, Lag n := by
  apply block 240 287 744 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6059830:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 240 1000000 6059830 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6059830:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (1603/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 240 287 744 (by decide +kernel)

theorem blk_288_335 : ∀ n ∈ Finset.Icc (288:ℕ) 335, Lag n := by
  apply block 288 335 868 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6241788:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 288 1000000 6241788 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6241788:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (8311/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 288 335 868 (by decide +kernel)

theorem blk_336_359 : ∀ n ∈ Finset.Icc (336:ℕ) 359, Lag n := by
  apply block 336 359 992 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6395669:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 336 1000000 6395669 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6395669:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (1711/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 336 359 992 (by decide +kernel)

theorem blk_360_419 : ∀ n ∈ Finset.Icc (360:ℕ) 419, Lag n := by
  apply block 360 419 1170 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6464549:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 360 1000000 6464549 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6464549:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (4331/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 360 419 1170 (by decide +kernel)

theorem blk_420_479 : ∀ n ∈ Finset.Icc (420:ℕ) 479, Lag n := by
  apply block 420 479 1344 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6618473:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 420 1000000 6618473 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6618473:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (8897/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 420 479 1344 (by decide +kernel)

theorem blk_480_539 : ∀ n ∈ Finset.Icc (480:ℕ) 539, Lag n := by
  apply block 480 539 1560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6751828:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 480 1000000 6751828 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6751828:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (9097/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 480 539 1560 (by decide +kernel)

theorem blk_540_599 : ∀ n ∈ Finset.Icc (540:ℕ) 599, Lag n := by
  apply block 540 599 1680 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6869470:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 540 1000000 6869470 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6869470:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (9269/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 540 599 1680 (by decide +kernel)

theorem blk_600_719 : ∀ n ∈ Finset.Icc (600:ℕ) 719, Lag n := by
  apply block 600 719 2016 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6974713:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 600 1000000 6974713 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6974713:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (9421/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 600 719 2016 (by decide +kernel)

theorem blk_720_839 : ∀ n ∈ Finset.Icc (720:ℕ) 839, Lag n := by
  apply block 720 839 2418 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7156835:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 720 1000000 7156835 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7156835:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 1 (9679/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 720 839 2418 (by decide +kernel)

theorem blk_840_959 : ∀ n ∈ Finset.Icc (840:ℕ) 959, Lag n := by
  apply block 840 959 2880 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7310832:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 840 1000000 7310832 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7310832:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 1 (2473/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 840 959 2880 (by decide +kernel)

theorem blk_960_1079 : ∀ n ∈ Finset.Icc (960:ℕ) 1079, Lag n := by
  apply block 960 1079 3224 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7444229:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 960 1000000 7444229 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7444229:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (73/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 960 1079 3224 (by decide +kernel)

theorem blk_1080_1259 : ∀ n ∈ Finset.Icc (1080:ℕ) 1259, Lag n := by
  apply block 1080 1259 3844 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7561906:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1080 1000000 7561906 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7561906:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (23/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 1080 1259 3844 (by decide +kernel)

theorem blk_1260_1439 : ∀ n ∈ Finset.Icc (1260:ℕ) 1439, Lag n := by
  apply block 1260 1439 4368 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7715904:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1260 1000000 7715904 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7715904:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (431/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 1260 1439 4368 (by decide +kernel)

theorem blk_1440_1559 : ∀ n ∈ Finset.Icc (1440:ℕ) 1559, Lag n := by
  apply block 1440 1559 4914 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7849297:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1440 1000000 7849297 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7849297:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (603/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK_spec 1440 1559 4914 (by decide +kernel)

theorem lagarias_upto_1559 : ∀ n : ℕ, 1 ≤ n → n ≤ 1559 → Lag n := by
  intro n h1 h2
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact lag_one
  have hc : n ∈ Finset.Icc (2:ℕ) 2 ∨ n ∈ Finset.Icc (3:ℕ) 3 ∨ n ∈ Finset.Icc (4:ℕ) 5 ∨ n ∈ Finset.Icc (6:ℕ) 7 ∨ n ∈ Finset.Icc (8:ℕ) 9 ∨ n ∈ Finset.Icc (10:ℕ) 11 ∨ n ∈ Finset.Icc (12:ℕ) 15 ∨ n ∈ Finset.Icc (16:ℕ) 17 ∨ n ∈ Finset.Icc (18:ℕ) 23 ∨ n ∈ Finset.Icc (24:ℕ) 29 ∨ n ∈ Finset.Icc (30:ℕ) 35 ∨ n ∈ Finset.Icc (36:ℕ) 47 ∨ n ∈ Finset.Icc (48:ℕ) 59 ∨ n ∈ Finset.Icc (60:ℕ) 71 ∨ n ∈ Finset.Icc (72:ℕ) 83 ∨ n ∈ Finset.Icc (84:ℕ) 95 ∨ n ∈ Finset.Icc (96:ℕ) 119 ∨ n ∈ Finset.Icc (120:ℕ) 143 ∨ n ∈ Finset.Icc (144:ℕ) 167 ∨ n ∈ Finset.Icc (168:ℕ) 179 ∨ n ∈ Finset.Icc (180:ℕ) 209 ∨ n ∈ Finset.Icc (210:ℕ) 239 ∨ n ∈ Finset.Icc (240:ℕ) 287 ∨ n ∈ Finset.Icc (288:ℕ) 335 ∨ n ∈ Finset.Icc (336:ℕ) 359 ∨ n ∈ Finset.Icc (360:ℕ) 419 ∨ n ∈ Finset.Icc (420:ℕ) 479 ∨ n ∈ Finset.Icc (480:ℕ) 539 ∨ n ∈ Finset.Icc (540:ℕ) 599 ∨ n ∈ Finset.Icc (600:ℕ) 719 ∨ n ∈ Finset.Icc (720:ℕ) 839 ∨ n ∈ Finset.Icc (840:ℕ) 959 ∨ n ∈ Finset.Icc (960:ℕ) 1079 ∨ n ∈ Finset.Icc (1080:ℕ) 1259 ∨ n ∈ Finset.Icc (1260:ℕ) 1439 ∨ n ∈ Finset.Icc (1440:ℕ) 1559 := by simp only [Finset.mem_Icc]; omega
  rcases hc with hc | hc
  · exact blk_2_2 n hc
  rcases hc with hc | hc
  · exact blk_3_3 n hc
  rcases hc with hc | hc
  · exact blk_4_5 n hc
  rcases hc with hc | hc
  · exact blk_6_7 n hc
  rcases hc with hc | hc
  · exact blk_8_9 n hc
  rcases hc with hc | hc
  · exact blk_10_11 n hc
  rcases hc with hc | hc
  · exact blk_12_15 n hc
  rcases hc with hc | hc
  · exact blk_16_17 n hc
  rcases hc with hc | hc
  · exact blk_18_23 n hc
  rcases hc with hc | hc
  · exact blk_24_29 n hc
  rcases hc with hc | hc
  · exact blk_30_35 n hc
  rcases hc with hc | hc
  · exact blk_36_47 n hc
  rcases hc with hc | hc
  · exact blk_48_59 n hc
  rcases hc with hc | hc
  · exact blk_60_71 n hc
  rcases hc with hc | hc
  · exact blk_72_83 n hc
  rcases hc with hc | hc
  · exact blk_84_95 n hc
  rcases hc with hc | hc
  · exact blk_96_119 n hc
  rcases hc with hc | hc
  · exact blk_120_143 n hc
  rcases hc with hc | hc
  · exact blk_144_167 n hc
  rcases hc with hc | hc
  · exact blk_168_179 n hc
  rcases hc with hc | hc
  · exact blk_180_209 n hc
  rcases hc with hc | hc
  · exact blk_210_239 n hc
  rcases hc with hc | hc
  · exact blk_240_287 n hc
  rcases hc with hc | hc
  · exact blk_288_335 n hc
  rcases hc with hc | hc
  · exact blk_336_359 n hc
  rcases hc with hc | hc
  · exact blk_360_419 n hc
  rcases hc with hc | hc
  · exact blk_420_479 n hc
  rcases hc with hc | hc
  · exact blk_480_539 n hc
  rcases hc with hc | hc
  · exact blk_540_599 n hc
  rcases hc with hc | hc
  · exact blk_600_719 n hc
  rcases hc with hc | hc
  · exact blk_720_839 n hc
  rcases hc with hc | hc
  · exact blk_840_959 n hc
  rcases hc with hc | hc
  · exact blk_960_1079 n hc
  rcases hc with hc | hc
  · exact blk_1080_1259 n hc
  rcases hc with hc | hc
  · exact blk_1260_1439 n hc
  exact blk_1440_1559 n hc

#print axioms lagarias_upto_1559
#print axioms lagarias_of_bounds
