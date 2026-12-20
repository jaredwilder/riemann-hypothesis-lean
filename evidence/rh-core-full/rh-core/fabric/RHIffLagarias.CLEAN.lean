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

def sqs (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => sqs n k + (if n % (k + 1) = 0 ∧ (k + 1) * (k + 1) ≤ n then k + 1 else 0)
      + (if n % (k + 1) = 0 ∧ (k + 1) * (k + 1) < n then n / (k + 1) else 0)

theorem sqs_eq (n k : ℕ) : sqs n k = ∑ d ∈ Finset.range (k + 1),
    ((if d ∣ n ∧ d * d ≤ n then d else 0) + (if d ∣ n ∧ d * d < n then n / d else 0)) := by
  induction k with
  | zero => simp [sqs]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih, sqs]
    simp [Nat.dvd_iff_mod_eq_zero, add_assoc]

theorem sigma_le_sqs (n b : ℕ) (hb : n < (b + 1) * (b + 1)) : (∑ d ∈ n.divisors, d) ≤ sqs n b := by
  rw [sqs_eq, Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
    ← Finset.sum_filter_add_sum_filter_not n.divisors (fun e => e * e ≤ n)]
  apply add_le_add
  · refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro e he
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range] at he ⊢
    refine ⟨?_, he.1.1, he.2⟩
    by_contra hc
    push_neg at hc
    have : (b + 1) * (b + 1) ≤ e * e := Nat.mul_le_mul hc hc
    omega
  · have hdiv : ∀ e ∈ Finset.filter (fun e => ¬ e * e ≤ n) n.divisors, n / (n / e) = e := by
      intro e he
      simp only [Finset.mem_filter, Nat.mem_divisors] at he
      exact Nat.div_div_self he.1.1 he.1.2
    calc (∑ e ∈ Finset.filter (fun e => ¬ e * e ≤ n) n.divisors, e)
        = ∑ e ∈ Finset.filter (fun e => ¬ e * e ≤ n) n.divisors, n / (n / e) :=
          Finset.sum_congr rfl (fun e he => (hdiv e he).symm)
      _ = ∑ d ∈ (Finset.filter (fun e => ¬ e * e ≤ n) n.divisors).image (fun e => n / e), n / d := by
          rw [Finset.sum_image]
          intro x hx y hy hxy
          rw [← hdiv x hx, ← hdiv y hy]
          exact congrArg (fun z => n / z) hxy
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
          intro d hd
          simp only [Finset.mem_image, Finset.mem_filter, Nat.mem_divisors] at hd
          obtain ⟨e, ⟨⟨he, hn⟩, hee⟩, rfl⟩ := hd
          push_neg at hee
          have hde : n / e * e = n := Nat.div_mul_cancel he
          have hlt : n / e < e := by
            by_contra hc; push_neg at hc
            have := Nat.mul_le_mul_right e hc
            omega
          have h1 : n / e * (n / e) < n := by
            calc n / e * (n / e) < n / e * e := by
                  rcases Nat.eq_zero_or_pos (n / e) with h0 | h0
                  · rw [h0] at hde; omega
                  · exact Nat.mul_lt_mul_of_pos_left hlt h0
              _ = n := hde
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨?_, Nat.div_dvd_of_dvd he, h1⟩
          by_contra hc; push_neg at hc
          have : (b + 1) * (b + 1) ≤ n / e * (n / e) := Nat.mul_le_mul hc hc
          omega

def allOK2 (m len c b : ℕ) : Bool := (List.range' m len).all (fun n => decide (sqs n b ≤ c))

theorem allOK2_spec (m e c b : ℕ) (hb : e < (b + 1) * (b + 1)) (h : allOK2 m (e + 1 - m) c b = true) :
    ∀ n ∈ Finset.Icc m e, (∑ d ∈ n.divisors, d) ≤ c := by
  intro n hn
  rw [Finset.mem_Icc] at hn
  refine le_trans (sigma_le_sqs n b (by omega)) ?_
  unfold allOK2 at h
  rw [List.all_eq_true] at h
  have := h n (by rw [List.mem_range']; refine ⟨n - m, by omega, by omega⟩)
  simpa using this


theorem blk_2_2 : ∀ n ∈ Finset.Icc (2:ℕ) 2, Lag n := by
  apply block 2 2 3 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((1500000:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 2 1000000 1500000 (by norm_num) (by decide +kernel)))
    exact anchor _ (((1500000:ℕ):ℝ)/((1000000:ℕ):ℝ)) 1 0 (4053/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 2 2 3 1 (by norm_num) (by decide +kernel)

theorem blk_3_3 : ∀ n ∈ Finset.Icc (3:ℕ) 3, Lag n := by
  apply block 3 3 4 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((1833333:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 3 1000000 1833333 (by norm_num) (by decide +kernel)))
    exact anchor _ (((1833333:ℕ):ℝ)/((1000000:ℕ):ℝ)) 1 0 (303/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 3 3 4 1 (by norm_num) (by decide +kernel)

theorem blk_4_5 : ∀ n ∈ Finset.Icc (4:ℕ) 5, Lag n := by
  apply block 4 5 7 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2083333:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 4 1000000 2083333 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2083333:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 0 (3669/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 4 5 7 2 (by norm_num) (by decide +kernel)

theorem blk_6_7 : ∀ n ∈ Finset.Icc (6:ℕ) 7, Lag n := by
  apply block 6 7 12 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2449999:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 6 1000000 2449999 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2449999:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 0 (8959/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 6 7 12 2 (by norm_num) (by decide +kernel)

theorem blk_8_9 : ∀ n ∈ Finset.Icc (8:ℕ) 9, Lag n := by
  apply block 8 9 15 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2717856:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 8 1000000 2717856 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2717856:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 0 (9997/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 8 9 15 3 (by norm_num) (by decide +kernel)

theorem blk_10_11 : ∀ n ∈ Finset.Icc (10:ℕ) 11, Lag n := by
  apply block 10 11 18 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((2928967:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 10 1000000 2928967 (by norm_num) (by decide +kernel)))
    exact anchor _ (((2928967:ℕ):ℝ)/((1000000:ℕ):ℝ)) 2 1 (149/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 10 11 18 3 (by norm_num) (by decide +kernel)

theorem blk_12_15 : ∀ n ∈ Finset.Icc (12:ℕ) 15, Lag n := by
  apply block 12 15 28 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3103209:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 12 1000000 3103209 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3103209:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (1323/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 12 15 28 3 (by norm_num) (by decide +kernel)

theorem blk_16_17 : ∀ n ∈ Finset.Icc (16:ℕ) 17, Lag n := by
  apply block 16 17 31 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3380726:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 16 1000000 3380726 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3380726:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (2179/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 16 17 31 4 (by norm_num) (by decide +kernel)

theorem blk_18_23 : ∀ n ∈ Finset.Icc (18:ℕ) 23, Lag n := by
  apply block 18 23 42 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3495104:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 18 1000000 3495104 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3495104:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (157/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 18 23 42 4 (by norm_num) (by decide +kernel)

theorem blk_24_29 : ∀ n ∈ Finset.Icc (24:ℕ) 29, Lag n := by
  apply block 24 29 60 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3775952:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 24 1000000 3775952 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3775952:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (657/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 24 29 60 5 (by norm_num) (by decide +kernel)

theorem blk_30_35 : ∀ n ∈ Finset.Icc (30:ℕ) 35, Lag n := by
  apply block 30 35 72 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((3994979:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 30 1000000 3994979 (by norm_num) (by decide +kernel)))
    exact anchor _ (((3994979:ℕ):ℝ)/((1000000:ℕ):ℝ)) 3 1 (3849/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 30 35 72 5 (by norm_num) (by decide +kernel)

theorem blk_36_47 : ∀ n ∈ Finset.Icc (36:ℕ) 47, Lag n := by
  apply block 36 47 96 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4174549:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 36 1000000 4174549 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4174549:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (4289/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 36 47 96 6 (by norm_num) (by decide +kernel)

theorem blk_48_59 : ∀ n ∈ Finset.Icc (48:ℕ) 59, Lag n := by
  apply block 48 59 124 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4458783:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 48 1000000 4458783 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4458783:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (4947/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 48 59 124 7 (by norm_num) (by decide +kernel)

theorem blk_60_71 : ∀ n ∈ Finset.Icc (60:ℕ) 71, Lag n := by
  apply block 60 71 168 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4679850:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 60 1000000 4679850 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4679850:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (5431/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 60 71 168 8 (by norm_num) (by decide +kernel)

theorem blk_72_83 : ∀ n ∈ Finset.Icc (72:ℕ) 83, Lag n := by
  apply block 72 83 195 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((4860784:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 72 1000000 4860784 (by norm_num) (by decide +kernel)))
    exact anchor _ (((4860784:ℕ):ℝ)/((1000000:ℕ):ℝ)) 4 1 (581/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 72 83 195 9 (by norm_num) (by decide +kernel)

theorem blk_84_95 : ∀ n ∈ Finset.Icc (84:ℕ) 95, Lag n := by
  apply block 84 95 234 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5013942:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 84 1000000 5013942 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5013942:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (6121/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 84 95 234 9 (by norm_num) (by decide +kernel)

theorem blk_96_119 : ∀ n ∈ Finset.Icc (96:ℕ) 119, Lag n := by
  apply block 96 119 280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5146726:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 96 1000000 5146726 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5146726:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (3191/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 96 119 280 10 (by norm_num) (by decide +kernel)

theorem blk_120_143 : ∀ n ∈ Finset.Icc (120:ℕ) 143, Lag n := by
  apply block 120 143 360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5368819:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 120 1000000 5368819 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5368819:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (1361/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 120 143 360 11 (by norm_num) (by decide +kernel)

theorem blk_144_167 : ∀ n ∈ Finset.Icc (144:ℕ) 167, Lag n := by
  apply block 144 167 403 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5550437:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 144 1000000 5550437 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5550437:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (7137/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 144 167 403 12 (by norm_num) (by decide +kernel)

theorem blk_168_179 : ∀ n ∈ Finset.Icc (168:ℕ) 179, Lag n := by
  apply block 168 179 480 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5704081:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 168 1000000 5704081 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5704081:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (741/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 168 179 480 13 (by norm_num) (by decide +kernel)

theorem blk_180_209 : ∀ n ∈ Finset.Icc (180:ℕ) 209, Lag n := by
  apply block 180 209 546 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5772869:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 180 1000000 5772869 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5772869:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (753/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 180 209 546 14 (by norm_num) (by decide +kernel)

theorem blk_210_239 : ∀ n ∈ Finset.Icc (210:ℕ) 239, Lag n := by
  apply block 210 239 600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((5926611:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 210 1000000 5926611 (by norm_num) (by decide +kernel)))
    exact anchor _ (((5926611:ℕ):ℝ)/((1000000:ℕ):ℝ)) 5 1 (7793/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 210 239 600 15 (by norm_num) (by decide +kernel)

theorem blk_240_287 : ∀ n ∈ Finset.Icc (240:ℕ) 287, Lag n := by
  apply block 240 287 744 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6059830:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 240 1000000 6059830 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6059830:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (1603/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 240 287 744 16 (by norm_num) (by decide +kernel)

theorem blk_288_335 : ∀ n ∈ Finset.Icc (288:ℕ) 335, Lag n := by
  apply block 288 335 868 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6241788:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 288 1000000 6241788 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6241788:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (8311/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 288 335 868 18 (by norm_num) (by decide +kernel)

theorem blk_336_359 : ∀ n ∈ Finset.Icc (336:ℕ) 359, Lag n := by
  apply block 336 359 992 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6395669:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 336 1000000 6395669 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6395669:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (1711/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 336 359 992 18 (by norm_num) (by decide +kernel)

theorem blk_360_419 : ∀ n ∈ Finset.Icc (360:ℕ) 419, Lag n := by
  apply block 360 419 1170 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6464549:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 360 1000000 6464549 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6464549:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (4331/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 360 419 1170 20 (by norm_num) (by decide +kernel)

theorem blk_420_479 : ∀ n ∈ Finset.Icc (420:ℕ) 479, Lag n := by
  apply block 420 479 1344 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6618473:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 420 1000000 6618473 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6618473:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (8897/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 420 479 1344 21 (by norm_num) (by decide +kernel)

theorem blk_480_539 : ∀ n ∈ Finset.Icc (480:ℕ) 539, Lag n := by
  apply block 480 539 1560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6751828:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 480 1000000 6751828 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6751828:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (9097/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 480 539 1560 23 (by norm_num) (by decide +kernel)

theorem blk_540_599 : ∀ n ∈ Finset.Icc (540:ℕ) 599, Lag n := by
  apply block 540 599 1680 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6869470:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 540 1000000 6869470 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6869470:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (9269/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 540 599 1680 24 (by norm_num) (by decide +kernel)

theorem blk_600_719 : ∀ n ∈ Finset.Icc (600:ℕ) 719, Lag n := by
  apply block 600 719 2016 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((6974713:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 600 1000000 6974713 (by norm_num) (by decide +kernel)))
    exact anchor _ (((6974713:ℕ):ℝ)/((1000000:ℕ):ℝ)) 6 1 (9421/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 600 719 2016 26 (by norm_num) (by decide +kernel)

theorem blk_720_839 : ∀ n ∈ Finset.Icc (720:ℕ) 839, Lag n := by
  apply block 720 839 2418 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7156835:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 720 1000000 7156835 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7156835:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 1 (9679/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 720 839 2418 28 (by norm_num) (by decide +kernel)

theorem blk_840_959 : ∀ n ∈ Finset.Icc (840:ℕ) 959, Lag n := by
  apply block 840 959 2880 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7310832:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 840 1000000 7310832 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7310832:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 1 (2473/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 840 959 2880 30 (by norm_num) (by decide +kernel)

theorem blk_960_1079 : ∀ n ∈ Finset.Icc (960:ℕ) 1079, Lag n := by
  apply block 960 1079 3224 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7444229:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 960 1000000 7444229 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7444229:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (73/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 960 1079 3224 32 (by norm_num) (by decide +kernel)

theorem blk_1080_1259 : ∀ n ∈ Finset.Icc (1080:ℕ) 1259, Lag n := by
  apply block 1080 1259 3844 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7561906:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1080 1000000 7561906 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7561906:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (23/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 1080 1259 3844 35 (by norm_num) (by decide +kernel)

theorem blk_1260_1439 : ∀ n ∈ Finset.Icc (1260:ℕ) 1439, Lag n := by
  apply block 1260 1439 4368 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7715904:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1260 1000000 7715904 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7715904:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (431/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 1260 1439 4368 37 (by norm_num) (by decide +kernel)

theorem blk_1440_1679 : ∀ n ∈ Finset.Icc (1440:ℕ) 1679, Lag n := by
  apply block 1440 1679 5082 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((7849297:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1440 1000000 7849297 (by norm_num) (by decide +kernel)))
    exact anchor _ (((7849297:ℕ):ℝ)/((1000000:ℕ):ℝ)) 7 2 (603/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 1440 1679 5082 40 (by norm_num) (by decide +kernel)

theorem blk_1680_1979 : ∀ n ∈ Finset.Icc (1680:ℕ) 1979, Lag n := by
  apply block 1680 1979 6120 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8003280:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1680 1000000 8003280 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8003280:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (797/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 1680 1979 6120 44 (by norm_num) (by decide +kernel)

theorem blk_1980_2159 : ∀ n ∈ Finset.Icc (1980:ℕ) 2159, Lag n := by
  apply block 1980 2159 6944 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8167393:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 1980 1000000 8167393 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8167393:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (1/10) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 1980 2159 6944 46 (by norm_num) (by decide +kernel)

theorem blk_2160_2519 : ∀ n ∈ Finset.Icc (2160:ℕ) 2519, Lag n := by
  apply block 2160 2519 7812 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8254298:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 2160 1000000 8254298 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8254298:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (553/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 2160 2519 7812 50 (by norm_num) (by decide +kernel)

theorem blk_2520_2879 : ∀ n ∈ Finset.Icc (2520:ℕ) 2879, Lag n := by
  apply block 2520 2879 9360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8408239:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 2520 1000000 8408239 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8408239:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (1291/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 2520 2879 9360 53 (by norm_num) (by decide +kernel)

theorem blk_2880_3359 : ∀ n ∈ Finset.Icc (2880:ℕ) 3359, Lag n := by
  apply block 2880 3359 10890 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8541565:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 2880 1000000 8541565 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8541565:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (181/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 2880 3359 10890 57 (by norm_num) (by decide +kernel)

theorem blk_3360_3779 : ∀ n ∈ Finset.Icc (3360:ℕ) 3779, Lag n := by
  apply block 3360 3779 12493 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8695451:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 3360 1000000 8695451 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8695451:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (1627/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 3360 3779 12493 61 (by norm_num) (by decide +kernel)

theorem blk_3780_4199 : ∀ n ∈ Finset.Icc (3780:ℕ) 4199, Lag n := by
  apply block 3780 4199 14040 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8813011:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 3780 1000000 8813011 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8813011:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (1761/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 3780 4199 14040 64 (by norm_num) (by decide +kernel)

theorem blk_4200_4679 : ∀ n ∈ Finset.Icc (4200:ℕ) 4679, Lag n := by
  apply block 4200 4679 16128 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((8918154:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 4200 1000000 8918154 (by norm_num) (by decide +kernel)))
    exact anchor _ (((8918154:ℕ):ℝ)/((1000000:ℕ):ℝ)) 8 2 (1879/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 4200 4679 16128 68 (by norm_num) (by decide +kernel)

theorem blk_4680_5039 : ∀ n ∈ Finset.Icc (4680:ℕ) 5039, Lag n := by
  apply block 4680 5039 16380 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((9026114:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 4680 1000000 9026114 (by norm_num) (by decide +kernel)))
    exact anchor _ (((9026114:ℕ):ℝ)/((1000000:ℕ):ℝ)) 9 2 (1/5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 4680 5039 16380 70 (by norm_num) (by decide +kernel)

theorem blk_5040_5040 : ∀ n ∈ Finset.Icc (5040:ℕ) 5040, Lag n := by
  apply block 5040 5040 19344 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((9100034:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 5040 1000000 9100034 (by norm_num) (by decide +kernel)))
    exact anchor _ (((9100034:ℕ):ℝ)/((1000000:ℕ):ℝ)) 9 2 (2081/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 5040 5040 19344 70 (by norm_num) (by decide +kernel)

theorem lagarias_upto_5040 : ∀ n : ℕ, 1 ≤ n → n ≤ 5040 → Lag n := by
  intro n h1 h2
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    exact lag_one
  have hc : n ∈ Finset.Icc (2:ℕ) 2 ∨ n ∈ Finset.Icc (3:ℕ) 3 ∨ n ∈ Finset.Icc (4:ℕ) 5 ∨ n ∈ Finset.Icc (6:ℕ) 7 ∨ n ∈ Finset.Icc (8:ℕ) 9 ∨ n ∈ Finset.Icc (10:ℕ) 11 ∨ n ∈ Finset.Icc (12:ℕ) 15 ∨ n ∈ Finset.Icc (16:ℕ) 17 ∨ n ∈ Finset.Icc (18:ℕ) 23 ∨ n ∈ Finset.Icc (24:ℕ) 29 ∨ n ∈ Finset.Icc (30:ℕ) 35 ∨ n ∈ Finset.Icc (36:ℕ) 47 ∨ n ∈ Finset.Icc (48:ℕ) 59 ∨ n ∈ Finset.Icc (60:ℕ) 71 ∨ n ∈ Finset.Icc (72:ℕ) 83 ∨ n ∈ Finset.Icc (84:ℕ) 95 ∨ n ∈ Finset.Icc (96:ℕ) 119 ∨ n ∈ Finset.Icc (120:ℕ) 143 ∨ n ∈ Finset.Icc (144:ℕ) 167 ∨ n ∈ Finset.Icc (168:ℕ) 179 ∨ n ∈ Finset.Icc (180:ℕ) 209 ∨ n ∈ Finset.Icc (210:ℕ) 239 ∨ n ∈ Finset.Icc (240:ℕ) 287 ∨ n ∈ Finset.Icc (288:ℕ) 335 ∨ n ∈ Finset.Icc (336:ℕ) 359 ∨ n ∈ Finset.Icc (360:ℕ) 419 ∨ n ∈ Finset.Icc (420:ℕ) 479 ∨ n ∈ Finset.Icc (480:ℕ) 539 ∨ n ∈ Finset.Icc (540:ℕ) 599 ∨ n ∈ Finset.Icc (600:ℕ) 719 ∨ n ∈ Finset.Icc (720:ℕ) 839 ∨ n ∈ Finset.Icc (840:ℕ) 959 ∨ n ∈ Finset.Icc (960:ℕ) 1079 ∨ n ∈ Finset.Icc (1080:ℕ) 1259 ∨ n ∈ Finset.Icc (1260:ℕ) 1439 ∨ n ∈ Finset.Icc (1440:ℕ) 1679 ∨ n ∈ Finset.Icc (1680:ℕ) 1979 ∨ n ∈ Finset.Icc (1980:ℕ) 2159 ∨ n ∈ Finset.Icc (2160:ℕ) 2519 ∨ n ∈ Finset.Icc (2520:ℕ) 2879 ∨ n ∈ Finset.Icc (2880:ℕ) 3359 ∨ n ∈ Finset.Icc (3360:ℕ) 3779 ∨ n ∈ Finset.Icc (3780:ℕ) 4199 ∨ n ∈ Finset.Icc (4200:ℕ) 4679 ∨ n ∈ Finset.Icc (4680:ℕ) 5039 ∨ n ∈ Finset.Icc (5040:ℕ) 5040 := by simp only [Finset.mem_Icc]; omega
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
  rcases hc with hc | hc
  · exact blk_1440_1679 n hc
  rcases hc with hc | hc
  · exact blk_1680_1979 n hc
  rcases hc with hc | hc
  · exact blk_1980_2159 n hc
  rcases hc with hc | hc
  · exact blk_2160_2519 n hc
  rcases hc with hc | hc
  · exact blk_2520_2879 n hc
  rcases hc with hc | hc
  · exact blk_2880_3359 n hc
  rcases hc with hc | hc
  · exact blk_3360_3779 n hc
  rcases hc with hc | hc
  · exact blk_3780_4199 n hc
  rcases hc with hc | hc
  · exact blk_4200_4679 n hc
  rcases hc with hc | hc
  · exact blk_4680_5039 n hc
  exact blk_5040_5040 n hc

-- @@PRELUDE_END
theorem Hs_eq_harmonic (n : ℕ) : Hs n = (harmonic n : ℝ) := by
  unfold Hs
  rw [harmonic_eq_sum_Icc]
  push_cast
  simp [one_div]

theorem harmonic_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log n + Real.eulerMascheroniConstant ≤ Hs n := by
  have h := Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' n
  have hn0 : n ≠ 0 := by omega
  rw [Real.eulerMascheroniSeq', if_neg hn0] at h
  rw [Hs_eq_harmonic]
  linarith

theorem lag_of_robin_at (n : ℕ) (hn : 5041 ≤ n)
    (hH : Real.log n + Real.eulerMascheroniConstant ≤ Hs n)
    (hR : ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    Lag n := by
  have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hlogn : 0 < Real.log n := Real.log_pos hn1
  have hγ : 0 < Real.eulerMascheroniConstant := lt_trans (by norm_num) Real.one_half_lt_eulerMascheroniConstant
  have hHpos : 0 < Hs n := by linarith
  -- log n > 1 (n > e), so log log n > 0
  have he : Real.exp 1 < (n:ℝ) := by
    have : Real.exp 1 < 3 := by
      have := Real.exp_one_lt_d9; linarith
    have h3 : (3:ℝ) ≤ n := by exact_mod_cast (show 3 ≤ n by omega)
    linarith
  have hlog1 : 1 < Real.log n := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) he
  have hll : 0 < Real.log (Real.log n) := Real.log_pos hlog1
  -- exp(H_n) >= e^gamma * n
  have hexp : Real.exp Real.eulerMascheroniConstant * n ≤ Real.exp (Hs n) := by
    have : Real.exp (Real.log n + Real.eulerMascheroniConstant) ≤ Real.exp (Hs n) := Real.exp_le_exp.mpr hH
    rw [Real.exp_add, Real.exp_log (by linarith)] at this
    linarith
  -- log(H_n) >= log(log n)
  have hlogH : Real.log (Real.log n) ≤ Real.log (Hs n) :=
    Real.log_le_log hlogn (by linarith)
  have hprod : Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n) ≤
      Real.exp (Hs n) * Real.log (Hs n) := by
    have h1 : 0 ≤ Real.exp Real.eulerMascheroniConstant * n := by positivity
    calc Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)
        ≤ Real.exp (Hs n) * Real.log (Real.log n) := by
          exact mul_le_mul_of_nonneg_right hexp hll.le
      _ ≤ Real.exp (Hs n) * Real.log (Hs n) := by
          exact mul_le_mul_of_nonneg_left hlogH (Real.exp_pos _).le
  unfold Lag
  linarith

/-- Robin's bound for n >= 5041 + the finite range + the harmonic lower bound  =>  Lagarias for EVERY n >= 1. -/
theorem lagarias_all_of_robin
    (hfin : ∀ n : ℕ, 1 ≤ n → n ≤ 5040 → Lag n)
    (hH : ∀ n : ℕ, 1 ≤ n → Real.log n + Real.eulerMascheroniConstant ≤ Hs n)
    (hRobin : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    ∀ n : ℕ, 1 ≤ n → Lag n := by
  intro n hn
  rcases le_or_gt n 5040 with h | h
  · exact hfin n hn h
  · exact lag_of_robin_at n (by omega) (hH n hn) (hRobin n (by omega))


/-- ON THE ACTUAL CLOSE (10-28): Robin's inequality for n >= 5041 is the ONLY input left for
    "Lagarias' inequality holds for every n >= 1" (RH-equivalent, Lagarias 2002). -/
theorem lagarias_all_from_robin_only
    (hRobin : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n)) :
    ∀ n : ℕ, 1 ≤ n → Lag n :=
  lagarias_all_of_robin lagarias_upto_5040 harmonic_lower hRobin


/-- THE WHOLE STATEMENT (10-28): RH <-> Lagarias for every n, with exactly the two analytic theorems still being
    formalized (Robin; Lagarias' converse) as named inputs. Everything else is kernel-checked. -/
theorem rh_iff_lagarias_modulo_two
    (robin_of_rh : RiemannHypothesis → ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))
    (rh_of_lagarias : (∀ n : ℕ, 1 ≤ n → Lag n) → RiemannHypothesis) :
    RiemannHypothesis ↔ ∀ n : ℕ, 1 ≤ n → Lag n :=
  ⟨fun h => lagarias_all_from_robin_only (robin_of_rh h), rh_of_lagarias⟩

#print axioms rh_iff_lagarias_modulo_two
