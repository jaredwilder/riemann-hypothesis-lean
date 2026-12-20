import Mathlib

set_option maxHeartbeats 400000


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


theorem rh_from_robin
    (hRobin : ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))
    (hconv : (∀ n : ℕ, 1 ≤ n → Lag n) → RiemannHypothesis) :
    RiemannHypothesis :=
  hconv (lagarias_all_from_robin_only hRobin)


theorem rh_from_schoenfeld
    (S : Prop) (hS : S)
    (hSR : S → ∀ n : ℕ, 5041 ≤ n → ((∑ d ∈ n.divisors, d : ℕ) : ℝ) <
      Real.exp Real.eulerMascheroniConstant * n * Real.log (Real.log n))
    (hconv : (∀ n : ℕ, 1 ≤ n → Lag n) → RiemannHypothesis) :
    RiemannHypothesis :=
  rh_from_robin (hSR hS) hconv

#print axioms rh_from_schoenfeld
theorem bank_0 (x : ℝ) : Real.cos x ^ 2 + Real.sin x ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_1 (x : ℝ) : 0 ≤ 1 + Real.cos x := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]); done) | ((intros; nlinarith [sq_nonneg x, mul_self_nonneg x]); done) | ((intros; nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x, Real.sin_le_one x, Real.neg_one_le_sin x]); done) | ((intros; positivity); done))

theorem bank_2 (x : ℝ) : 0 ≤ 2 - 2 * Real.cos x := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg x, sq_nonneg (x - 1), sq_nonneg (x + 1)]); done) | ((intros; nlinarith [sq_nonneg x, mul_self_nonneg x]); done) | ((intros; nlinarith [Real.cos_le_one x, Real.neg_one_le_cos x, Real.sin_le_one x, Real.neg_one_le_sin x]); done) | ((intros; positivity); done))

theorem bank_3 (N : ℕ) (x : ℝ) : 0 ≤ (Real.sin (N * x / 2)) ^ 2 / (N * (Real.sin (x / 2)) ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_4 (x : ℝ) : Real.sin x ^ 2 ≤ 1 := by
  intros; exact?

theorem bank_5 (x : ℝ) : 0 < Real.exp (-x ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_6 (x : ℝ) (hx : 0 < x) : 0 < Real.Gamma x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_7 (x : ℝ) (hx : x ≠ 0) : Real.Gamma (x + 1) = x * Real.Gamma x := by
  intros; exact?

theorem bank_8  : Real.Gamma 1 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_9 (n : ℕ) : Real.Gamma ((n : ℝ) + 1) = (n.factorial : ℝ) := by
  intros; exact?

theorem bank_10 (x : ℝ) (h0 : 0 ≤ x) (hpi : x ≤ Real.pi) : 0 ≤ Real.sin x := by
  intros; exact?

theorem bank_11  : Real.cos Real.pi = -1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_12  : Real.sin (Real.pi / 2) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_13 (x : ℝ) : Real.cos (2 * x) = 2 * Real.cos x ^ 2 - 1 := by
  intros; exact?

theorem bank_14 (x : ℝ) : Real.sin (2 * x) = 2 * Real.sin x * Real.cos x := by
  intros; exact?

theorem bank_15 (t : ℝ) : 0 < Real.exp (-(t ^ 2) / 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_16  : ((harmonic 1 : ℚ) : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_17  : ((harmonic 2 : ℚ) : ℝ) = 3 / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_18 (n : ℕ) : ((harmonic (n + 1) : ℚ) : ℝ) = ((harmonic n : ℚ) : ℝ) + 1 / ((n : ℝ) + 1) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_19 (n : ℕ) : ((harmonic n : ℚ) : ℝ) + 1 ≤ Real.exp ((harmonic n : ℚ) : ℝ) := by
  intros; exact?

theorem bank_20  : ((ArithmeticFunction.sigma 1 1 : ℕ) : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_21  : ArithmeticFunction.sigma 1 2 = 3 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_22 (n : ℕ) (hn : 0 < n) : 0 < ArithmeticFunction.sigma 1 n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_23  : ((ArithmeticFunction.sigma 1 1 : ℕ) : ℝ) = ((harmonic 1 : ℚ) : ℝ) + Real.exp ((harmonic 1 : ℚ) : ℝ) * Real.log ((harmonic 1 : ℚ) : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_24  : 3 < Real.pi := by
  intros; exact?

theorem bank_25  : Real.pi < 3.15 := by
  intros; exact?

theorem bank_26  : Real.eulerMascheroniConstant < 2 / 3 := by
  intros; exact?

theorem bank_27  : 0 < Real.log 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_28  : Real.pi ≤ 4 := by
  intros; exact?

theorem bank_29 (n : ℕ) (f : ℕ → ℝ) : 0 ≤ ∑ i ∈ Finset.range n, (f i)^2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_30 (n : ℕ) : 0 ≤ ∑ p ∈ Finset.filter Nat.Prime (Finset.range n), Real.log p := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_31  : ∑ p ∈ Finset.filter Nat.Prime (Finset.range 2), Real.log p = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_32  : 0 < Real.log 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_33 (x : ℝ) (hx : 0 < x) : 0 < Real.sqrt x := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_34 (x : ℝ) (hx : 0 < x) : Real.log x ≤ x - 1 := by
  intros; exact?

theorem bank_35 (x : ℝ) : x + 1 ≤ Real.exp x := by
  intros; exact?

theorem bank_36 (t : ℝ) : 0 < Real.exp (-(t^2)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_37 (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_38 (s : ℂ) (hs : 1 ≤ s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_39  : riemannZeta 1 ≠ 0 := by
  intros; exact?

theorem compose_schoenfeld_from_rh_T (hRH : RiemannHypothesis) : ∀ x : ℝ, 599 ≤ x → |(∑ p ∈ Finset.filter Nat.Prime (Finset.range (⌊x⌋₊ + 1)), Real.log p) - x| < Real.sqrt x * (Real.log x)^2 / (8 * Real.pi) := by
  first
  | (exact lagarias_of_bounds)
  | (simpa using lagarias_of_bounds)
  | (exact lagarias_of_bounds _)
  | (exact H_mono)
  | (simpa using H_mono)
  | (exact H_mono _)
  | (exact H_one)
  | (simpa using H_one)
  | (exact H_one _)
  | (exact F_mono)
  | (simpa using F_mono)
  | (exact F_mono _)
  | (exact lag_one)
  | (simpa using lag_one)
  | (exact lag_one _)
  | (exact H_ge)
  | (simpa using H_ge)
  | (exact H_ge _)
  | (exact exp6)
  | (simpa using exp6)
  | (exact exp6 _)
  | (exact anchor)
  | (simpa using anchor)
  | (exact anchor _)
  | (exact block)
  | (simpa using block)
  | (exact block _)
  | (exact sqs_eq)
  | (simpa using sqs_eq)
  | (exact sqs_eq _)
  | (exact sigma_le_sqs)
  | (simpa using sigma_le_sqs)
  | (exact sigma_le_sqs _)
  | (exact allOK2_spec)
  | (simpa using allOK2_spec)
  | (exact allOK2_spec _)
  | (exact blk_2_2)
  | (simpa using blk_2_2)
  | (exact blk_2_2 _)
  | (exact blk_3_3)
  | (simpa using blk_3_3)
  | (exact blk_3_3 _)
  | (exact blk_4_5)
  | (simpa using blk_4_5)
  | (exact blk_4_5 _)
  | (exact blk_6_7)
  | (simpa using blk_6_7)
  | (exact blk_6_7 _)
  | (exact blk_8_9)
  | (simpa using blk_8_9)
  | (exact blk_8_9 _)
  | (exact blk_10_11)
  | (simpa using blk_10_11)
  | (exact blk_10_11 _)
  | (exact blk_12_15)
  | (simpa using blk_12_15)
  | (exact blk_12_15 _)
  | (exact blk_16_17)
  | (simpa using blk_16_17)
  | (exact blk_16_17 _)
  | (exact blk_18_23)
  | (simpa using blk_18_23)
  | (exact blk_18_23 _)
  | (exact blk_24_29)
  | (simpa using blk_24_29)
  | (exact blk_24_29 _)
  | (exact blk_30_35)
  | (simpa using blk_30_35)
  | (exact blk_30_35 _)
  | (exact blk_36_47)
  | (simpa using blk_36_47)
  | (exact blk_36_47 _)
  | (exact blk_48_59)
  | (simpa using blk_48_59)
  | (exact blk_48_59 _)
  | (exact blk_60_71)
  | (simpa using blk_60_71)
  | (exact blk_60_71 _)
  | (exact blk_72_83)
  | (simpa using blk_72_83)
  | (exact blk_72_83 _)
  | (exact blk_84_95)
  | (simpa using blk_84_95)
  | (exact blk_84_95 _)
  | (exact blk_96_119)
  | (simpa using blk_96_119)
  | (exact blk_96_119 _)
  | (exact blk_120_143)
  | (simpa using blk_120_143)
  | (exact blk_120_143 _)
  | (exact blk_144_167)
  | (simpa using blk_144_167)
  | (exact blk_144_167 _)
  | (exact blk_168_179)
  | (simpa using blk_168_179)
  | (exact blk_168_179 _)
  | (exact blk_180_209)
  | (simpa using blk_180_209)
  | (exact blk_180_209 _)
  | (exact blk_210_239)
  | (simpa using blk_210_239)
  | (exact blk_210_239 _)
  | (exact blk_240_287)
  | (simpa using blk_240_287)
  | (exact blk_240_287 _)
  | (exact blk_288_335)
  | (simpa using blk_288_335)
  | (exact blk_288_335 _)
  | (exact blk_336_359)
  | (simpa using blk_336_359)
  | (exact blk_336_359 _)
  | (exact blk_360_419)
  | (simpa using blk_360_419)
  | (exact blk_360_419 _)
  | (exact blk_420_479)
  | (simpa using blk_420_479)
  | (exact blk_420_479 _)
  | (exact blk_480_539)
  | (simpa using blk_480_539)
  | (exact blk_480_539 _)
  | (exact blk_540_599)
  | (simpa using blk_540_599)
  | (exact blk_540_599 _)
  | (exact blk_600_719)
  | (simpa using blk_600_719)
  | (exact blk_600_719 _)
  | (exact blk_720_839)
  | (simpa using blk_720_839)
  | (exact blk_720_839 _)
  | (exact blk_840_959)
  | (simpa using blk_840_959)
  | (exact blk_840_959 _)
  | (exact blk_960_1079)
  | (simpa using blk_960_1079)
  | (exact blk_960_1079 _)
  | (exact blk_1080_1259)
  | (simpa using blk_1080_1259)
  | (exact blk_1080_1259 _)
  | (exact blk_1260_1439)
  | (simpa using blk_1260_1439)
  | (exact blk_1260_1439 _)
  | (exact blk_1440_1679)
  | (simpa using blk_1440_1679)
  | (exact blk_1440_1679 _)
  | (exact blk_1680_1979)
  | (simpa using blk_1680_1979)
  | (exact blk_1680_1979 _)
  | (exact blk_1980_2159)
  | (simpa using blk_1980_2159)
  | (exact blk_1980_2159 _)
  | (exact blk_2160_2519)
  | (simpa using blk_2160_2519)
  | (exact blk_2160_2519 _)
  | (exact blk_2520_2879)
  | (simpa using blk_2520_2879)
  | (exact blk_2520_2879 _)
  | (exact blk_2880_3359)
  | (simpa using blk_2880_3359)
  | (exact blk_2880_3359 _)
  | (exact blk_3360_3779)
  | (simpa using blk_3360_3779)
  | (exact blk_3360_3779 _)
  | (exact blk_3780_4199)
  | (simpa using blk_3780_4199)
  | (exact blk_3780_4199 _)
  | (exact blk_4200_4679)
  | (simpa using blk_4200_4679)
  | (exact blk_4200_4679 _)
  | (exact blk_4680_5039)
  | (simpa using blk_4680_5039)
  | (exact blk_4680_5039 _)
  | (exact blk_5040_5040)
  | (simpa using blk_5040_5040)
  | (exact blk_5040_5040 _)
  | (exact lagarias_upto_5040)
  | (simpa using lagarias_upto_5040)
  | (exact lagarias_upto_5040 _)
  | (exact Hs_eq_harmonic)
  | (simpa using Hs_eq_harmonic)
  | (exact Hs_eq_harmonic _)
  | (exact harmonic_lower)
  | (simpa using harmonic_lower)
  | (exact harmonic_lower _)
  | (exact lag_of_robin_at)
  | (simpa using lag_of_robin_at)
  | (exact lag_of_robin_at _)
  | (exact lagarias_all_of_robin)
  | (simpa using lagarias_all_of_robin)
  | (exact lagarias_all_of_robin _)
  | (exact lagarias_all_from_robin_only)
  | (simpa using lagarias_all_from_robin_only)
  | (exact lagarias_all_from_robin_only _)
  | (exact rh_from_robin)
  | (simpa using rh_from_robin)
  | (exact rh_from_robin _)
  | (exact rh_from_schoenfeld)
  | (simpa using rh_from_schoenfeld)
  | (exact rh_from_schoenfeld _)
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
  | (exact lagarias_of_bounds ‹_›)
  | (exact (lagarias_of_bounds).mp ‹_›)
  | (exact (lagarias_of_bounds).mpr ‹_›)
  | (exact lagarias_of_bounds (by assumption))
  | (simpa using lagarias_of_bounds ‹_›)
  | (exact H_mono ‹_›)
  | (exact (H_mono).mp ‹_›)
  | (exact (H_mono).mpr ‹_›)
  | (exact H_mono (by assumption))
  | (simpa using H_mono ‹_›)
  | (exact H_one ‹_›)
  | (exact (H_one).mp ‹_›)
  | (exact (H_one).mpr ‹_›)
  | (exact H_one (by assumption))
  | (simpa using H_one ‹_›)
  | (exact F_mono ‹_›)
  | (exact (F_mono).mp ‹_›)
  | (exact (F_mono).mpr ‹_›)
  | (exact F_mono (by assumption))
  | (simpa using F_mono ‹_›)
  | (exact lag_one ‹_›)
  | (exact (lag_one).mp ‹_›)
  | (exact (lag_one).mpr ‹_›)
  | (exact lag_one (by assumption))
  | (simpa using lag_one ‹_›)
  | (exact H_ge ‹_›)
  | (exact (H_ge).mp ‹_›)
  | (exact (H_ge).mpr ‹_›)
  | (exact H_ge (by assumption))
  | (simpa using H_ge ‹_›)
  | (exact exp6 ‹_›)
  | (exact (exp6).mp ‹_›)
  | (exact (exp6).mpr ‹_›)
  | (exact exp6 (by assumption))
  | (simpa using exp6 ‹_›)
  | (exact anchor ‹_›)
  | (exact (anchor).mp ‹_›)
  | (exact (anchor).mpr ‹_›)
  | (exact anchor (by assumption))
  | (simpa using anchor ‹_›)
  | (exact block ‹_›)
  | (exact (block).mp ‹_›)
  | (exact (block).mpr ‹_›)
  | (exact block (by assumption))
  | (simpa using block ‹_›)
  | (exact sqs_eq ‹_›)
  | (exact (sqs_eq).mp ‹_›)
  | (exact (sqs_eq).mpr ‹_›)
  | (exact sqs_eq (by assumption))
  | (simpa using sqs_eq ‹_›)
  | (exact sigma_le_sqs ‹_›)
  | (exact (sigma_le_sqs).mp ‹_›)
  | (exact (sigma_le_sqs).mpr ‹_›)
  | (exact sigma_le_sqs (by assumption))
  | (simpa using sigma_le_sqs ‹_›)
  | (exact allOK2_spec ‹_›)
  | (exact (allOK2_spec).mp ‹_›)
  | (exact (allOK2_spec).mpr ‹_›)
  | (exact allOK2_spec (by assumption))
  | (simpa using allOK2_spec ‹_›)
  | (exact blk_2_2 ‹_›)
  | (exact (blk_2_2).mp ‹_›)
  | (exact (blk_2_2).mpr ‹_›)
  | (exact blk_2_2 (by assumption))
  | (simpa using blk_2_2 ‹_›)
  | (exact blk_3_3 ‹_›)
  | (exact (blk_3_3).mp ‹_›)
  | (exact (blk_3_3).mpr ‹_›)
  | (exact blk_3_3 (by assumption))
  | (simpa using blk_3_3 ‹_›)
  | (exact blk_4_5 ‹_›)
  | (exact (blk_4_5).mp ‹_›)
  | (exact (blk_4_5).mpr ‹_›)
  | (exact blk_4_5 (by assumption))
  | (simpa using blk_4_5 ‹_›)
  | (exact blk_6_7 ‹_›)
  | (exact (blk_6_7).mp ‹_›)
  | (exact (blk_6_7).mpr ‹_›)
  | (exact blk_6_7 (by assumption))
  | (simpa using blk_6_7 ‹_›)
  | (exact blk_8_9 ‹_›)
  | (exact (blk_8_9).mp ‹_›)
  | (exact (blk_8_9).mpr ‹_›)
  | (exact blk_8_9 (by assumption))
  | (simpa using blk_8_9 ‹_›)
  | (exact blk_10_11 ‹_›)
  | (exact (blk_10_11).mp ‹_›)
  | (exact (blk_10_11).mpr ‹_›)
  | (exact blk_10_11 (by assumption))
  | (simpa using blk_10_11 ‹_›)
  | (exact blk_12_15 ‹_›)
  | (exact (blk_12_15).mp ‹_›)
  | (exact (blk_12_15).mpr ‹_›)
  | (exact blk_12_15 (by assumption))
  | (simpa using blk_12_15 ‹_›)
  | (exact blk_16_17 ‹_›)
  | (exact (blk_16_17).mp ‹_›)
  | (exact (blk_16_17).mpr ‹_›)
  | (exact blk_16_17 (by assumption))
  | (simpa using blk_16_17 ‹_›)
  | (exact blk_18_23 ‹_›)
  | (exact (blk_18_23).mp ‹_›)
  | (exact (blk_18_23).mpr ‹_›)
  | (exact blk_18_23 (by assumption))
  | (simpa using blk_18_23 ‹_›)
  | (exact blk_24_29 ‹_›)
  | (exact (blk_24_29).mp ‹_›)
  | (exact (blk_24_29).mpr ‹_›)
  | (exact blk_24_29 (by assumption))
  | (simpa using blk_24_29 ‹_›)
  | (exact blk_30_35 ‹_›)
  | (exact (blk_30_35).mp ‹_›)
  | (exact (blk_30_35).mpr ‹_›)
  | (exact blk_30_35 (by assumption))
  | (simpa using blk_30_35 ‹_›)
  | (exact blk_36_47 ‹_›)
  | (exact (blk_36_47).mp ‹_›)
  | (exact (blk_36_47).mpr ‹_›)
  | (exact blk_36_47 (by assumption))
  | (simpa using blk_36_47 ‹_›)
  | (exact blk_48_59 ‹_›)
  | (exact (blk_48_59).mp ‹_›)
  | (exact (blk_48_59).mpr ‹_›)
  | (exact blk_48_59 (by assumption))
  | (simpa using blk_48_59 ‹_›)
  | (exact blk_60_71 ‹_›)
  | (exact (blk_60_71).mp ‹_›)
  | (exact (blk_60_71).mpr ‹_›)
  | (exact blk_60_71 (by assumption))
  | (simpa using blk_60_71 ‹_›)
  | (exact blk_72_83 ‹_›)
  | (exact (blk_72_83).mp ‹_›)
  | (exact (blk_72_83).mpr ‹_›)
  | (exact blk_72_83 (by assumption))
  | (simpa using blk_72_83 ‹_›)
  | (exact blk_84_95 ‹_›)
  | (exact (blk_84_95).mp ‹_›)
  | (exact (blk_84_95).mpr ‹_›)
  | (exact blk_84_95 (by assumption))
  | (simpa using blk_84_95 ‹_›)
  | (exact blk_96_119 ‹_›)
  | (exact (blk_96_119).mp ‹_›)
  | (exact (blk_96_119).mpr ‹_›)
  | (exact blk_96_119 (by assumption))
  | (simpa using blk_96_119 ‹_›)
  | (exact blk_120_143 ‹_›)
  | (exact (blk_120_143).mp ‹_›)
  | (exact (blk_120_143).mpr ‹_›)
  | (exact blk_120_143 (by assumption))
  | (simpa using blk_120_143 ‹_›)
  | (exact blk_144_167 ‹_›)
  | (exact (blk_144_167).mp ‹_›)
  | (exact (blk_144_167).mpr ‹_›)
  | (exact blk_144_167 (by assumption))
  | (simpa using blk_144_167 ‹_›)
  | (exact blk_168_179 ‹_›)
  | (exact (blk_168_179).mp ‹_›)
  | (exact (blk_168_179).mpr ‹_›)
  | (exact blk_168_179 (by assumption))
  | (simpa using blk_168_179 ‹_›)
  | (exact blk_180_209 ‹_›)
  | (exact (blk_180_209).mp ‹_›)
  | (exact (blk_180_209).mpr ‹_›)
  | (exact blk_180_209 (by assumption))
  | (simpa using blk_180_209 ‹_›)
  | (exact blk_210_239 ‹_›)
  | (exact (blk_210_239).mp ‹_›)
  | (exact (blk_210_239).mpr ‹_›)
  | (exact blk_210_239 (by assumption))
  | (simpa using blk_210_239 ‹_›)
  | (exact blk_240_287 ‹_›)
  | (exact (blk_240_287).mp ‹_›)
  | (exact (blk_240_287).mpr ‹_›)
  | (exact blk_240_287 (by assumption))
  | (simpa using blk_240_287 ‹_›)
  | (exact blk_288_335 ‹_›)
  | (exact (blk_288_335).mp ‹_›)
  | (exact (blk_288_335).mpr ‹_›)
  | (exact blk_288_335 (by assumption))
  | (simpa using blk_288_335 ‹_›)
  | (exact blk_336_359 ‹_›)
  | (exact (blk_336_359).mp ‹_›)
  | (exact (blk_336_359).mpr ‹_›)
  | (exact blk_336_359 (by assumption))
  | (simpa using blk_336_359 ‹_›)
  | (exact blk_360_419 ‹_›)
  | (exact (blk_360_419).mp ‹_›)
  | (exact (blk_360_419).mpr ‹_›)
  | (exact blk_360_419 (by assumption))
  | (simpa using blk_360_419 ‹_›)
  | (exact blk_420_479 ‹_›)
  | (exact (blk_420_479).mp ‹_›)
  | (exact (blk_420_479).mpr ‹_›)
  | (exact blk_420_479 (by assumption))
  | (simpa using blk_420_479 ‹_›)
  | (exact blk_480_539 ‹_›)
  | (exact (blk_480_539).mp ‹_›)
  | (exact (blk_480_539).mpr ‹_›)
  | (exact blk_480_539 (by assumption))
  | (simpa using blk_480_539 ‹_›)
  | (exact blk_540_599 ‹_›)
  | (exact (blk_540_599).mp ‹_›)
  | (exact (blk_540_599).mpr ‹_›)
  | (exact blk_540_599 (by assumption))
  | (simpa using blk_540_599 ‹_›)
  | (exact blk_600_719 ‹_›)
  | (exact (blk_600_719).mp ‹_›)
  | (exact (blk_600_719).mpr ‹_›)
  | (exact blk_600_719 (by assumption))
  | (simpa using blk_600_719 ‹_›)
  | (exact blk_720_839 ‹_›)
  | (exact (blk_720_839).mp ‹_›)
  | (exact (blk_720_839).mpr ‹_›)
  | (exact blk_720_839 (by assumption))
  | (simpa using blk_720_839 ‹_›)
  | (exact blk_840_959 ‹_›)
  | (exact (blk_840_959).mp ‹_›)
  | (exact (blk_840_959).mpr ‹_›)
  | (exact blk_840_959 (by assumption))
  | (simpa using blk_840_959 ‹_›)
  | (exact blk_960_1079 ‹_›)
  | (exact (blk_960_1079).mp ‹_›)
  | (exact (blk_960_1079).mpr ‹_›)
  | (exact blk_960_1079 (by assumption))
  | (simpa using blk_960_1079 ‹_›)
  | (exact blk_1080_1259 ‹_›)
  | (exact (blk_1080_1259).mp ‹_›)
  | (exact (blk_1080_1259).mpr ‹_›)
  | (exact blk_1080_1259 (by assumption))
  | (simpa using blk_1080_1259 ‹_›)
  | (exact blk_1260_1439 ‹_›)
  | (exact (blk_1260_1439).mp ‹_›)
  | (exact (blk_1260_1439).mpr ‹_›)
  | (exact blk_1260_1439 (by assumption))
  | (simpa using blk_1260_1439 ‹_›)
  | (exact blk_1440_1679 ‹_›)
  | (exact (blk_1440_1679).mp ‹_›)
  | (exact (blk_1440_1679).mpr ‹_›)
  | (exact blk_1440_1679 (by assumption))
  | (simpa using blk_1440_1679 ‹_›)
  | (exact blk_1680_1979 ‹_›)
  | (exact (blk_1680_1979).mp ‹_›)
  | (exact (blk_1680_1979).mpr ‹_›)
  | (exact blk_1680_1979 (by assumption))
  | (simpa using blk_1680_1979 ‹_›)
  | (exact blk_1980_2159 ‹_›)
  | (exact (blk_1980_2159).mp ‹_›)
  | (exact (blk_1980_2159).mpr ‹_›)
  | (exact blk_1980_2159 (by assumption))
  | (simpa using blk_1980_2159 ‹_›)
  | (exact blk_2160_2519 ‹_›)
  | (exact (blk_2160_2519).mp ‹_›)
  | (exact (blk_2160_2519).mpr ‹_›)
  | (exact blk_2160_2519 (by assumption))
  | (simpa using blk_2160_2519 ‹_›)
  | (exact blk_2520_2879 ‹_›)
  | (exact (blk_2520_2879).mp ‹_›)
  | (exact (blk_2520_2879).mpr ‹_›)
  | (exact blk_2520_2879 (by assumption))
  | (simpa using blk_2520_2879 ‹_›)
  | (exact blk_2880_3359 ‹_›)
  | (exact (blk_2880_3359).mp ‹_›)
  | (exact (blk_2880_3359).mpr ‹_›)
  | (exact blk_2880_3359 (by assumption))
  | (simpa using blk_2880_3359 ‹_›)
  | (exact blk_3360_3779 ‹_›)
  | (exact (blk_3360_3779).mp ‹_›)
  | (exact (blk_3360_3779).mpr ‹_›)
  | (exact blk_3360_3779 (by assumption))
  | (simpa using blk_3360_3779 ‹_›)
  | (exact blk_3780_4199 ‹_›)
  | (exact (blk_3780_4199).mp ‹_›)
  | (exact (blk_3780_4199).mpr ‹_›)
  | (exact blk_3780_4199 (by assumption))
  | (simpa using blk_3780_4199 ‹_›)
  | (exact blk_4200_4679 ‹_›)
  | (exact (blk_4200_4679).mp ‹_›)
  | (exact (blk_4200_4679).mpr ‹_›)
  | (exact blk_4200_4679 (by assumption))
  | (simpa using blk_4200_4679 ‹_›)
  | (exact blk_4680_5039 ‹_›)
  | (exact (blk_4680_5039).mp ‹_›)
  | (exact (blk_4680_5039).mpr ‹_›)
  | (exact blk_4680_5039 (by assumption))
  | (simpa using blk_4680_5039 ‹_›)
  | (exact blk_5040_5040 ‹_›)
  | (exact (blk_5040_5040).mp ‹_›)
  | (exact (blk_5040_5040).mpr ‹_›)
  | (exact blk_5040_5040 (by assumption))
  | (simpa using blk_5040_5040 ‹_›)
  | (exact lagarias_upto_5040 ‹_›)
  | (exact (lagarias_upto_5040).mp ‹_›)
  | (exact (lagarias_upto_5040).mpr ‹_›)
  | (exact lagarias_upto_5040 (by assumption))
  | (simpa using lagarias_upto_5040 ‹_›)
  | (exact Hs_eq_harmonic ‹_›)
  | (exact (Hs_eq_harmonic).mp ‹_›)
  | (exact (Hs_eq_harmonic).mpr ‹_›)
  | (exact Hs_eq_harmonic (by assumption))
  | (simpa using Hs_eq_harmonic ‹_›)
  | (exact harmonic_lower ‹_›)
  | (exact (harmonic_lower).mp ‹_›)
  | (exact (harmonic_lower).mpr ‹_›)
  | (exact harmonic_lower (by assumption))
  | (simpa using harmonic_lower ‹_›)
  | (exact lag_of_robin_at ‹_›)
  | (exact (lag_of_robin_at).mp ‹_›)
  | (exact (lag_of_robin_at).mpr ‹_›)
  | (exact lag_of_robin_at (by assumption))
  | (simpa using lag_of_robin_at ‹_›)
  | (exact lagarias_all_of_robin ‹_›)
  | (exact (lagarias_all_of_robin).mp ‹_›)
  | (exact (lagarias_all_of_robin).mpr ‹_›)
  | (exact lagarias_all_of_robin (by assumption))
  | (simpa using lagarias_all_of_robin ‹_›)
  | (exact lagarias_all_from_robin_only ‹_›)
  | (exact (lagarias_all_from_robin_only).mp ‹_›)
  | (exact (lagarias_all_from_robin_only).mpr ‹_›)
  | (exact lagarias_all_from_robin_only (by assumption))
  | (simpa using lagarias_all_from_robin_only ‹_›)
  | (exact rh_from_robin ‹_›)
  | (exact (rh_from_robin).mp ‹_›)
  | (exact (rh_from_robin).mpr ‹_›)
  | (exact rh_from_robin (by assumption))
  | (simpa using rh_from_robin ‹_›)
  | (exact rh_from_schoenfeld ‹_›)
  | (exact (rh_from_schoenfeld).mp ‹_›)
  | (exact (rh_from_schoenfeld).mpr ‹_›)
  | (exact rh_from_schoenfeld (by assumption))
  | (simpa using rh_from_schoenfeld ‹_›)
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
  | (linarith [bank_20, bank_21, bank_22, bank_23, bank_24, bank_25, bank_26, bank_27, bank_28, bank_29, bank_30, bank_31, bank_32, bank_33, bank_34, bank_35, bank_36, bank_37, bank_38, bank_39])

#print axioms compose_schoenfeld_from_rh_T
