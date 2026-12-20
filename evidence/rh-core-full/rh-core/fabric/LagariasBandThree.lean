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


theorem blk_9001_9840 : ∀ n ∈ Finset.Icc (9001:ℕ) 9840, Lag n := by
  apply block 9001 9840 34560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((9677946:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 9001 1000000 9677946 (by norm_num) (by decide +kernel)))
    exact anchor _ (((9677946:ℕ):ℝ)/((1000000:ℕ):ℝ)) 9 2 (2697/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 9001 9840 34560 99 (by norm_num) (by decide +kernel)

theorem blk_9841_10680 : ∀ n ∈ Finset.Icc (9841:ℕ) 10680, Lag n := by
  apply block 9841 10680 39312 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((9766735:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 9841 1000000 9766735 (by norm_num) (by decide +kernel)))
    exact anchor _ (((9766735:ℕ):ℝ)/((1000000:ℕ):ℝ)) 9 2 (697/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 9841 10680 39312 103 (by norm_num) (by decide +kernel)

theorem blk_10681_11520 : ∀ n ∈ Finset.Icc (10681:ℕ) 11520, Lag n := by
  apply block 10681 11520 40656 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((9848221:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 10681 1000000 9848221 (by norm_num) (by decide +kernel)))
    exact anchor _ (((9848221:ℕ):ℝ)/((1000000:ℕ):ℝ)) 9 2 (2871/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 10681 11520 40656 107 (by norm_num) (by decide +kernel)

theorem blk_11521_12360 : ∀ n ∈ Finset.Icc (11521:ℕ) 12360, Lag n := by
  apply block 11521 12360 43524 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((9923507:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 11521 1000000 9923507 (by norm_num) (by decide +kernel)))
    exact anchor _ (((9923507:ℕ):ℝ)/((1000000:ℕ):ℝ)) 9 2 (737/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 11521 12360 43524 111 (by norm_num) (by decide +kernel)

theorem blk_12361_13200 : ∀ n ∈ Finset.Icc (12361:ℕ) 13200, Lag n := by
  apply block 12361 13200 48360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((9993464:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 12361 1000000 9993464 (by norm_num) (by decide +kernel)))
    exact anchor _ (((9993464:ℕ):ℝ)/((1000000:ℕ):ℝ)) 9 2 (1509/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 12361 13200 48360 114 (by norm_num) (by decide +kernel)

theorem blk_13201_14040 : ∀ n ∈ Finset.Icc (13201:ℕ) 14040, Lag n := by
  apply block 13201 14040 52416 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10058781:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 13201 1000000 10058781 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10058781:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3083/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 13201 14040 52416 118 (by norm_num) (by decide +kernel)

theorem blk_14041_14880 : ∀ n ∈ Finset.Icc (14041:ℕ) 14880, Lag n := by
  apply block 14041 14880 51840 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10120049:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 14041 1000000 10120049 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10120049:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (393/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 14041 14880 51840 121 (by norm_num) (by decide +kernel)

theorem blk_14881_15720 : ∀ n ∈ Finset.Icc (14881:ℕ) 15720, Lag n := by
  apply block 14881 15720 59520 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10177731:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 14881 1000000 10177731 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10177731:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3201/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 14881 15720 59520 125 (by norm_num) (by decide +kernel)

theorem blk_15721_16560 : ∀ n ∈ Finset.Icc (15721:ℕ) 16560, Lag n := by
  apply block 15721 16560 61152 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10232212:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 15721 1000000 10232212 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10232212:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (1627/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 15721 16560 61152 128 (by norm_num) (by decide +kernel)

theorem blk_16561_17400 : ∀ n ∈ Finset.Icc (16561:ℕ) 17400, Lag n := by
  apply block 16561 17400 62496 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10283844:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 16561 1000000 10283844 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10283844:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (413/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 16561 17400 62496 131 (by norm_num) (by decide +kernel)

theorem blk_17401_18240 : ∀ n ∈ Finset.Icc (17401:ℕ) 18240, Lag n := by
  apply block 17401 18240 66690 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10332897:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 17401 1000000 10332897 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10332897:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (419/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 17401 18240 66690 135 (by norm_num) (by decide +kernel)

theorem blk_18241_19080 : ∀ n ∈ Finset.Icc (18241:ℕ) 19080, Lag n := by
  apply block 18241 19080 71424 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10379635:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 18241 1000000 10379635 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10379635:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3397/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 18241 19080 71424 138 (by norm_num) (by decide +kernel)

theorem blk_19081_19920 : ∀ n ∈ Finset.Icc (19081:ℕ) 19920, Lag n := by
  apply block 19081 19920 72540 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10424218:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 19081 1000000 10424218 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10424218:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (43/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 19081 19920 72540 141 (by norm_num) (by decide +kernel)

theorem blk_19921_20000 : ∀ n ∈ Finset.Icc (19921:ℕ) 20000, Lag n := by
  apply block 19921 20000 63840 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10466893:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 19921 1000000 10466893 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10466893:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3481/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 19921 20000 63840 141 (by norm_num) (by decide +kernel)

theorem lagarias_bandthree : ∀ n : ℕ, 9001 ≤ n → n ≤ 20000 → Lag n := by
  intro n h1 h2
  have hc : n ∈ Finset.Icc (9001:ℕ) 9840 ∨ n ∈ Finset.Icc (9841:ℕ) 10680 ∨ n ∈ Finset.Icc (10681:ℕ) 11520 ∨ n ∈ Finset.Icc (11521:ℕ) 12360 ∨ n ∈ Finset.Icc (12361:ℕ) 13200 ∨ n ∈ Finset.Icc (13201:ℕ) 14040 ∨ n ∈ Finset.Icc (14041:ℕ) 14880 ∨ n ∈ Finset.Icc (14881:ℕ) 15720 ∨ n ∈ Finset.Icc (15721:ℕ) 16560 ∨ n ∈ Finset.Icc (16561:ℕ) 17400 ∨ n ∈ Finset.Icc (17401:ℕ) 18240 ∨ n ∈ Finset.Icc (18241:ℕ) 19080 ∨ n ∈ Finset.Icc (19081:ℕ) 19920 ∨ n ∈ Finset.Icc (19921:ℕ) 20000 := by simp only [Finset.mem_Icc]; omega
  rcases hc with hc | hc
  · exact blk_9001_9840 n hc
  rcases hc with hc | hc
  · exact blk_9841_10680 n hc
  rcases hc with hc | hc
  · exact blk_10681_11520 n hc
  rcases hc with hc | hc
  · exact blk_11521_12360 n hc
  rcases hc with hc | hc
  · exact blk_12361_13200 n hc
  rcases hc with hc | hc
  · exact blk_13201_14040 n hc
  rcases hc with hc | hc
  · exact blk_14041_14880 n hc
  rcases hc with hc | hc
  · exact blk_14881_15720 n hc
  rcases hc with hc | hc
  · exact blk_15721_16560 n hc
  rcases hc with hc | hc
  · exact blk_16561_17400 n hc
  rcases hc with hc | hc
  · exact blk_17401_18240 n hc
  rcases hc with hc | hc
  · exact blk_18241_19080 n hc
  rcases hc with hc | hc
  · exact blk_19081_19920 n hc
  exact blk_19921_20000 n hc

#print axioms lagarias_bandthree
