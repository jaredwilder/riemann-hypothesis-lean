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


theorem blk_20001_20840 : ∀ n ∈ Finset.Icc (20001:ℕ) 20840, Lag n := by
  apply block 20001 20840 79248 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10470892:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 20001 1000000 10470892 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10470892:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (871/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 20001 20840 79248 144 (by norm_num) (by decide +kernel)

theorem blk_20841_21680 : ∀ n ∈ Finset.Icc (20841:ℕ) 21680, Lag n := by
  apply block 20841 21680 78624 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10511611:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 20841 1000000 10511611 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10511611:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3523/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 20841 21680 78624 147 (by norm_num) (by decide +kernel)

theorem blk_21681_22520 : ∀ n ∈ Finset.Icc (21681:ℕ) 22520, Lag n := by
  apply block 21681 22520 83328 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10550686:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 21681 1000000 10550686 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10550686:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (89/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 21681 22520 83328 150 (by norm_num) (by decide +kernel)

theorem blk_22521_23360 : ∀ n ∈ Finset.Icc (22521:ℕ) 23360, Lag n := by
  apply block 22521 23360 87120 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10588245:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 22521 1000000 10588245 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10588245:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (899/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 22521 23360 87120 152 (by norm_num) (by decide +kernel)

theorem blk_23361_24200 : ∀ n ∈ Finset.Icc (23361:ℕ) 24200, Lag n := by
  apply block 23361 24200 89280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10624465:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 23361 1000000 10624465 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10624465:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (363/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 23361 24200 89280 155 (by norm_num) (by decide +kernel)

theorem blk_24201_25040 : ∀ n ∈ Finset.Icc (24201:ℕ) 25040, Lag n := by
  apply block 24201 25040 88452 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10659353:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 24201 1000000 10659353 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10659353:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3663/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 24201 25040 88452 158 (by norm_num) (by decide +kernel)

theorem blk_25041_25880 : ∀ n ∈ Finset.Icc (25041:ℕ) 25880, Lag n := by
  apply block 25041 25880 99944 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10693101:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 25041 1000000 10693101 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10693101:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (1847/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 25041 25880 99944 160 (by norm_num) (by decide +kernel)

theorem blk_25881_26720 : ∀ n ∈ Finset.Icc (25881:ℕ) 26720, Lag n := by
  apply block 25881 26720 95760 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10725621:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 25881 1000000 10725621 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10725621:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (149/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 25881 26720 95760 163 (by norm_num) (by decide +kernel)

theorem blk_26721_27560 : ∀ n ∈ Finset.Icc (26721:ℕ) 27560, Lag n := by
  apply block 26721 27560 98280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10757135:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 26721 1000000 10757135 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10757135:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (1877/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 26721 27560 98280 166 (by norm_num) (by decide +kernel)

theorem blk_27561_28400 : ∀ n ∈ Finset.Icc (27561:ℕ) 28400, Lag n := by
  apply block 27561 28400 112320 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10787681:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 27561 1000000 10787681 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10787681:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3783/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 27561 28400 112320 168 (by norm_num) (by decide +kernel)

theorem blk_28401_29240 : ∀ n ∈ Finset.Icc (28401:ℕ) 29240, Lag n := by
  apply block 28401 29240 107136 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10817297:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 28401 1000000 10817297 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10817297:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (381/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 28401 29240 107136 170 (by norm_num) (by decide +kernel)

theorem blk_29241_30080 : ∀ n ∈ Finset.Icc (29241:ℕ) 30080, Lag n := by
  apply block 29241 30080 106020 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10846027:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 29241 1000000 10846027 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10846027:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (959/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 29241 30080 106020 173 (by norm_num) (by decide +kernel)

theorem blk_30081_30920 : ∀ n ∈ Finset.Icc (30081:ℕ) 30920, Lag n := by
  apply block 30081 30920 120960 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10873917:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 30081 1000000 10873917 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10873917:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (1931/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 30081 30920 120960 175 (by norm_num) (by decide +kernel)

theorem blk_30921_31760 : ∀ n ∈ Finset.Icc (30921:ℕ) 31760, Lag n := by
  apply block 30921 31760 118872 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10901019:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 30921 1000000 10901019 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10901019:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3887/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 30921 31760 118872 178 (by norm_num) (by decide +kernel)

theorem blk_31761_32600 : ∀ n ∈ Finset.Icc (31761:ℕ) 32600, Lag n := by
  apply block 31761 32600 119040 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10927388:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 31761 1000000 10927388 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10927388:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (3911/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 31761 32600 119040 180 (by norm_num) (by decide +kernel)

theorem blk_32601_33440 : ∀ n ∈ Finset.Icc (32601:ℕ) 33440, Lag n := by
  apply block 32601 33440 131040 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10953085:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 32601 1000000 10953085 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10953085:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (787/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 32601 33440 131040 182 (by norm_num) (by decide +kernel)

theorem blk_33441_34280 : ∀ n ∈ Finset.Icc (33441:ℕ) 34280, Lag n := by
  apply block 33441 34280 125984 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((10978177:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 33441 1000000 10978177 (by norm_num) (by decide +kernel)))
    exact anchor _ (((10978177:ℕ):ℝ)/((1000000:ℕ):ℝ)) 10 2 (1979/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 33441 34280 125984 185 (by norm_num) (by decide +kernel)

theorem blk_34281_35120 : ∀ n ∈ Finset.Icc (34281:ℕ) 35120, Lag n := by
  apply block 34281 35120 124992 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11002537:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 34281 1000000 11002537 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11002537:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (199/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 34281 35120 124992 187 (by norm_num) (by decide +kernel)

theorem blk_35121_35960 : ∀ n ∈ Finset.Icc (35121:ℕ) 35960, Lag n := by
  apply block 35121 35960 137826 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11026258:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 35121 1000000 11026258 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11026258:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4001/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 35121 35960 137826 189 (by norm_num) (by decide +kernel)

theorem blk_35961_36800 : ∀ n ∈ Finset.Icc (35961:ℕ) 36800, Lag n := by
  apply block 35961 36800 133920 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11049531:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 35961 1000000 11049531 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11049531:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2011/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 35961 36800 133920 191 (by norm_num) (by decide +kernel)

theorem blk_36801_37640 : ∀ n ∈ Finset.Icc (36801:ℕ) 37640, Lag n := by
  apply block 36801 37640 145152 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11072211:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 36801 1000000 11072211 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11072211:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4043/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 36801 37640 145152 194 (by norm_num) (by decide +kernel)

theorem blk_37641_38480 : ∀ n ∈ Finset.Icc (37641:ℕ) 38480, Lag n := by
  apply block 37641 38480 148800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11094287:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 37641 1000000 11094287 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11094287:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4063/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 37641 38480 148800 196 (by norm_num) (by decide +kernel)

theorem blk_38481_39320 : ∀ n ∈ Finset.Icc (38481:ℕ) 39320, Lag n := by
  apply block 38481 39320 142848 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11116107:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 38481 1000000 11116107 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11116107:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2041/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 38481 39320 142848 198 (by norm_num) (by decide +kernel)

theorem blk_39321_40160 : ∀ n ∈ Finset.Icc (39321:ℕ) 40160, Lag n := by
  apply block 39321 40160 149916 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11137107:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 39321 1000000 11137107 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11137107:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4101/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 39321 40160 149916 200 (by norm_num) (by decide +kernel)

theorem blk_40161_41000 : ∀ n ∈ Finset.Icc (40161:ℕ) 41000, Lag n := by
  apply block 40161 41000 159120 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11157946:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 40161 1000000 11157946 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11157946:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (103/250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 40161 41000 159120 202 (by norm_num) (by decide +kernel)

theorem blk_41001_41840 : ∀ n ∈ Finset.Icc (41001:ℕ) 41840, Lag n := by
  apply block 41001 41840 161280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11178106:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 41001 1000000 11178106 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11178106:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2069/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 41001 41840 161280 204 (by norm_num) (by decide +kernel)

theorem blk_41841_42680 : ∀ n ∈ Finset.Icc (41841:ℕ) 42680, Lag n := by
  apply block 41841 42680 154752 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11198091:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 41841 1000000 11198091 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11198091:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1039/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 41841 42680 154752 206 (by norm_num) (by decide +kernel)

theorem blk_42681_43520 : ∀ n ∈ Finset.Icc (42681:ℕ) 43520, Lag n := by
  apply block 42681 43520 168480 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11217411:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 42681 1000000 11217411 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11217411:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4173/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 42681 43520 168480 208 (by norm_num) (by decide +kernel)

theorem blk_43521_44360 : ∀ n ∈ Finset.Icc (43521:ℕ) 44360, Lag n := by
  apply block 43521 44360 169344 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11236688:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 43521 1000000 11236688 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11236688:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (419/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 43521 44360 169344 210 (by norm_num) (by decide +kernel)

theorem blk_44361_45200 : ∀ n ∈ Finset.Icc (44361:ℕ) 45200, Lag n := by
  apply block 44361 45200 160704 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11255168:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 44361 1000000 11255168 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11255168:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4207/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 44361 45200 160704 212 (by norm_num) (by decide +kernel)

theorem blk_45201_46040 : ∀ n ∈ Finset.Icc (45201:ℕ) 46040, Lag n := by
  apply block 45201 46040 180048 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11273648:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 45201 1000000 11273648 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11273648:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4223/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 45201 46040 180048 214 (by norm_num) (by decide +kernel)

theorem blk_46041_46880 : ∀ n ∈ Finset.Icc (46041:ℕ) 46880, Lag n := by
  apply block 46041 46880 178560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11291541:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 46041 1000000 11291541 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11291541:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4239/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 46041 46880 178560 216 (by norm_num) (by decide +kernel)

theorem blk_46881_47720 : ∀ n ∈ Finset.Icc (46881:ℕ) 47720, Lag n := by
  apply block 46881 47720 181440 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11309181:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 46881 1000000 11309181 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11309181:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (851/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 46881 47720 181440 218 (by norm_num) (by decide +kernel)

theorem blk_47721_48560 : ∀ n ∈ Finset.Icc (47721:ℕ) 48560, Lag n := by
  apply block 47721 48560 187200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11326719:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 47721 1000000 11326719 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11326719:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (427/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 47721 48560 187200 220 (by norm_num) (by decide +kernel)

theorem blk_48561_49400 : ∀ n ∈ Finset.Icc (48561:ℕ) 49400, Lag n := by
  apply block 48561 49400 188160 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11343519:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 48561 1000000 11343519 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11343519:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (857/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 48561 49400 188160 222 (by norm_num) (by decide +kernel)

theorem blk_49401_50240 : ∀ n ∈ Finset.Icc (49401:ℕ) 50240, Lag n := by
  apply block 49401 50240 178560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11360319:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 49401 1000000 11360319 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11360319:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (43/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 49401 50240 178560 224 (by norm_num) (by decide +kernel)

theorem blk_50241_51080 : ∀ n ∈ Finset.Icc (50241:ℕ) 51080, Lag n := by
  apply block 50241 51080 203112 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11376878:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 50241 1000000 11376878 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11376878:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2157/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 50241 51080 203112 226 (by norm_num) (by decide +kernel)

theorem blk_51081_51920 : ∀ n ∈ Finset.Icc (51081:ℕ) 51920, Lag n := by
  apply block 51081 51920 196560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11392838:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 51081 1000000 11392838 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11392838:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (541/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 51081 51920 196560 227 (by norm_num) (by decide +kernel)

theorem blk_51921_52760 : ∀ n ∈ Finset.Icc (51921:ℕ) 52760, Lag n := by
  apply block 51921 52760 190464 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11408798:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 51921 1000000 11408798 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11408798:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2171/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 51921 52760 190464 229 (by norm_num) (by decide +kernel)

theorem blk_52761_53600 : ∀ n ∈ Finset.Icc (52761:ℕ) 53600, Lag n := by
  apply block 52761 53600 205200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11424628:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 52761 1000000 11424628 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11424628:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1089/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 52761 53600 205200 231 (by norm_num) (by decide +kernel)

theorem blk_53601_54440 : ∀ n ∈ Finset.Icc (53601:ℕ) 54440, Lag n := by
  apply block 53601 54440 196416 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11439748:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 53601 1000000 11439748 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11439748:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4369/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 53601 54440 196416 233 (by norm_num) (by decide +kernel)

theorem blk_54441_55280 : ∀ n ∈ Finset.Icc (54441:ℕ) 55280, Lag n := by
  apply block 54441 55280 208320 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11454868:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 54441 1000000 11454868 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11454868:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4383/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 54441 55280 208320 235 (by norm_num) (by decide +kernel)

theorem blk_55281_56120 : ∀ n ∈ Finset.Icc (55281:ℕ) 56120, Lag n := by
  apply block 55281 56120 232128 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11469988:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 55281 1000000 11469988 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11469988:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1099/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 55281 56120 232128 236 (by norm_num) (by decide +kernel)

theorem blk_56121_56960 : ∀ n ∈ Finset.Icc (56121:ℕ) 56960, Lag n := by
  apply block 56121 56960 211680 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11484542:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 56121 1000000 11484542 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11484542:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4409/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 56121 56960 211680 238 (by norm_num) (by decide +kernel)

theorem blk_56961_57800 : ∀ n ∈ Finset.Icc (56961:ℕ) 57800, Lag n := by
  apply block 56961 57800 217728 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11498822:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 56961 1000000 11498822 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11498822:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4421/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 56961 57800 217728 240 (by norm_num) (by decide +kernel)

theorem blk_57801_58640 : ∀ n ∈ Finset.Icc (57801:ℕ) 58640, Lag n := by
  apply block 57801 58640 224640 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11513102:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 57801 1000000 11513102 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11513102:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4433/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 57801 58640 224640 242 (by norm_num) (by decide +kernel)

theorem blk_58641_59480 : ∀ n ∈ Finset.Icc (58641:ℕ) 59480, Lag n := by
  apply block 58641 59480 223200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11527382:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 58641 1000000 11527382 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11527382:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2223/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 58641 59480 223200 243 (by norm_num) (by decide +kernel)

theorem blk_59481_60320 : ∀ n ∈ Finset.Icc (59481:ℕ) 60320, Lag n := by
  apply block 59481 60320 225792 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11541004:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 59481 1000000 11541004 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11541004:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2229/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 59481 60320 225792 245 (by norm_num) (by decide +kernel)

theorem blk_60321_61160 : ∀ n ∈ Finset.Icc (60321:ℕ) 61160, Lag n := by
  apply block 60321 61160 243840 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11554444:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 60321 1000000 11554444 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11554444:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4469/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 60321 61160 243840 247 (by norm_num) (by decide +kernel)

theorem blk_61161_62000 : ∀ n ∈ Finset.Icc (61161:ℕ) 62000, Lag n := by
  apply block 61161 62000 224874 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11567884:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 61161 1000000 11567884 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11567884:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4481/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 61161 62000 224874 248 (by norm_num) (by decide +kernel)

theorem blk_62001_62840 : ∀ n ∈ Finset.Icc (62001:ℕ) 62840, Lag n := by
  apply block 62001 62840 226176 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11581324:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 62001 1000000 11581324 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11581324:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1123/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 62001 62840 226176 250 (by norm_num) (by decide +kernel)

theorem blk_62841_63680 : ∀ n ∈ Finset.Icc (62841:ℕ) 63680, Lag n := by
  apply block 62841 63680 243360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11594423:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 62841 1000000 11594423 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11594423:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (563/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 62841 63680 243360 252 (by norm_num) (by decide +kernel)

theorem blk_63681_64520 : ∀ n ∈ Finset.Icc (63681:ℕ) 64520, Lag n := by
  apply block 63681 64520 241920 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11607023:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 63681 1000000 11607023 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11607023:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (903/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 63681 64520 241920 254 (by norm_num) (by decide +kernel)

theorem blk_64521_65360 : ∀ n ∈ Finset.Icc (64521:ℕ) 65360, Lag n := by
  apply block 64521 65360 246240 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11619623:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 64521 1000000 11619623 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11619623:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (181/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 64521 65360 246240 255 (by norm_num) (by decide +kernel)

theorem blk_65361_66200 : ∀ n ∈ Finset.Icc (65361:ℕ) 66200, Lag n := by
  apply block 65361 66200 270816 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11632223:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 65361 1000000 11632223 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11632223:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (567/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 65361 66200 270816 257 (by norm_num) (by decide +kernel)

theorem blk_66201_67040 : ∀ n ∈ Finset.Icc (66201:ℕ) 67040, Lag n := by
  apply block 66201 67040 241920 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11644823:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 66201 1000000 11644823 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11644823:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4547/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 66201 67040 241920 258 (by norm_num) (by decide +kernel)

theorem blk_67041_67880 : ∀ n ∈ Finset.Icc (67041:ℕ) 67880, Lag n := by
  apply block 67041 67880 252960 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11657048:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 67041 1000000 11657048 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11657048:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2279/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 67041 67880 252960 260 (by norm_num) (by decide +kernel)

theorem blk_67881_68720 : ∀ n ∈ Finset.Icc (67881:ℕ) 68720, Lag n := by
  apply block 67881 68720 262080 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11668808:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 67881 1000000 11668808 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11668808:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (571/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 67881 68720 262080 262 (by norm_num) (by decide +kernel)

theorem blk_68721_69560 : ∀ n ∈ Finset.Icc (68721:ℕ) 69560, Lag n := by
  apply block 68721 69560 270816 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11680568:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 68721 1000000 11680568 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11680568:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2289/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 68721 69560 270816 263 (by norm_num) (by decide +kernel)

theorem blk_69561_70400 : ∀ n ∈ Finset.Icc (69561:ℕ) 70400, Lag n := by
  apply block 69561 70400 260400 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11692328:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 69561 1000000 11692328 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11692328:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1147/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 69561 70400 260400 265 (by norm_num) (by decide +kernel)

theorem blk_70401_71240 : ∀ n ∈ Finset.Icc (70401:ℕ) 71240, Lag n := by
  apply block 70401 71240 280098 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11704088:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 70401 1000000 11704088 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11704088:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2299/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 70401 71240 280098 266 (by norm_num) (by decide +kernel)

theorem blk_71241_72080 : ∀ n ∈ Finset.Icc (71241:ℕ) 72080, Lag n := by
  apply block 71241 72080 270072 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11715848:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 71241 1000000 11715848 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11715848:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (288/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 71241 72080 270072 268 (by norm_num) (by decide +kernel)

theorem blk_72081_72920 : ∀ n ∈ Finset.Icc (72081:ℕ) 72920, Lag n := by
  apply block 72081 72920 261888 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11726955:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 72081 1000000 11726955 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11726955:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4617/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 72081 72920 261888 270 (by norm_num) (by decide +kernel)

theorem blk_72921_73760 : ∀ n ∈ Finset.Icc (72921:ℕ) 73760, Lag n := by
  apply block 72921 73760 280800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11737875:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 72921 1000000 11737875 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11737875:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4627/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 72921 73760 280800 271 (by norm_num) (by decide +kernel)

theorem blk_73761_74600 : ∀ n ∈ Finset.Icc (73761:ℕ) 74600, Lag n := by
  apply block 73761 74600 292608 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11748795:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 73761 1000000 11748795 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11748795:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1159/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 73761 74600 292608 273 (by norm_num) (by decide +kernel)

theorem blk_74601_75440 : ∀ n ∈ Finset.Icc (74601:ℕ) 75440, Lag n := by
  apply block 74601 75440 280800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11759715:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 74601 1000000 11759715 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11759715:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (929/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 74601 75440 280800 274 (by norm_num) (by decide +kernel)

theorem blk_75441_76280 : ∀ n ∈ Finset.Icc (75441:ℕ) 76280, Lag n := by
  apply block 75441 76280 307520 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11770635:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 75441 1000000 11770635 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11770635:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (931/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 75441 76280 307520 276 (by norm_num) (by decide +kernel)

theorem blk_76281_77120 : ∀ n ∈ Finset.Icc (76281:ℕ) 77120, Lag n := by
  apply block 76281 77120 287280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11781555:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 76281 1000000 11781555 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11781555:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (583/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 76281 77120 287280 277 (by norm_num) (by decide +kernel)

theorem blk_77121_77960 : ∀ n ∈ Finset.Icc (77121:ℕ) 77960, Lag n := by
  apply block 77121 77960 290304 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11792277:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 77121 1000000 11792277 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11792277:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4673/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 77121 77960 290304 279 (by norm_num) (by decide +kernel)

theorem blk_77961_78800 : ∀ n ∈ Finset.Icc (77961:ℕ) 78800, Lag n := by
  apply block 77961 78800 299520 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11802357:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 77961 1000000 11802357 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11802357:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4681/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 77961 78800 299520 280 (by norm_num) (by decide +kernel)

theorem blk_78801_79640 : ∀ n ∈ Finset.Icc (78801:ℕ) 79640, Lag n := by
  apply block 78801 79640 304668 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11812437:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 78801 1000000 11812437 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11812437:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (469/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 78801 79640 304668 282 (by norm_num) (by decide +kernel)

theorem blk_79641_80480 : ∀ n ∈ Finset.Icc (79641:ℕ) 80480, Lag n := by
  apply block 79641 80480 297600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11822517:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 79641 1000000 11822517 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11822517:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4699/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 79641 80480 297600 283 (by norm_num) (by decide +kernel)

theorem blk_80481_81320 : ∀ n ∈ Finset.Icc (80481:ℕ) 81320, Lag n := by
  apply block 80481 81320 318864 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11832597:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 80481 1000000 11832597 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11832597:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4707/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 80481 81320 318864 285 (by norm_num) (by decide +kernel)

theorem blk_81321_82160 : ∀ n ∈ Finset.Icc (81321:ℕ) 82160, Lag n := by
  apply block 81321 82160 315952 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11842677:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 81321 1000000 11842677 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11842677:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1179/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 81321 82160 315952 286 (by norm_num) (by decide +kernel)

theorem blk_82161_83000 : ∀ n ∈ Finset.Icc (82161:ℕ) 83000, Lag n := by
  apply block 82161 83000 299832 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11852757:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 82161 1000000 11852757 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11852757:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1181/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 82161 83000 299832 288 (by norm_num) (by decide +kernel)

theorem blk_83001_83840 : ∀ n ∈ Finset.Icc (83001:ℕ) 83840, Lag n := by
  apply block 83001 83840 345600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11862837:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 83001 1000000 11862837 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11862837:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4733/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 83001 83840 345600 289 (by norm_num) (by decide +kernel)

theorem blk_83841_84680 : ∀ n ∈ Finset.Icc (83841:ℕ) 84680, Lag n := by
  apply block 83841 84680 315084 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11872409:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 83841 1000000 11872409 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11872409:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4741/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 83841 84680 315084 290 (by norm_num) (by decide +kernel)

theorem blk_84681_85520 : ∀ n ∈ Finset.Icc (84681:ℕ) 85520, Lag n := by
  apply block 84681 85520 294840 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11881649:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 84681 1000000 11881649 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11881649:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1187/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 84681 85520 294840 292 (by norm_num) (by decide +kernel)

theorem blk_85521_86360 : ∀ n ∈ Finset.Icc (85521:ℕ) 86360, Lag n := by
  apply block 85521 86360 348192 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11890889:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 85521 1000000 11890889 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11890889:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1189/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 85521 86360 348192 293 (by norm_num) (by decide +kernel)

theorem blk_86361_87200 : ∀ n ∈ Finset.Icc (86361:ℕ) 87200, Lag n := by
  apply block 86361 87200 322560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11900129:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 86361 1000000 11900129 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11900129:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1191/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 86361 87200 322560 295 (by norm_num) (by decide +kernel)

theorem blk_87201_88040 : ∀ n ∈ Finset.Icc (87201:ℕ) 88040, Lag n := by
  apply block 87201 88040 341376 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11909369:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 87201 1000000 11909369 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11909369:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1193/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 87201 88040 341376 296 (by norm_num) (by decide +kernel)

theorem blk_88041_88880 : ∀ n ∈ Finset.Icc (88041:ℕ) 88880, Lag n := by
  apply block 88041 88880 344565 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11918609:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 88041 1000000 11918609 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11918609:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (239/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 88041 88880 344565 298 (by norm_num) (by decide +kernel)

theorem blk_88881_89720 : ∀ n ∈ Finset.Icc (88881:ℕ) 89720, Lag n := by
  apply block 88881 89720 327600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11927849:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 88881 1000000 11927849 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11927849:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4787/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 88881 89720 327600 299 (by norm_num) (by decide +kernel)

theorem blk_89721_90560 : ∀ n ∈ Finset.Icc (89721:ℕ) 90560, Lag n := by
  apply block 89721 90560 326592 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11937089:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 89721 1000000 11937089 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11937089:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (959/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 89721 90560 326592 300 (by norm_num) (by decide +kernel)

theorem blk_90561_91400 : ∀ n ∈ Finset.Icc (90561:ℕ) 91400, Lag n := by
  apply block 90561 91400 365904 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11946329:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 90561 1000000 11946329 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11946329:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4803/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 90561 91400 365904 302 (by norm_num) (by decide +kernel)

theorem blk_91401_92240 : ∀ n ∈ Finset.Icc (91401:ℕ) 92240, Lag n := by
  apply block 91401 92240 334800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11955077:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 91401 1000000 11955077 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11955077:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (481/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 91401 92240 334800 303 (by norm_num) (by decide +kernel)

theorem blk_92241_93080 : ∀ n ∈ Finset.Icc (92241:ℕ) 93080, Lag n := by
  apply block 92241 93080 369024 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11963477:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 92241 1000000 11963477 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11963477:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4817/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 92241 93080 369024 305 (by norm_num) (by decide +kernel)

theorem blk_93081_93920 : ∀ n ∈ Finset.Icc (93081:ℕ) 93920, Lag n := by
  apply block 93081 93920 355680 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11971877:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 93081 1000000 11971877 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11971877:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (603/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 93081 93920 355680 306 (by norm_num) (by decide +kernel)

theorem blk_93921_94760 : ∀ n ∈ Finset.Icc (93921:ℕ) 94760, Lag n := by
  apply block 93921 94760 349440 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11980277:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 93921 1000000 11980277 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11980277:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4831/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 93921 94760 349440 307 (by norm_num) (by decide +kernel)

theorem blk_94761_95600 : ∀ n ∈ Finset.Icc (94761:ℕ) 95600, Lag n := by
  apply block 94761 95600 365760 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11988677:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 94761 1000000 11988677 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11988677:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2419/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 94761 95600 365760 309 (by norm_num) (by decide +kernel)

theorem blk_95601_96440 : ∀ n ∈ Finset.Icc (95601:ℕ) 96440, Lag n := by
  apply block 95601 96440 386880 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11997077:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 95601 1000000 11997077 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11997077:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (969/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 95601 96440 386880 310 (by norm_num) (by decide +kernel)

theorem blk_96441_97280 : ∀ n ∈ Finset.Icc (96441:ℕ) 97280, Lag n := by
  apply block 96441 97280 373464 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12005477:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 96441 1000000 12005477 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12005477:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (1213/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 96441 97280 373464 311 (by norm_num) (by decide +kernel)

theorem blk_97281_98120 : ∀ n ∈ Finset.Icc (97281:ℕ) 98120, Lag n := by
  apply block 97281 98120 362880 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12013877:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 97281 1000000 12013877 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12013877:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (4859/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 97281 98120 362880 313 (by norm_num) (by decide +kernel)

theorem blk_98121_98960 : ∀ n ∈ Finset.Icc (98121:ℕ) 98960, Lag n := by
  apply block 98121 98960 403200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12022277:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 98121 1000000 12022277 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12022277:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (2433/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 98121 98960 403200 314 (by norm_num) (by decide +kernel)

theorem blk_98961_99800 : ∀ n ∈ Finset.Icc (98961:ℕ) 99800, Lag n := by
  apply block 98961 99800 365040 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12030677:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 98961 1000000 12030677 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12030677:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (4873/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 98961 99800 365040 315 (by norm_num) (by decide +kernel)

theorem blk_99801_100000 : ∀ n ∈ Finset.Icc (99801:ℕ) 100000, Lag n := by
  apply block 99801 100000 369360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12039077:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 99801 1000000 12039077 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12039077:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (61/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 99801 100000 369360 316 (by norm_num) (by decide +kernel)

theorem lagarias_bandfour : ∀ n : ℕ, 20001 ≤ n → n ≤ 100000 → Lag n := by
  intro n h1 h2
  have hc : n ∈ Finset.Icc (20001:ℕ) 20840 ∨ n ∈ Finset.Icc (20841:ℕ) 21680 ∨ n ∈ Finset.Icc (21681:ℕ) 22520 ∨ n ∈ Finset.Icc (22521:ℕ) 23360 ∨ n ∈ Finset.Icc (23361:ℕ) 24200 ∨ n ∈ Finset.Icc (24201:ℕ) 25040 ∨ n ∈ Finset.Icc (25041:ℕ) 25880 ∨ n ∈ Finset.Icc (25881:ℕ) 26720 ∨ n ∈ Finset.Icc (26721:ℕ) 27560 ∨ n ∈ Finset.Icc (27561:ℕ) 28400 ∨ n ∈ Finset.Icc (28401:ℕ) 29240 ∨ n ∈ Finset.Icc (29241:ℕ) 30080 ∨ n ∈ Finset.Icc (30081:ℕ) 30920 ∨ n ∈ Finset.Icc (30921:ℕ) 31760 ∨ n ∈ Finset.Icc (31761:ℕ) 32600 ∨ n ∈ Finset.Icc (32601:ℕ) 33440 ∨ n ∈ Finset.Icc (33441:ℕ) 34280 ∨ n ∈ Finset.Icc (34281:ℕ) 35120 ∨ n ∈ Finset.Icc (35121:ℕ) 35960 ∨ n ∈ Finset.Icc (35961:ℕ) 36800 ∨ n ∈ Finset.Icc (36801:ℕ) 37640 ∨ n ∈ Finset.Icc (37641:ℕ) 38480 ∨ n ∈ Finset.Icc (38481:ℕ) 39320 ∨ n ∈ Finset.Icc (39321:ℕ) 40160 ∨ n ∈ Finset.Icc (40161:ℕ) 41000 ∨ n ∈ Finset.Icc (41001:ℕ) 41840 ∨ n ∈ Finset.Icc (41841:ℕ) 42680 ∨ n ∈ Finset.Icc (42681:ℕ) 43520 ∨ n ∈ Finset.Icc (43521:ℕ) 44360 ∨ n ∈ Finset.Icc (44361:ℕ) 45200 ∨ n ∈ Finset.Icc (45201:ℕ) 46040 ∨ n ∈ Finset.Icc (46041:ℕ) 46880 ∨ n ∈ Finset.Icc (46881:ℕ) 47720 ∨ n ∈ Finset.Icc (47721:ℕ) 48560 ∨ n ∈ Finset.Icc (48561:ℕ) 49400 ∨ n ∈ Finset.Icc (49401:ℕ) 50240 ∨ n ∈ Finset.Icc (50241:ℕ) 51080 ∨ n ∈ Finset.Icc (51081:ℕ) 51920 ∨ n ∈ Finset.Icc (51921:ℕ) 52760 ∨ n ∈ Finset.Icc (52761:ℕ) 53600 ∨ n ∈ Finset.Icc (53601:ℕ) 54440 ∨ n ∈ Finset.Icc (54441:ℕ) 55280 ∨ n ∈ Finset.Icc (55281:ℕ) 56120 ∨ n ∈ Finset.Icc (56121:ℕ) 56960 ∨ n ∈ Finset.Icc (56961:ℕ) 57800 ∨ n ∈ Finset.Icc (57801:ℕ) 58640 ∨ n ∈ Finset.Icc (58641:ℕ) 59480 ∨ n ∈ Finset.Icc (59481:ℕ) 60320 ∨ n ∈ Finset.Icc (60321:ℕ) 61160 ∨ n ∈ Finset.Icc (61161:ℕ) 62000 ∨ n ∈ Finset.Icc (62001:ℕ) 62840 ∨ n ∈ Finset.Icc (62841:ℕ) 63680 ∨ n ∈ Finset.Icc (63681:ℕ) 64520 ∨ n ∈ Finset.Icc (64521:ℕ) 65360 ∨ n ∈ Finset.Icc (65361:ℕ) 66200 ∨ n ∈ Finset.Icc (66201:ℕ) 67040 ∨ n ∈ Finset.Icc (67041:ℕ) 67880 ∨ n ∈ Finset.Icc (67881:ℕ) 68720 ∨ n ∈ Finset.Icc (68721:ℕ) 69560 ∨ n ∈ Finset.Icc (69561:ℕ) 70400 ∨ n ∈ Finset.Icc (70401:ℕ) 71240 ∨ n ∈ Finset.Icc (71241:ℕ) 72080 ∨ n ∈ Finset.Icc (72081:ℕ) 72920 ∨ n ∈ Finset.Icc (72921:ℕ) 73760 ∨ n ∈ Finset.Icc (73761:ℕ) 74600 ∨ n ∈ Finset.Icc (74601:ℕ) 75440 ∨ n ∈ Finset.Icc (75441:ℕ) 76280 ∨ n ∈ Finset.Icc (76281:ℕ) 77120 ∨ n ∈ Finset.Icc (77121:ℕ) 77960 ∨ n ∈ Finset.Icc (77961:ℕ) 78800 ∨ n ∈ Finset.Icc (78801:ℕ) 79640 ∨ n ∈ Finset.Icc (79641:ℕ) 80480 ∨ n ∈ Finset.Icc (80481:ℕ) 81320 ∨ n ∈ Finset.Icc (81321:ℕ) 82160 ∨ n ∈ Finset.Icc (82161:ℕ) 83000 ∨ n ∈ Finset.Icc (83001:ℕ) 83840 ∨ n ∈ Finset.Icc (83841:ℕ) 84680 ∨ n ∈ Finset.Icc (84681:ℕ) 85520 ∨ n ∈ Finset.Icc (85521:ℕ) 86360 ∨ n ∈ Finset.Icc (86361:ℕ) 87200 ∨ n ∈ Finset.Icc (87201:ℕ) 88040 ∨ n ∈ Finset.Icc (88041:ℕ) 88880 ∨ n ∈ Finset.Icc (88881:ℕ) 89720 ∨ n ∈ Finset.Icc (89721:ℕ) 90560 ∨ n ∈ Finset.Icc (90561:ℕ) 91400 ∨ n ∈ Finset.Icc (91401:ℕ) 92240 ∨ n ∈ Finset.Icc (92241:ℕ) 93080 ∨ n ∈ Finset.Icc (93081:ℕ) 93920 ∨ n ∈ Finset.Icc (93921:ℕ) 94760 ∨ n ∈ Finset.Icc (94761:ℕ) 95600 ∨ n ∈ Finset.Icc (95601:ℕ) 96440 ∨ n ∈ Finset.Icc (96441:ℕ) 97280 ∨ n ∈ Finset.Icc (97281:ℕ) 98120 ∨ n ∈ Finset.Icc (98121:ℕ) 98960 ∨ n ∈ Finset.Icc (98961:ℕ) 99800 ∨ n ∈ Finset.Icc (99801:ℕ) 100000 := by simp only [Finset.mem_Icc]; omega
  rcases hc with hc | hc
  · exact blk_20001_20840 n hc
  rcases hc with hc | hc
  · exact blk_20841_21680 n hc
  rcases hc with hc | hc
  · exact blk_21681_22520 n hc
  rcases hc with hc | hc
  · exact blk_22521_23360 n hc
  rcases hc with hc | hc
  · exact blk_23361_24200 n hc
  rcases hc with hc | hc
  · exact blk_24201_25040 n hc
  rcases hc with hc | hc
  · exact blk_25041_25880 n hc
  rcases hc with hc | hc
  · exact blk_25881_26720 n hc
  rcases hc with hc | hc
  · exact blk_26721_27560 n hc
  rcases hc with hc | hc
  · exact blk_27561_28400 n hc
  rcases hc with hc | hc
  · exact blk_28401_29240 n hc
  rcases hc with hc | hc
  · exact blk_29241_30080 n hc
  rcases hc with hc | hc
  · exact blk_30081_30920 n hc
  rcases hc with hc | hc
  · exact blk_30921_31760 n hc
  rcases hc with hc | hc
  · exact blk_31761_32600 n hc
  rcases hc with hc | hc
  · exact blk_32601_33440 n hc
  rcases hc with hc | hc
  · exact blk_33441_34280 n hc
  rcases hc with hc | hc
  · exact blk_34281_35120 n hc
  rcases hc with hc | hc
  · exact blk_35121_35960 n hc
  rcases hc with hc | hc
  · exact blk_35961_36800 n hc
  rcases hc with hc | hc
  · exact blk_36801_37640 n hc
  rcases hc with hc | hc
  · exact blk_37641_38480 n hc
  rcases hc with hc | hc
  · exact blk_38481_39320 n hc
  rcases hc with hc | hc
  · exact blk_39321_40160 n hc
  rcases hc with hc | hc
  · exact blk_40161_41000 n hc
  rcases hc with hc | hc
  · exact blk_41001_41840 n hc
  rcases hc with hc | hc
  · exact blk_41841_42680 n hc
  rcases hc with hc | hc
  · exact blk_42681_43520 n hc
  rcases hc with hc | hc
  · exact blk_43521_44360 n hc
  rcases hc with hc | hc
  · exact blk_44361_45200 n hc
  rcases hc with hc | hc
  · exact blk_45201_46040 n hc
  rcases hc with hc | hc
  · exact blk_46041_46880 n hc
  rcases hc with hc | hc
  · exact blk_46881_47720 n hc
  rcases hc with hc | hc
  · exact blk_47721_48560 n hc
  rcases hc with hc | hc
  · exact blk_48561_49400 n hc
  rcases hc with hc | hc
  · exact blk_49401_50240 n hc
  rcases hc with hc | hc
  · exact blk_50241_51080 n hc
  rcases hc with hc | hc
  · exact blk_51081_51920 n hc
  rcases hc with hc | hc
  · exact blk_51921_52760 n hc
  rcases hc with hc | hc
  · exact blk_52761_53600 n hc
  rcases hc with hc | hc
  · exact blk_53601_54440 n hc
  rcases hc with hc | hc
  · exact blk_54441_55280 n hc
  rcases hc with hc | hc
  · exact blk_55281_56120 n hc
  rcases hc with hc | hc
  · exact blk_56121_56960 n hc
  rcases hc with hc | hc
  · exact blk_56961_57800 n hc
  rcases hc with hc | hc
  · exact blk_57801_58640 n hc
  rcases hc with hc | hc
  · exact blk_58641_59480 n hc
  rcases hc with hc | hc
  · exact blk_59481_60320 n hc
  rcases hc with hc | hc
  · exact blk_60321_61160 n hc
  rcases hc with hc | hc
  · exact blk_61161_62000 n hc
  rcases hc with hc | hc
  · exact blk_62001_62840 n hc
  rcases hc with hc | hc
  · exact blk_62841_63680 n hc
  rcases hc with hc | hc
  · exact blk_63681_64520 n hc
  rcases hc with hc | hc
  · exact blk_64521_65360 n hc
  rcases hc with hc | hc
  · exact blk_65361_66200 n hc
  rcases hc with hc | hc
  · exact blk_66201_67040 n hc
  rcases hc with hc | hc
  · exact blk_67041_67880 n hc
  rcases hc with hc | hc
  · exact blk_67881_68720 n hc
  rcases hc with hc | hc
  · exact blk_68721_69560 n hc
  rcases hc with hc | hc
  · exact blk_69561_70400 n hc
  rcases hc with hc | hc
  · exact blk_70401_71240 n hc
  rcases hc with hc | hc
  · exact blk_71241_72080 n hc
  rcases hc with hc | hc
  · exact blk_72081_72920 n hc
  rcases hc with hc | hc
  · exact blk_72921_73760 n hc
  rcases hc with hc | hc
  · exact blk_73761_74600 n hc
  rcases hc with hc | hc
  · exact blk_74601_75440 n hc
  rcases hc with hc | hc
  · exact blk_75441_76280 n hc
  rcases hc with hc | hc
  · exact blk_76281_77120 n hc
  rcases hc with hc | hc
  · exact blk_77121_77960 n hc
  rcases hc with hc | hc
  · exact blk_77961_78800 n hc
  rcases hc with hc | hc
  · exact blk_78801_79640 n hc
  rcases hc with hc | hc
  · exact blk_79641_80480 n hc
  rcases hc with hc | hc
  · exact blk_80481_81320 n hc
  rcases hc with hc | hc
  · exact blk_81321_82160 n hc
  rcases hc with hc | hc
  · exact blk_82161_83000 n hc
  rcases hc with hc | hc
  · exact blk_83001_83840 n hc
  rcases hc with hc | hc
  · exact blk_83841_84680 n hc
  rcases hc with hc | hc
  · exact blk_84681_85520 n hc
  rcases hc with hc | hc
  · exact blk_85521_86360 n hc
  rcases hc with hc | hc
  · exact blk_86361_87200 n hc
  rcases hc with hc | hc
  · exact blk_87201_88040 n hc
  rcases hc with hc | hc
  · exact blk_88041_88880 n hc
  rcases hc with hc | hc
  · exact blk_88881_89720 n hc
  rcases hc with hc | hc
  · exact blk_89721_90560 n hc
  rcases hc with hc | hc
  · exact blk_90561_91400 n hc
  rcases hc with hc | hc
  · exact blk_91401_92240 n hc
  rcases hc with hc | hc
  · exact blk_92241_93080 n hc
  rcases hc with hc | hc
  · exact blk_93081_93920 n hc
  rcases hc with hc | hc
  · exact blk_93921_94760 n hc
  rcases hc with hc | hc
  · exact blk_94761_95600 n hc
  rcases hc with hc | hc
  · exact blk_95601_96440 n hc
  rcases hc with hc | hc
  · exact blk_96441_97280 n hc
  rcases hc with hc | hc
  · exact blk_97281_98120 n hc
  rcases hc with hc | hc
  · exact blk_98121_98960 n hc
  rcases hc with hc | hc
  · exact blk_98961_99800 n hc
  exact blk_99801_100000 n hc

#print axioms lagarias_bandfour
