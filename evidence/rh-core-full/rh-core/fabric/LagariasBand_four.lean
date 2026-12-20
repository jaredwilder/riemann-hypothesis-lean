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

theorem blk_35961_36000 : ∀ n ∈ Finset.Icc (35961:ℕ) 36000, Lag n := by
  apply block 35961 36000 127764 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11049531:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 35961 1000000 11049531 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11049531:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2011/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 35961 36000 127764 189 (by norm_num) (by decide +kernel)

theorem lagarias_bandfour : ∀ n : ℕ, 20001 ≤ n → n ≤ 36000 → Lag n := by
  intro n h1 h2
  have hc : n ∈ Finset.Icc (20001:ℕ) 20840 ∨ n ∈ Finset.Icc (20841:ℕ) 21680 ∨ n ∈ Finset.Icc (21681:ℕ) 22520 ∨ n ∈ Finset.Icc (22521:ℕ) 23360 ∨ n ∈ Finset.Icc (23361:ℕ) 24200 ∨ n ∈ Finset.Icc (24201:ℕ) 25040 ∨ n ∈ Finset.Icc (25041:ℕ) 25880 ∨ n ∈ Finset.Icc (25881:ℕ) 26720 ∨ n ∈ Finset.Icc (26721:ℕ) 27560 ∨ n ∈ Finset.Icc (27561:ℕ) 28400 ∨ n ∈ Finset.Icc (28401:ℕ) 29240 ∨ n ∈ Finset.Icc (29241:ℕ) 30080 ∨ n ∈ Finset.Icc (30081:ℕ) 30920 ∨ n ∈ Finset.Icc (30921:ℕ) 31760 ∨ n ∈ Finset.Icc (31761:ℕ) 32600 ∨ n ∈ Finset.Icc (32601:ℕ) 33440 ∨ n ∈ Finset.Icc (33441:ℕ) 34280 ∨ n ∈ Finset.Icc (34281:ℕ) 35120 ∨ n ∈ Finset.Icc (35121:ℕ) 35960 ∨ n ∈ Finset.Icc (35961:ℕ) 36000 := by simp only [Finset.mem_Icc]; omega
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
  exact blk_35961_36000 n hc

#print axioms lagarias_bandfour
