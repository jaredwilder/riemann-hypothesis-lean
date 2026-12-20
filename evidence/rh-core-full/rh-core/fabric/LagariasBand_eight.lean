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


theorem blk_84001_84840 : ∀ n ∈ Finset.Icc (84001:ℕ) 84840, Lag n := by
  apply block 84001 84840 315084 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11874169:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 84001 1000000 11874169 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11874169:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2371/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 84001 84840 315084 291 (by norm_num) (by decide +kernel)

theorem blk_84841_85680 : ∀ n ∈ Finset.Icc (84841:ℕ) 85680, Lag n := by
  apply block 84841 85680 348192 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11883409:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 84841 1000000 11883409 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11883409:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (19/40) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 84841 85680 348192 292 (by norm_num) (by decide +kernel)

theorem blk_85681_86520 : ∀ n ∈ Finset.Icc (85681:ℕ) 86520, Lag n := by
  apply block 85681 86520 316200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11892649:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 85681 1000000 11892649 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11892649:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2379/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 85681 86520 316200 294 (by norm_num) (by decide +kernel)

theorem blk_86521_87360 : ∀ n ∈ Finset.Icc (86521:ℕ) 87360, Lag n := by
  apply block 86521 87360 341376 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11901889:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 86521 1000000 11901889 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11901889:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (953/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 86521 87360 341376 295 (by norm_num) (by decide +kernel)

theorem blk_87361_88200 : ∀ n ∈ Finset.Icc (87361:ℕ) 88200, Lag n := by
  apply block 87361 88200 344565 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11911129:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 87361 1000000 11911129 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11911129:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4773/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 87361 88200 344565 296 (by norm_num) (by decide +kernel)

theorem blk_88201_89040 : ∀ n ∈ Finset.Icc (88201:ℕ) 89040, Lag n := by
  apply block 88201 89040 327600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11920369:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 88201 1000000 11920369 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11920369:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4781/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 88201 89040 327600 298 (by norm_num) (by decide +kernel)

theorem blk_89041_89880 : ∀ n ∈ Finset.Icc (89041:ℕ) 89880, Lag n := by
  apply block 89041 89880 326592 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11929609:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 89041 1000000 11929609 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11929609:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4789/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 89041 89880 326592 299 (by norm_num) (by decide +kernel)

theorem blk_89881_90720 : ∀ n ∈ Finset.Icc (89881:ℕ) 90720, Lag n := by
  apply block 89881 90720 365904 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11938849:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 89881 1000000 11938849 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11938849:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1199/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 89881 90720 365904 301 (by norm_num) (by decide +kernel)

theorem blk_90721_91560 : ∀ n ∈ Finset.Icc (90721:ℕ) 91560, Lag n := by
  apply block 90721 91560 336960 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11948089:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 90721 1000000 11948089 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11948089:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1201/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 90721 91560 336960 302 (by norm_num) (by decide +kernel)

theorem blk_91561_92400 : ∀ n ∈ Finset.Icc (91561:ℕ) 92400, Lag n := by
  apply block 91561 92400 369024 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11956677:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 91561 1000000 11956677 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11956677:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4811/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 91561 92400 369024 303 (by norm_num) (by decide +kernel)

theorem blk_92401_93240 : ∀ n ∈ Finset.Icc (92401:ℕ) 93240, Lag n := by
  apply block 92401 93240 355680 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11965077:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 92401 1000000 11965077 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11965077:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2409/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 92401 93240 355680 305 (by norm_num) (by decide +kernel)

theorem blk_93241_94080 : ∀ n ∈ Finset.Icc (93241:ℕ) 94080, Lag n := by
  apply block 93241 94080 355446 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11973477:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 93241 1000000 11973477 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11973477:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (193/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 93241 94080 355446 306 (by norm_num) (by decide +kernel)

theorem blk_94081_94920 : ∀ n ∈ Finset.Icc (94081:ℕ) 94920, Lag n := by
  apply block 94081 94920 349440 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11981877:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 94081 1000000 11981877 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11981877:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (302/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 94081 94920 349440 308 (by norm_num) (by decide +kernel)

theorem blk_94921_95760 : ∀ n ∈ Finset.Icc (94921:ℕ) 95760, Lag n := by
  apply block 94921 95760 386880 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11990277:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 94921 1000000 11990277 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11990277:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4839/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 94921 95760 386880 309 (by norm_num) (by decide +kernel)

theorem blk_95761_96600 : ∀ n ∈ Finset.Icc (95761:ℕ) 96600, Lag n := by
  apply block 95761 96600 357120 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11998677:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 95761 1000000 11998677 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11998677:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2423/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 95761 96600 357120 310 (by norm_num) (by decide +kernel)

theorem blk_96601_97440 : ∀ n ∈ Finset.Icc (96601:ℕ) 97440, Lag n := by
  apply block 96601 97440 373464 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12007077:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 96601 1000000 12007077 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12007077:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (4853/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 96601 97440 373464 312 (by norm_num) (by decide +kernel)

theorem blk_97441_98280 : ∀ n ∈ Finset.Icc (97441:ℕ) 98280, Lag n := by
  apply block 97441 98280 403200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12015477:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 97441 1000000 12015477 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12015477:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (243/500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 97441 98280 403200 313 (by norm_num) (by decide +kernel)

theorem blk_98281_99120 : ∀ n ∈ Finset.Icc (98281:ℕ) 99120, Lag n := by
  apply block 98281 99120 365040 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12023877:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 98281 1000000 12023877 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12023877:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (4867/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 98281 99120 365040 314 (by norm_num) (by decide +kernel)

theorem blk_99121_99960 : ∀ n ∈ Finset.Icc (99121:ℕ) 99960, Lag n := by
  apply block 99121 99960 369360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12032277:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 99121 1000000 12032277 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12032277:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (2437/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 99121 99960 369360 316 (by norm_num) (by decide +kernel)

theorem blk_99961_100000 : ∀ n ∈ Finset.Icc (99961:ℕ) 100000, Lag n := by
  apply block 99961 100000 286416 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((12040677:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 99961 1000000 12040677 (by norm_num) (by decide +kernel)))
    exact anchor _ (((12040677:ℕ):ℝ)/((1000000:ℕ):ℝ)) 12 2 (4881/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 99961 100000 286416 316 (by norm_num) (by decide +kernel)

theorem lagarias_bandeight : ∀ n : ℕ, 84001 ≤ n → n ≤ 100000 → Lag n := by
  intro n h1 h2
  have hc : n ∈ Finset.Icc (84001:ℕ) 84840 ∨ n ∈ Finset.Icc (84841:ℕ) 85680 ∨ n ∈ Finset.Icc (85681:ℕ) 86520 ∨ n ∈ Finset.Icc (86521:ℕ) 87360 ∨ n ∈ Finset.Icc (87361:ℕ) 88200 ∨ n ∈ Finset.Icc (88201:ℕ) 89040 ∨ n ∈ Finset.Icc (89041:ℕ) 89880 ∨ n ∈ Finset.Icc (89881:ℕ) 90720 ∨ n ∈ Finset.Icc (90721:ℕ) 91560 ∨ n ∈ Finset.Icc (91561:ℕ) 92400 ∨ n ∈ Finset.Icc (92401:ℕ) 93240 ∨ n ∈ Finset.Icc (93241:ℕ) 94080 ∨ n ∈ Finset.Icc (94081:ℕ) 94920 ∨ n ∈ Finset.Icc (94921:ℕ) 95760 ∨ n ∈ Finset.Icc (95761:ℕ) 96600 ∨ n ∈ Finset.Icc (96601:ℕ) 97440 ∨ n ∈ Finset.Icc (97441:ℕ) 98280 ∨ n ∈ Finset.Icc (98281:ℕ) 99120 ∨ n ∈ Finset.Icc (99121:ℕ) 99960 ∨ n ∈ Finset.Icc (99961:ℕ) 100000 := by simp only [Finset.mem_Icc]; omega
  rcases hc with hc | hc
  · exact blk_84001_84840 n hc
  rcases hc with hc | hc
  · exact blk_84841_85680 n hc
  rcases hc with hc | hc
  · exact blk_85681_86520 n hc
  rcases hc with hc | hc
  · exact blk_86521_87360 n hc
  rcases hc with hc | hc
  · exact blk_87361_88200 n hc
  rcases hc with hc | hc
  · exact blk_88201_89040 n hc
  rcases hc with hc | hc
  · exact blk_89041_89880 n hc
  rcases hc with hc | hc
  · exact blk_89881_90720 n hc
  rcases hc with hc | hc
  · exact blk_90721_91560 n hc
  rcases hc with hc | hc
  · exact blk_91561_92400 n hc
  rcases hc with hc | hc
  · exact blk_92401_93240 n hc
  rcases hc with hc | hc
  · exact blk_93241_94080 n hc
  rcases hc with hc | hc
  · exact blk_94081_94920 n hc
  rcases hc with hc | hc
  · exact blk_94921_95760 n hc
  rcases hc with hc | hc
  · exact blk_95761_96600 n hc
  rcases hc with hc | hc
  · exact blk_96601_97440 n hc
  rcases hc with hc | hc
  · exact blk_97441_98280 n hc
  rcases hc with hc | hc
  · exact blk_98281_99120 n hc
  rcases hc with hc | hc
  · exact blk_99121_99960 n hc
  exact blk_99961_100000 n hc

#print axioms lagarias_bandeight
