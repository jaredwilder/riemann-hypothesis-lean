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


theorem blk_68001_68840 : ∀ n ∈ Finset.Icc (68001:ℕ) 68840, Lag n := by
  apply block 68001 68840 262080 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11670488:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 68001 1000000 11670488 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11670488:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4569/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 68001 68840 262080 262 (by norm_num) (by decide +kernel)

theorem blk_68841_69680 : ∀ n ∈ Finset.Icc (68841:ℕ) 69680, Lag n := by
  apply block 68841 69680 270816 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11682248:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 68841 1000000 11682248 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11682248:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4579/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 68841 69680 270816 263 (by norm_num) (by decide +kernel)

theorem blk_69681_70520 : ∀ n ∈ Finset.Icc (69681:ℕ) 70520, Lag n := by
  apply block 69681 70520 260400 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11694008:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 69681 1000000 11694008 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11694008:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4589/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 69681 70520 260400 265 (by norm_num) (by decide +kernel)

theorem blk_70521_71360 : ∀ n ∈ Finset.Icc (70521:ℕ) 71360, Lag n := by
  apply block 70521 71360 280098 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11705768:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 70521 1000000 11705768 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11705768:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4599/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 70521 71360 280098 267 (by norm_num) (by decide +kernel)

theorem blk_71361_72200 : ∀ n ∈ Finset.Icc (71361:ℕ) 72200, Lag n := by
  apply block 71361 72200 268800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11717528:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 71361 1000000 11717528 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11717528:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4609/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 71361 72200 268800 268 (by norm_num) (by decide +kernel)

theorem blk_72201_73040 : ∀ n ∈ Finset.Icc (72201:ℕ) 73040, Lag n := by
  apply block 72201 73040 261888 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11728515:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 72201 1000000 11728515 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11728515:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4619/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 72201 73040 261888 270 (by norm_num) (by decide +kernel)

theorem blk_73041_73880 : ∀ n ∈ Finset.Icc (73041:ℕ) 73880, Lag n := by
  apply block 73041 73880 280800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11739435:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 73041 1000000 11739435 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11739435:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1157/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 73041 73880 280800 271 (by norm_num) (by decide +kernel)

theorem blk_73881_74720 : ∀ n ∈ Finset.Icc (73881:ℕ) 74720, Lag n := by
  apply block 73881 74720 292608 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11750355:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 73881 1000000 11750355 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11750355:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4637/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 73881 74720 292608 273 (by norm_num) (by decide +kernel)

theorem blk_74721_75560 : ∀ n ∈ Finset.Icc (74721:ℕ) 75560, Lag n := by
  apply block 74721 75560 280800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11761275:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 74721 1000000 11761275 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11761275:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4647/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 74721 75560 280800 274 (by norm_num) (by decide +kernel)

theorem blk_75561_76400 : ∀ n ∈ Finset.Icc (75561:ℕ) 76400, Lag n := by
  apply block 75561 76400 307520 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11772195:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 75561 1000000 11772195 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11772195:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (291/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 75561 76400 307520 276 (by norm_num) (by decide +kernel)

theorem blk_76401_77240 : ∀ n ∈ Finset.Icc (76401:ℕ) 77240, Lag n := by
  apply block 76401 77240 287280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11783115:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 76401 1000000 11783115 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11783115:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (933/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 76401 77240 287280 277 (by norm_num) (by decide +kernel)

theorem blk_77241_78080 : ∀ n ∈ Finset.Icc (77241:ℕ) 78080, Lag n := by
  apply block 77241 78080 290304 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11793717:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 77241 1000000 11793717 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11793717:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2337/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 77241 78080 290304 279 (by norm_num) (by decide +kernel)

theorem blk_78081_78920 : ∀ n ∈ Finset.Icc (78081:ℕ) 78920, Lag n := by
  apply block 78081 78920 299520 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11803797:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 78081 1000000 11803797 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11803797:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4683/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 78081 78920 299520 280 (by norm_num) (by decide +kernel)

theorem blk_78921_79760 : ∀ n ∈ Finset.Icc (78921:ℕ) 79760, Lag n := by
  apply block 78921 79760 304668 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11813877:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 78921 1000000 11813877 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11813877:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4691/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 78921 79760 304668 282 (by norm_num) (by decide +kernel)

theorem blk_79761_80600 : ∀ n ∈ Finset.Icc (79761:ℕ) 80600, Lag n := by
  apply block 79761 80600 297600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11823957:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 79761 1000000 11823957 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11823957:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (47/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 79761 80600 297600 283 (by norm_num) (by decide +kernel)

theorem blk_80601_81440 : ∀ n ∈ Finset.Icc (80601:ℕ) 81440, Lag n := by
  apply block 80601 81440 318864 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11834037:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 80601 1000000 11834037 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11834037:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1177/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 80601 81440 318864 285 (by norm_num) (by decide +kernel)

theorem blk_81441_82280 : ∀ n ∈ Finset.Icc (81441:ℕ) 82280, Lag n := by
  apply block 81441 82280 315952 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11844117:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 81441 1000000 11844117 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11844117:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4717/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 81441 82280 315952 286 (by norm_num) (by decide +kernel)

theorem blk_82281_83120 : ∀ n ∈ Finset.Icc (82281:ℕ) 83120, Lag n := by
  apply block 82281 83120 299832 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11854197:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 82281 1000000 11854197 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11854197:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (189/400) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 82281 83120 299832 288 (by norm_num) (by decide +kernel)

theorem blk_83121_83960 : ∀ n ∈ Finset.Icc (83121:ℕ) 83960, Lag n := by
  apply block 83121 83960 345600 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11864277:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 83121 1000000 11864277 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11864277:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2367/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 83121 83960 345600 289 (by norm_num) (by decide +kernel)

theorem blk_83961_84000 : ∀ n ∈ Finset.Icc (83961:ℕ) 84000, Lag n := by
  apply block 83961 84000 314496 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11873729:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 83961 1000000 11873729 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11873729:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2371/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 83961 84000 314496 289 (by norm_num) (by decide +kernel)

theorem lagarias_bandseven : ∀ n : ℕ, 68001 ≤ n → n ≤ 84000 → Lag n := by
  intro n h1 h2
  have hc : n ∈ Finset.Icc (68001:ℕ) 68840 ∨ n ∈ Finset.Icc (68841:ℕ) 69680 ∨ n ∈ Finset.Icc (69681:ℕ) 70520 ∨ n ∈ Finset.Icc (70521:ℕ) 71360 ∨ n ∈ Finset.Icc (71361:ℕ) 72200 ∨ n ∈ Finset.Icc (72201:ℕ) 73040 ∨ n ∈ Finset.Icc (73041:ℕ) 73880 ∨ n ∈ Finset.Icc (73881:ℕ) 74720 ∨ n ∈ Finset.Icc (74721:ℕ) 75560 ∨ n ∈ Finset.Icc (75561:ℕ) 76400 ∨ n ∈ Finset.Icc (76401:ℕ) 77240 ∨ n ∈ Finset.Icc (77241:ℕ) 78080 ∨ n ∈ Finset.Icc (78081:ℕ) 78920 ∨ n ∈ Finset.Icc (78921:ℕ) 79760 ∨ n ∈ Finset.Icc (79761:ℕ) 80600 ∨ n ∈ Finset.Icc (80601:ℕ) 81440 ∨ n ∈ Finset.Icc (81441:ℕ) 82280 ∨ n ∈ Finset.Icc (82281:ℕ) 83120 ∨ n ∈ Finset.Icc (83121:ℕ) 83960 ∨ n ∈ Finset.Icc (83961:ℕ) 84000 := by simp only [Finset.mem_Icc]; omega
  rcases hc with hc | hc
  · exact blk_68001_68840 n hc
  rcases hc with hc | hc
  · exact blk_68841_69680 n hc
  rcases hc with hc | hc
  · exact blk_69681_70520 n hc
  rcases hc with hc | hc
  · exact blk_70521_71360 n hc
  rcases hc with hc | hc
  · exact blk_71361_72200 n hc
  rcases hc with hc | hc
  · exact blk_72201_73040 n hc
  rcases hc with hc | hc
  · exact blk_73041_73880 n hc
  rcases hc with hc | hc
  · exact blk_73881_74720 n hc
  rcases hc with hc | hc
  · exact blk_74721_75560 n hc
  rcases hc with hc | hc
  · exact blk_75561_76400 n hc
  rcases hc with hc | hc
  · exact blk_76401_77240 n hc
  rcases hc with hc | hc
  · exact blk_77241_78080 n hc
  rcases hc with hc | hc
  · exact blk_78081_78920 n hc
  rcases hc with hc | hc
  · exact blk_78921_79760 n hc
  rcases hc with hc | hc
  · exact blk_79761_80600 n hc
  rcases hc with hc | hc
  · exact blk_80601_81440 n hc
  rcases hc with hc | hc
  · exact blk_81441_82280 n hc
  rcases hc with hc | hc
  · exact blk_82281_83120 n hc
  rcases hc with hc | hc
  · exact blk_83121_83960 n hc
  exact blk_83961_84000 n hc

#print axioms lagarias_bandseven
