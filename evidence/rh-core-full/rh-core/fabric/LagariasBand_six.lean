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


theorem blk_52001_52840 : ∀ n ∈ Finset.Icc (52001:ℕ) 52840, Lag n := by
  apply block 52001 52840 190464 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11410318:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 52001 1000000 11410318 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11410318:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (543/1250) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 52001 52840 190464 229 (by norm_num) (by decide +kernel)

theorem blk_52841_53680 : ∀ n ∈ Finset.Icc (52841:ℕ) 53680, Lag n := by
  apply block 52841 53680 205200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11426068:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 52841 1000000 11426068 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11426068:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4357/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 52841 53680 205200 231 (by norm_num) (by decide +kernel)

theorem blk_53681_54520 : ∀ n ∈ Finset.Icc (53681:ℕ) 54520, Lag n := by
  apply block 53681 54520 196416 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11441188:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 53681 1000000 11441188 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11441188:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4371/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 53681 54520 196416 233 (by norm_num) (by decide +kernel)

theorem blk_54521_55360 : ∀ n ∈ Finset.Icc (54521:ℕ) 55360, Lag n := by
  apply block 54521 55360 208320 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11456308:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 54521 1000000 11456308 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11456308:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (274/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 54521 55360 208320 235 (by norm_num) (by decide +kernel)

theorem blk_55361_56200 : ∀ n ∈ Finset.Icc (55361:ℕ) 56200, Lag n := by
  apply block 55361 56200 232128 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11471428:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 55361 1000000 11471428 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11471428:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4397/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 55361 56200 232128 237 (by norm_num) (by decide +kernel)

theorem blk_56201_57040 : ∀ n ∈ Finset.Icc (56201:ℕ) 57040, Lag n := by
  apply block 56201 57040 210056 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11485902:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 56201 1000000 11485902 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11485902:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (441/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 56201 57040 210056 238 (by norm_num) (by decide +kernel)

theorem blk_57041_57880 : ∀ n ∈ Finset.Icc (57041:ℕ) 57880, Lag n := by
  apply block 57041 57880 217728 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11500182:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 57041 1000000 11500182 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11500182:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2211/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 57041 57880 217728 240 (by norm_num) (by decide +kernel)

theorem blk_57881_58720 : ∀ n ∈ Finset.Icc (57881:ℕ) 58720, Lag n := by
  apply block 57881 58720 224640 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11514462:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 57881 1000000 11514462 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11514462:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (887/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 57881 58720 224640 242 (by norm_num) (by decide +kernel)

theorem blk_58721_59560 : ∀ n ∈ Finset.Icc (58721:ℕ) 59560, Lag n := by
  apply block 58721 59560 223200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11528742:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 58721 1000000 11528742 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11528742:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4447/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 58721 59560 223200 244 (by norm_num) (by decide +kernel)

theorem blk_59561_60400 : ∀ n ∈ Finset.Icc (59561:ℕ) 60400, Lag n := by
  apply block 59561 60400 225792 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11542284:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 59561 1000000 11542284 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11542284:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4459/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 59561 60400 225792 245 (by norm_num) (by decide +kernel)

theorem blk_60401_61240 : ∀ n ∈ Finset.Icc (60401:ℕ) 61240, Lag n := by
  apply block 60401 61240 243840 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11555724:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 60401 1000000 11555724 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11555724:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (447/1000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 60401 61240 243840 247 (by norm_num) (by decide +kernel)

theorem blk_61241_62080 : ∀ n ∈ Finset.Icc (61241:ℕ) 62080, Lag n := by
  apply block 61241 62080 218400 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11569164:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 61241 1000000 11569164 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11569164:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2241/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 61241 62080 218400 249 (by norm_num) (by decide +kernel)

theorem blk_62081_62920 : ∀ n ∈ Finset.Icc (62081:ℕ) 62920, Lag n := by
  apply block 62081 62920 226176 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11582604:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 62081 1000000 11582604 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11582604:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2247/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 62081 62920 226176 250 (by norm_num) (by decide +kernel)

theorem blk_62921_63760 : ∀ n ∈ Finset.Icc (62921:ℕ) 63760, Lag n := by
  apply block 62921 63760 243360 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11595623:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 62921 1000000 11595623 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11595623:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (901/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 62921 63760 243360 252 (by norm_num) (by decide +kernel)

theorem blk_63761_64600 : ∀ n ∈ Finset.Icc (63761:ℕ) 64600, Lag n := by
  apply block 63761 64600 241920 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11608223:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 63761 1000000 11608223 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11608223:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1129/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 63761 64600 241920 254 (by norm_num) (by decide +kernel)

theorem blk_64601_65440 : ∀ n ∈ Finset.Icc (64601:ℕ) 65440, Lag n := by
  apply block 64601 65440 246240 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11620823:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 64601 1000000 11620823 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11620823:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2263/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 64601 65440 246240 255 (by norm_num) (by decide +kernel)

theorem blk_65441_66280 : ∀ n ∈ Finset.Icc (65441:ℕ) 66280, Lag n := by
  apply block 65441 66280 270816 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11633423:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 65441 1000000 11633423 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11633423:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4537/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 65441 66280 270816 257 (by norm_num) (by decide +kernel)

theorem blk_66281_67120 : ∀ n ∈ Finset.Icc (66281:ℕ) 67120, Lag n := by
  apply block 66281 67120 241920 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11646023:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 66281 1000000 11646023 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11646023:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1137/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 66281 67120 241920 259 (by norm_num) (by decide +kernel)

theorem blk_67121_67960 : ∀ n ∈ Finset.Icc (67121:ℕ) 67960, Lag n := by
  apply block 67121 67960 252960 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11658168:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 67121 1000000 11658168 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11658168:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4559/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 67121 67960 252960 260 (by norm_num) (by decide +kernel)

theorem blk_67961_68000 : ∀ n ∈ Finset.Icc (67961:ℕ) 68000, Lag n := by
  apply block 67961 68000 209664 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11669928:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 67961 1000000 11669928 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11669928:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4569/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 67961 68000 209664 260 (by norm_num) (by decide +kernel)

theorem lagarias_bandsix : ∀ n : ℕ, 52001 ≤ n → n ≤ 68000 → Lag n := by
  intro n h1 h2
  have hc : n ∈ Finset.Icc (52001:ℕ) 52840 ∨ n ∈ Finset.Icc (52841:ℕ) 53680 ∨ n ∈ Finset.Icc (53681:ℕ) 54520 ∨ n ∈ Finset.Icc (54521:ℕ) 55360 ∨ n ∈ Finset.Icc (55361:ℕ) 56200 ∨ n ∈ Finset.Icc (56201:ℕ) 57040 ∨ n ∈ Finset.Icc (57041:ℕ) 57880 ∨ n ∈ Finset.Icc (57881:ℕ) 58720 ∨ n ∈ Finset.Icc (58721:ℕ) 59560 ∨ n ∈ Finset.Icc (59561:ℕ) 60400 ∨ n ∈ Finset.Icc (60401:ℕ) 61240 ∨ n ∈ Finset.Icc (61241:ℕ) 62080 ∨ n ∈ Finset.Icc (62081:ℕ) 62920 ∨ n ∈ Finset.Icc (62921:ℕ) 63760 ∨ n ∈ Finset.Icc (63761:ℕ) 64600 ∨ n ∈ Finset.Icc (64601:ℕ) 65440 ∨ n ∈ Finset.Icc (65441:ℕ) 66280 ∨ n ∈ Finset.Icc (66281:ℕ) 67120 ∨ n ∈ Finset.Icc (67121:ℕ) 67960 ∨ n ∈ Finset.Icc (67961:ℕ) 68000 := by simp only [Finset.mem_Icc]; omega
  rcases hc with hc | hc
  · exact blk_52001_52840 n hc
  rcases hc with hc | hc
  · exact blk_52841_53680 n hc
  rcases hc with hc | hc
  · exact blk_53681_54520 n hc
  rcases hc with hc | hc
  · exact blk_54521_55360 n hc
  rcases hc with hc | hc
  · exact blk_55361_56200 n hc
  rcases hc with hc | hc
  · exact blk_56201_57040 n hc
  rcases hc with hc | hc
  · exact blk_57041_57880 n hc
  rcases hc with hc | hc
  · exact blk_57881_58720 n hc
  rcases hc with hc | hc
  · exact blk_58721_59560 n hc
  rcases hc with hc | hc
  · exact blk_59561_60400 n hc
  rcases hc with hc | hc
  · exact blk_60401_61240 n hc
  rcases hc with hc | hc
  · exact blk_61241_62080 n hc
  rcases hc with hc | hc
  · exact blk_62081_62920 n hc
  rcases hc with hc | hc
  · exact blk_62921_63760 n hc
  rcases hc with hc | hc
  · exact blk_63761_64600 n hc
  rcases hc with hc | hc
  · exact blk_64601_65440 n hc
  rcases hc with hc | hc
  · exact blk_65441_66280 n hc
  rcases hc with hc | hc
  · exact blk_66281_67120 n hc
  rcases hc with hc | hc
  · exact blk_67121_67960 n hc
  exact blk_67961_68000 n hc

#print axioms lagarias_bandsix
