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


theorem blk_36001_36840 : ∀ n ∈ Finset.Icc (36001:ℕ) 36840, Lag n := by
  apply block 36001 36840 133920 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11050611:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 36001 1000000 11050611 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11050611:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4023/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 36001 36840 133920 191 (by norm_num) (by decide +kernel)

theorem blk_36841_37680 : ∀ n ∈ Finset.Icc (36841:ℕ) 37680, Lag n := by
  apply block 36841 37680 145152 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11073291:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 36841 1000000 11073291 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11073291:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (1011/2500) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 36841 37680 145152 194 (by norm_num) (by decide +kernel)

theorem blk_37681_38520 : ∀ n ∈ Finset.Icc (37681:ℕ) 38520, Lag n := by
  apply block 37681 38520 148800 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11095327:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 37681 1000000 11095327 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11095327:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (254/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 37681 38520 148800 196 (by norm_num) (by decide +kernel)

theorem blk_38521_39360 : ∀ n ∈ Finset.Icc (38521:ℕ) 39360, Lag n := by
  apply block 38521 39360 142848 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11117107:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 38521 1000000 11117107 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11117107:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4083/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 38521 39360 142848 198 (by norm_num) (by decide +kernel)

theorem blk_39361_40200 : ∀ n ∈ Finset.Icc (39361:ℕ) 40200, Lag n := by
  apply block 39361 40200 149916 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11138107:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 39361 1000000 11138107 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11138107:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2051/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 39361 40200 149916 200 (by norm_num) (by decide +kernel)

theorem blk_40201_41040 : ∀ n ∈ Finset.Icc (40201:ℕ) 41040, Lag n := by
  apply block 40201 41040 159120 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11158906:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 40201 1000000 11158906 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11158906:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4121/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 40201 41040 159120 202 (by norm_num) (by decide +kernel)

theorem blk_41041_41880 : ∀ n ∈ Finset.Icc (41041:ℕ) 41880, Lag n := by
  apply block 41041 41880 161280 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11179066:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 41041 1000000 11179066 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11179066:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4139/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 41041 41880 161280 204 (by norm_num) (by decide +kernel)

theorem blk_41881_42720 : ∀ n ∈ Finset.Icc (41881:ℕ) 42720, Lag n := by
  apply block 41881 42720 154752 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11199011:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 41881 1000000 11199011 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11199011:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4157/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 41881 42720 154752 206 (by norm_num) (by decide +kernel)

theorem blk_42721_43560 : ∀ n ∈ Finset.Icc (42721:ℕ) 43560, Lag n := by
  apply block 42721 43560 168480 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11218331:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 42721 1000000 11218331 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11218331:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2087/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 42721 43560 168480 208 (by norm_num) (by decide +kernel)

theorem blk_43561_44400 : ∀ n ∈ Finset.Icc (43561:ℕ) 44400, Lag n := by
  apply block 43561 44400 169344 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11237568:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 43561 1000000 11237568 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11237568:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4191/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 43561 44400 169344 210 (by norm_num) (by decide +kernel)

theorem blk_44401_45240 : ∀ n ∈ Finset.Icc (44401:ℕ) 45240, Lag n := by
  apply block 44401 45240 160704 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11256048:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 44401 1000000 11256048 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11256048:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (263/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 44401 45240 160704 212 (by norm_num) (by decide +kernel)

theorem blk_45241_46080 : ∀ n ∈ Finset.Icc (45241:ℕ) 46080, Lag n := by
  apply block 45241 46080 180048 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11274528:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 45241 1000000 11274528 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11274528:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (264/625) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 45241 46080 180048 214 (by norm_num) (by decide +kernel)

theorem blk_46081_46920 : ∀ n ∈ Finset.Icc (46081:ℕ) 46920, Lag n := by
  apply block 46081 46920 178560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11292381:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 46081 1000000 11292381 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11292381:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (53/125) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 46081 46920 178560 216 (by norm_num) (by decide +kernel)

theorem blk_46921_47760 : ∀ n ∈ Finset.Icc (46921:ℕ) 47760, Lag n := by
  apply block 46921 47760 181440 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11310021:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 46921 1000000 11310021 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11310021:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (851/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 46921 47760 181440 218 (by norm_num) (by decide +kernel)

theorem blk_47761_48600 : ∀ n ∈ Finset.Icc (47761:ℕ) 48600, Lag n := by
  apply block 47761 48600 187200 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11327519:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 47761 1000000 11327519 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11327519:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4271/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 47761 48600 187200 220 (by norm_num) (by decide +kernel)

theorem blk_48601_49440 : ∀ n ∈ Finset.Icc (48601:ℕ) 49440, Lag n := by
  apply block 48601 49440 188160 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11344319:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 48601 1000000 11344319 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11344319:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (2143/5000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 48601 49440 188160 222 (by norm_num) (by decide +kernel)

theorem blk_49441_50280 : ∀ n ∈ Finset.Icc (49441:ℕ) 50280, Lag n := by
  apply block 49441 50280 178560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11361119:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 49441 1000000 11361119 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11361119:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (43/100) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 49441 50280 178560 224 (by norm_num) (by decide +kernel)

theorem blk_50281_51120 : ∀ n ∈ Finset.Icc (50281:ℕ) 51120, Lag n := by
  apply block 50281 51120 203112 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11377638:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 50281 1000000 11377638 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11377638:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (863/2000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 50281 51120 203112 226 (by norm_num) (by decide +kernel)

theorem blk_51121_51960 : ∀ n ∈ Finset.Icc (51121:ℕ) 51960, Lag n := by
  apply block 51121 51960 196560 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11393598:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 51121 1000000 11393598 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11393598:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4329/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 51121 51960 196560 227 (by norm_num) (by decide +kernel)

theorem blk_51961_52000 : ∀ n ∈ Finset.Icc (51961:ℕ) 52000, Lag n := by
  apply block 51961 52000 153543 (by norm_num)
  · refine le_trans ?_ (F_mono (by norm_num : (1:ℝ) ≤ ((11409558:ℕ):ℝ)/((1000000:ℕ):ℝ)) (H_ge 51961 1000000 11409558 (by norm_num) (by decide +kernel)))
    exact anchor _ (((11409558:ℕ):ℝ)/((1000000:ℕ):ℝ)) 11 2 (4343/10000) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact allOK2_spec 51961 52000 153543 228 (by norm_num) (by decide +kernel)

theorem lagarias_bandfive : ∀ n : ℕ, 36001 ≤ n → n ≤ 52000 → Lag n := by
  intro n h1 h2
  have hc : n ∈ Finset.Icc (36001:ℕ) 36840 ∨ n ∈ Finset.Icc (36841:ℕ) 37680 ∨ n ∈ Finset.Icc (37681:ℕ) 38520 ∨ n ∈ Finset.Icc (38521:ℕ) 39360 ∨ n ∈ Finset.Icc (39361:ℕ) 40200 ∨ n ∈ Finset.Icc (40201:ℕ) 41040 ∨ n ∈ Finset.Icc (41041:ℕ) 41880 ∨ n ∈ Finset.Icc (41881:ℕ) 42720 ∨ n ∈ Finset.Icc (42721:ℕ) 43560 ∨ n ∈ Finset.Icc (43561:ℕ) 44400 ∨ n ∈ Finset.Icc (44401:ℕ) 45240 ∨ n ∈ Finset.Icc (45241:ℕ) 46080 ∨ n ∈ Finset.Icc (46081:ℕ) 46920 ∨ n ∈ Finset.Icc (46921:ℕ) 47760 ∨ n ∈ Finset.Icc (47761:ℕ) 48600 ∨ n ∈ Finset.Icc (48601:ℕ) 49440 ∨ n ∈ Finset.Icc (49441:ℕ) 50280 ∨ n ∈ Finset.Icc (50281:ℕ) 51120 ∨ n ∈ Finset.Icc (51121:ℕ) 51960 ∨ n ∈ Finset.Icc (51961:ℕ) 52000 := by simp only [Finset.mem_Icc]; omega
  rcases hc with hc | hc
  · exact blk_36001_36840 n hc
  rcases hc with hc | hc
  · exact blk_36841_37680 n hc
  rcases hc with hc | hc
  · exact blk_37681_38520 n hc
  rcases hc with hc | hc
  · exact blk_38521_39360 n hc
  rcases hc with hc | hc
  · exact blk_39361_40200 n hc
  rcases hc with hc | hc
  · exact blk_40201_41040 n hc
  rcases hc with hc | hc
  · exact blk_41041_41880 n hc
  rcases hc with hc | hc
  · exact blk_41881_42720 n hc
  rcases hc with hc | hc
  · exact blk_42721_43560 n hc
  rcases hc with hc | hc
  · exact blk_43561_44400 n hc
  rcases hc with hc | hc
  · exact blk_44401_45240 n hc
  rcases hc with hc | hc
  · exact blk_45241_46080 n hc
  rcases hc with hc | hc
  · exact blk_46081_46920 n hc
  rcases hc with hc | hc
  · exact blk_46921_47760 n hc
  rcases hc with hc | hc
  · exact blk_47761_48600 n hc
  rcases hc with hc | hc
  · exact blk_48601_49440 n hc
  rcases hc with hc | hc
  · exact blk_49441_50280 n hc
  rcases hc with hc | hc
  · exact blk_50281_51120 n hc
  rcases hc with hc | hc
  · exact blk_51121_51960 n hc
  exact blk_51961_52000 n hc

#print axioms lagarias_bandfive
