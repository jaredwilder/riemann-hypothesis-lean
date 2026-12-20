import Mathlib
namespace DENS2
open Finset

theorem pt (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (a b N : ℝ) (ha : 1 ≤ a) (hab : a < b) (hbN : b ≤ N) :
    2 * a ^ (-σ) * b ^ (-σ) / |Real.log a - Real.log b| ≤ 2 * N ^ (1 - σ) * a ^ (-σ) / (b - a) := by
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hba : 0 < b - a := by linarith
  have hlog : (b - a) / b ≤ Real.log b - Real.log a := by
    rw [← Real.log_div hb0.ne' ha0.ne']
    have := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
    calc (b - a) / b = 1 - (b / a)⁻¹ := by field_simp
      _ ≤ _ := this
  have hpos : 0 < (b - a) / b := by positivity
  have hlp : 0 < Real.log b - Real.log a := lt_of_lt_of_le hpos hlog
  have habs : |Real.log a - Real.log b| = Real.log b - Real.log a := by
    rw [abs_sub_comm]; exact abs_of_pos hlp
  rw [habs, div_le_div_iff₀ hlp hba]
  have hb1 : b ^ (-σ) * b = b ^ (1 - σ) := by
    rw [Real.rpow_sub hb0, Real.rpow_one, Real.rpow_neg hb0.le]; field_simp
  have hbN' : b ^ (1 - σ) ≤ N ^ (1 - σ) := Real.rpow_le_rpow hb0.le hbN (by linarith)
  have e : b ^ (-σ) * (b - a) = b ^ (1 - σ) * ((b - a) / b) := by
    rw [← hb1]; field_simp
  have hA : 0 ≤ a ^ (-σ) := by positivity
  have hN0 : 0 ≤ N ^ (1 - σ) := Real.rpow_nonneg (by linarith) _
  calc 2 * a ^ (-σ) * b ^ (-σ) * (b - a) = 2 * a ^ (-σ) * (b ^ (1 - σ) * ((b - a) / b)) := by
        rw [← e]; ring
    _ ≤ 2 * a ^ (-σ) * (N ^ (1 - σ) * (Real.log b - Real.log a)) := by
        gcongr
    _ = _ := by ring

noncomputable def h (k : ℕ) : ℝ := if k = 0 then 0 else 1 / (k : ℝ)

lemma h_nonneg (k : ℕ) : 0 ≤ h k := by unfold h; split_ifs <;> positivity

noncomputable def od (σ : ℝ) (m n : ℕ) : ℝ :=
  if m = n then 0 else
    2 * ((m : ℝ) + 1) ^ (-σ) * ((n : ℝ) + 1) ^ (-σ) / |Real.log ((m : ℝ) + 1) - Real.log ((n : ℝ) + 1)|

lemma od_le (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (N m n : ℕ) (hm : m < N) (hn : n < N) :
    od σ m n ≤ 2 * (N : ℝ) ^ (1 - σ) * (((m : ℝ) + 1) ^ (-σ) + ((n : ℝ) + 1) ^ (-σ)) *
      (h (n - m) + h (m - n)) := by
  have hA : 0 ≤ ((m : ℝ) + 1) ^ (-σ) := by positivity
  have hB : 0 ≤ ((n : ℝ) + 1) ^ (-σ) := by positivity
  have hK : 0 ≤ (N : ℝ) ^ (1 - σ) := by positivity
  have h1 := h_nonneg (n - m)
  have h2 := h_nonneg (m - n)
  unfold od
  split_ifs with hmn
  · positivity
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · have p := pt σ hσ0 hσ1 ((m:ℝ)+1) ((n:ℝ)+1) N (by linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)])
      (by exact_mod_cast Nat.add_lt_add_right hlt 1) (by exact_mod_cast hn)
    have hh : h (n - m) = 1 / (((n:ℝ)+1) - ((m:ℝ)+1)) := by
      unfold h; rw [if_neg (by omega), Nat.cast_sub hlt.le]; ring_nf
    have hz : h (m - n) = 0 := by unfold h; rw [if_pos (by omega)]
    rw [hz, add_zero]
    calc _ ≤ 2 * (N:ℝ) ^ (1 - σ) * ((m:ℝ)+1) ^ (-σ) / (((n:ℝ)+1) - ((m:ℝ)+1)) := p
      _ = 2 * (N:ℝ) ^ (1 - σ) * ((m:ℝ)+1) ^ (-σ) * h (n - m) := by rw [hh]; ring
      _ ≤ _ := by gcongr; linarith
  · have p := pt σ hσ0 hσ1 ((n:ℝ)+1) ((m:ℝ)+1) N (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])
      (by exact_mod_cast Nat.add_lt_add_right hgt 1) (by exact_mod_cast hm)
    have hh : h (m - n) = 1 / (((m:ℝ)+1) - ((n:ℝ)+1)) := by
      unfold h; rw [if_neg (by omega), Nat.cast_sub hgt.le]; ring_nf
    have hz : h (n - m) = 0 := by unfold h; rw [if_pos (by omega)]
    rw [hz, zero_add, abs_sub_comm, mul_right_comm 2 (((m:ℝ)+1) ^ (-σ))]
    calc _ ≤ 2 * (N:ℝ) ^ (1 - σ) * ((n:ℝ)+1) ^ (-σ) / (((m:ℝ)+1) - ((n:ℝ)+1)) := p
      _ = 2 * (N:ℝ) ^ (1 - σ) * ((n:ℝ)+1) ^ (-σ) * h (m - n) := by rw [hh]; ring
      _ ≤ _ := by gcongr; linarith

lemma hsum1 (m N : ℕ) : ∑ n ∈ range N, h (n - m) ≤ ∑ k ∈ range N, h k := by
  have e := Finset.sum_filter_of_ne (s := range N) (f := fun n => h (n - m)) (p := fun n => m < n)
    (by intro n _ hne; by_contra hc; apply hne; simp [h, show n - m = 0 by omega])
  rw [← e, ← Finset.sum_image (g := fun n => n - m) (f := h)
    (by intro x hx y hy hxy; simp at hx hy hxy; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · intro k _ _; exact h_nonneg k

lemma hsum2 (m N : ℕ) (hm : m < N) : ∑ n ∈ range N, h (m - n) ≤ ∑ k ∈ range N, h k := by
  have e := Finset.sum_filter_of_ne (s := range N) (f := fun n => h (m - n)) (p := fun n => n < m)
    (by intro n _ hne; by_contra hc; apply hne; simp [h, show m - n = 0 by omega])
  rw [← e, ← Finset.sum_image (g := fun n => m - n) (f := h)
    (by intro x hx y hy hxy; simp at hx hy hxy; omega)]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro k hk; simp at hk ⊢; omega
  · intro k _ _; exact h_nonneg k

/-- Off-diagonal bound for c_n = (n+1)^(-σ), lam_n = -log(n+1), 0 ≤ σ ≤ 1. -/
theorem offdiag_bound (σ : ℝ) (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1) (N : ℕ) :
    ∑ m ∈ range N, ∑ n ∈ range N, od σ m n ≤
      8 * (N : ℝ) ^ (1 - σ) * (∑ m ∈ range N, ((m : ℝ) + 1) ^ (-σ)) * (∑ k ∈ range N, h k) := by
  set A : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ (-σ) with hAdef
  set g : ℕ → ℕ → ℝ := fun m n => h (n - m) + h (m - n) with hg
  set K : ℝ := 2 * (N : ℝ) ^ (1 - σ) with hK
  set H : ℝ := ∑ k ∈ range N, h k with hH
  have step1 : ∑ m ∈ range N, ∑ n ∈ range N, od σ m n ≤
      ∑ m ∈ range N, ∑ n ∈ range N, K * (A m + A n) * g m n := by
    apply Finset.sum_le_sum; intro m hm; apply Finset.sum_le_sum; intro n hn
    simp only [Finset.mem_range] at hm hn
    exact od_le σ hσ0 hσ1 N m n hm hn
  have split : ∑ m ∈ range N, ∑ n ∈ range N, K * (A m + A n) * g m n =
      ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n +
      ∑ m ∈ range N, ∑ n ∈ range N, K * A n * g m n := by
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro m _
    rw [← Finset.sum_add_distrib]; apply Finset.sum_congr rfl; intro n _; ring
  have sym : ∑ m ∈ range N, ∑ n ∈ range N, K * A n * g m n =
      ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n := by
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro m _
    apply Finset.sum_congr rfl; intro n _; simp only [hg]; ring
  have hK0 : 0 ≤ K := by positivity
  have inner : ∀ m ∈ range N, ∑ n ∈ range N, K * A m * g m n ≤ K * A m * (2 * H) := by
    intro m hm
    rw [← Finset.mul_sum]
    have hA0 : 0 ≤ A m := by positivity
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    simp only [hg, Finset.sum_add_distrib]
    have := hsum1 m N
    have := hsum2 m N (Finset.mem_range.1 hm)
    linarith
  calc _ ≤ _ := step1
    _ = _ := split
    _ = 2 * ∑ m ∈ range N, ∑ n ∈ range N, K * A m * g m n := by rw [sym]; ring
    _ ≤ 2 * ∑ m ∈ range N, K * A m * (2 * H) := by gcongr with m hm; exact inner m hm
    _ = 8 * (N : ℝ) ^ (1 - σ) * (∑ m ∈ range N, A m) * H := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hK]; ring

end DENS2

#print axioms DENS2.offdiag_bound
