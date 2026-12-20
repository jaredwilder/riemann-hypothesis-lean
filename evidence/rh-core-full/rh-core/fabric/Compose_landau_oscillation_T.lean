import Mathlib

set_option maxHeartbeats 400000

theorem bank_0  : Real.eulerMascheroniConstant < 2 / 3 := by
  intros; exact?

theorem bank_1  : 1 / 2 < Real.eulerMascheroniConstant := by
  intros; exact?

theorem bank_2 (lam : ℕ → ℝ) (N : ℕ) : lam N = lam 0 + ∑ k ∈ Finset.range N, (lam (k + 1) - lam k) := by
  intros; exact?

theorem bank_3  : ∀ N : ℕ, ∑ k ∈ Finset.range N, (1 : ℝ) = N := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_4 (lam : ℕ → ℝ) (h : ∀ n : ℕ, 1 ≤ n → 0 < lam n) : ∀ n : ℕ, 1 ≤ n → lam n ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_5 (lam : ℕ → ℝ) (h : ∀ n : ℕ, 1 ≤ n → 0 < lam n) : ∀ n : ℕ, 1 ≤ n → 0 ≤ lam n := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_6 (x : ℝ) (hx : 0 < x) : 0 < |x| := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_7 (lam : ℕ → ℝ) (h2 : lam 2 = 0.0923) : 0 < lam 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_8  : Real.log 1 = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_9  : (ArithmeticFunction.sigma 0 1 : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_10  : (ArithmeticFunction.sigma 1 1 : ℝ) = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_11  : ∀ n : ℕ, 0 ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_12 (H : ℝ) (hH : 0 < H) : Real.exp (Real.log H) = H := by
  intros; exact?

theorem bank_13 (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) : Real.log x ≤ Real.log y := by
  intros; exact?

theorem bank_14 (x y : ℝ) (h : x ≤ y) : Real.exp x ≤ Real.exp y := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_15  : ∀ n : ℕ, 0 < Real.exp (∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_16 (a : ℝ) : 0 ≤ a ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_17 (w1 w2 a1 a2 : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) : 0 ≤ w1 * a1 ^ 2 + w2 * a2 ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_18 (a b : ℝ) : 2 * a * b ≤ a ^ 2 + b ^ 2 := by
  intros; exact?

theorem bank_19 (a b : ℝ) : -(a ^ 2 + b ^ 2) ≤ 2 * a * b := by
  all_goals (first | (omega; done) | (decide; done) | (trivial; done) | ((constructor <;> intro <;> omega); done) | (ring; done) | (linarith; done) | (nlinarith; done) | (norm_num; done) | (simp; done) | ((intros; nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - 1), sq_nonneg (b - 1), sq_nonneg (a + 1), sq_nonneg (b + 1), sq_nonneg (a - b), sq_nonneg (a + b)]); done) | ((intros; nlinarith [sq_nonneg a, sq_nonneg b, mul_self_nonneg a]); done) | ((intros; positivity); done))

theorem bank_20 (a b : ℝ) : 0 ≤ 2 * a ^ 2 - 2 * a * b + b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_21  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (k : ℝ) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_22  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, ((k : ℝ) - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_23  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (2 : ℝ) * (k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_24 (a : ℝ) : 0 < a ^ 2 + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_25 (w : ℝ) (hw : 0 ≤ w) (a : ℝ) : 0 ≤ w * a ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_26 (t : ℝ) : 1 - Real.cos t ^ 2 = Real.sin t ^ 2 := by
  intros; exact?

theorem bank_27 (x : ℝ) : 0 < Real.exp (-x ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_28 (p r : ℝ) (hp : 0 < p) (hr : 0 < r) : 0 < p * r - (0 : ℝ) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_29 (z : ℝ) : 0 ≤ z * z := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_30 (t : ℝ) : 0 ≤ (1 + Real.cos t) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_31  : ∀ n : ℕ, (0 : ℝ) ≤ ∑ k ∈ Finset.range n, (k : ℝ) * (k : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_32 (a b : ℝ) : (a + b) ^ 2 + (a - b) ^ 2 = 2 * (a ^ 2 + b ^ 2) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_33  : ∀ s : ℂ, 1 ≤ s.re → riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_34  : ∀ s : ℂ, 1 < s.re → riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_35 (θ : ℝ) (hθ : θ < 1) : ∃ x : ℝ, θ < x ∧ x < 1 := by
  intros; exact?

theorem bank_36 (θ : ℝ) (hθ : θ < 1) : θ < (θ + 1) / 2 ∧ (θ + 1) / 2 < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_37 (θ : ℝ) (h : θ < 1 / 2) : θ < 1 / 2 ∧ (1 / 2 : ℝ) < 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_38 (C C' y : ℝ) (h : C ≤ C') (hy : 0 ≤ y) : C * y ≤ C' * y := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_39 (x θ : ℝ) (hx : 0 < x) : 0 < x ^ θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_40 (x : ℝ) (hx : 0 ≤ x) : (⌊x⌋₊ : ℝ) ≤ x := by
  intros; exact?

theorem bank_41 (x : ℝ) : (Finset.range (⌊x⌋₊ + 1)).card = ⌊x⌋₊ + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_42 (n : ℕ) : 0 ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_43  : (ArithmeticFunction.vonMangoldt 1 : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_44  : (ArithmeticFunction.vonMangoldt 0 : ℝ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_45  : (ArithmeticFunction.vonMangoldt 2 : ℝ) = Real.log 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_46 (x y : ℝ) (hxy : x ≤ y) : ⌊x⌋₊ ≤ ⌊y⌋₊ := by
  intros; exact?

theorem bank_47 (θ θ' : ℝ) (h : θ ≤ θ') (H : ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0) : ∀ s : ℂ, θ' < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_48 (θ : ℝ) (hθ : θ < 1) (h0 : 0 ≤ θ) : 0 < (θ + 1) / 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_49  : riemannZeta 2 = (Real.pi : ℂ) ^ 2 / 6 := by
  intros; exact?

theorem bank_50  : riemannZeta 4 = (Real.pi : ℂ) ^ 4 / 90 := by
  intros; exact?

theorem bank_51  : ∑ j ∈ Finset.range 1, ((-1 : ℂ) ^ j * (Nat.choose 0 j : ℂ) / riemannZeta (2 + 2 * (j : ℂ))) = 1 / riemannZeta 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_52  : ∀ k j : ℕ, k < j → Nat.choose k j = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_53  : ∑ j ∈ Finset.range 2, (-1 : ℤ) ^ j * (Nat.choose 1 j : ℤ) = 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_54  : (1 : ℝ) / (Real.pi ^ 2 / 6) - 1 / (Real.pi ^ 4 / 90) = 6 / Real.pi ^ 2 - 90 / Real.pi ^ 4 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_55 (a b : ℂ) : 1 / a - 1 / b = -(1 / b - 1 / a) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_56  : ∀ n : ℕ, (0 : ℝ) ≤ (ArithmeticFunction.vonMangoldt n : ℝ) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_57  : ∀ x : ℝ, 1 < x → riemannZeta (x : ℂ) ≠ 0 := by
  intros; exact?

theorem bank_58 (θ : ℝ) (hθ : θ < 1) : 0 < 1 - θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_59 (a b : ℝ) : 0 ≤ a ^ 2 - 2 * a * b + 2 * b ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_60 (t : ℝ) : Real.sin t ^ 2 + Real.cos t ^ 2 = 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_61 (t : ℝ) : Real.cos (2 * t) = 2 * Real.cos t ^ 2 - 1 := by
  intros; exact?

theorem bank_62 (x : ℝ) : 0 ≤ Real.exp (-x ^ 2) * (x - 1) ^ 2 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_63 (t : ℝ) : Real.cos t ^ 2 ≤ 1 := by
  intros; exact?

theorem bank_64  : ∀ n : ℕ, 0 ≤ 1 + Real.cos (n * (2 * Real.pi)) := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_65 (θ θ' : ℝ) (h : θ ≤ θ') : ∀ s : ℂ, θ' < s.re → θ < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_66 (s : ℂ) (hs : 1 < s.re) : riemannZeta s ≠ 0 := by
  intros; exact?

theorem bank_67 (s : ℝ) (hs : 1 < s) : riemannZeta (s : ℂ) ≠ 0 := by
  intros; exact?

theorem bank_68 (θ : ℝ) (h : ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0) : ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_69 (x : ℝ) (hx : 0 ≤ x) : (Finset.range (⌊x⌋₊ + 1)).card = ⌊x⌋₊ + 1 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_70 (N : ℕ) (x : ℝ) (N : ℝ) : N ≤ ⌊x⌋₊ := by
  intros; exact?

theorem bank_71  : ∀ x y : ℝ, x ≤ y → ⌊x⌋₊ ≤ ⌊y⌋₊ := by
  intros; exact?

theorem bank_72 (θ : ℝ) (hθ : θ < 0) (s : ℂ) (hs : s.re = 1 / 2) : θ < s.re := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_73 (a a' : ℝ) (h : a ≤ a') (H : ∀ s : ℂ, a ≤ s.re → s.re < 1 → riemannZeta s ≠ 0) : ∀ s : ℂ, a' ≤ s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem bank_74 (x : ℝ) : x < (⌊x⌋₊ : ℝ) + 1 := by
  intros; exact?

theorem bank_75  : ∀ n : ℕ, (ArithmeticFunction.vonMangoldt n : ℝ) ≤ Real.log n := by
  intros; exact?

theorem bank_76 (a b : ℝ) : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by
  intros; exact?

theorem bank_77 (x y θ : ℝ) (hθ : 0 ≤ θ) (hx : 0 ≤ x) (hxy : x ≤ y) : x ^ θ ≤ y ^ θ := by
  intros; exact?

theorem bank_78 (x θ θ' : ℝ) (hx : 1 ≤ x) (h : θ ≤ θ') : x ^ θ ≤ x ^ θ' := by
  intros; exact?

theorem bank_79 (C θ x : ℝ) (hC : 0 ≤ C) (hx : 0 ≤ x) : 0 ≤ C * x ^ θ := by
  first | (intros; grind) | (intros; nlinarith) | (intros; positivity) | (decide; done) | (norm_num; done) | (simp; done) | (omega; done) | (intros; omega) | (intros; simp_all; done) | (aesop; done)

theorem compose_landau_oscillation_T (θ C : ℝ) (hθ : θ < 1) (hψ : ∀ x : ℝ, 2 ≤ x → (∑ n ∈ Finset.range (⌊x⌋₊ + 1), (ArithmeticFunction.vonMangoldt n : ℝ)) - x ≤ C * x ^ θ) : ∀ s : ℂ, θ < s.re → s.re < 1 → riemannZeta s ≠ 0 := by
  first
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
  | (exact bank_40)
  | (simpa using bank_40)
  | (exact bank_40 _)
  | (exact bank_41)
  | (simpa using bank_41)
  | (exact bank_41 _)
  | (exact bank_42)
  | (simpa using bank_42)
  | (exact bank_42 _)
  | (exact bank_43)
  | (simpa using bank_43)
  | (exact bank_43 _)
  | (exact bank_44)
  | (simpa using bank_44)
  | (exact bank_44 _)
  | (exact bank_45)
  | (simpa using bank_45)
  | (exact bank_45 _)
  | (exact bank_46)
  | (simpa using bank_46)
  | (exact bank_46 _)
  | (exact bank_47)
  | (simpa using bank_47)
  | (exact bank_47 _)
  | (exact bank_48)
  | (simpa using bank_48)
  | (exact bank_48 _)
  | (exact bank_49)
  | (simpa using bank_49)
  | (exact bank_49 _)
  | (exact bank_50)
  | (simpa using bank_50)
  | (exact bank_50 _)
  | (exact bank_51)
  | (simpa using bank_51)
  | (exact bank_51 _)
  | (exact bank_52)
  | (simpa using bank_52)
  | (exact bank_52 _)
  | (exact bank_53)
  | (simpa using bank_53)
  | (exact bank_53 _)
  | (exact bank_54)
  | (simpa using bank_54)
  | (exact bank_54 _)
  | (exact bank_55)
  | (simpa using bank_55)
  | (exact bank_55 _)
  | (exact bank_56)
  | (simpa using bank_56)
  | (exact bank_56 _)
  | (exact bank_57)
  | (simpa using bank_57)
  | (exact bank_57 _)
  | (exact bank_58)
  | (simpa using bank_58)
  | (exact bank_58 _)
  | (exact bank_59)
  | (simpa using bank_59)
  | (exact bank_59 _)
  | (exact bank_60)
  | (simpa using bank_60)
  | (exact bank_60 _)
  | (exact bank_61)
  | (simpa using bank_61)
  | (exact bank_61 _)
  | (exact bank_62)
  | (simpa using bank_62)
  | (exact bank_62 _)
  | (exact bank_63)
  | (simpa using bank_63)
  | (exact bank_63 _)
  | (exact bank_64)
  | (simpa using bank_64)
  | (exact bank_64 _)
  | (exact bank_65)
  | (simpa using bank_65)
  | (exact bank_65 _)
  | (exact bank_66)
  | (simpa using bank_66)
  | (exact bank_66 _)
  | (exact bank_67)
  | (simpa using bank_67)
  | (exact bank_67 _)
  | (exact bank_68)
  | (simpa using bank_68)
  | (exact bank_68 _)
  | (exact bank_69)
  | (simpa using bank_69)
  | (exact bank_69 _)
  | (exact bank_70)
  | (simpa using bank_70)
  | (exact bank_70 _)
  | (exact bank_71)
  | (simpa using bank_71)
  | (exact bank_71 _)
  | (exact bank_72)
  | (simpa using bank_72)
  | (exact bank_72 _)
  | (exact bank_73)
  | (simpa using bank_73)
  | (exact bank_73 _)
  | (exact bank_74)
  | (simpa using bank_74)
  | (exact bank_74 _)
  | (exact bank_75)
  | (simpa using bank_75)
  | (exact bank_75 _)
  | (exact bank_76)
  | (simpa using bank_76)
  | (exact bank_76 _)
  | (exact bank_77)
  | (simpa using bank_77)
  | (exact bank_77 _)
  | (exact bank_78)
  | (simpa using bank_78)
  | (exact bank_78 _)
  | (exact bank_79)
  | (simpa using bank_79)
  | (exact bank_79 _)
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
  | (exact bank_40 ‹_›)
  | (exact (bank_40).mp ‹_›)
  | (exact (bank_40).mpr ‹_›)
  | (exact bank_40 (by assumption))
  | (simpa using bank_40 ‹_›)
  | (exact bank_41 ‹_›)
  | (exact (bank_41).mp ‹_›)
  | (exact (bank_41).mpr ‹_›)
  | (exact bank_41 (by assumption))
  | (simpa using bank_41 ‹_›)
  | (exact bank_42 ‹_›)
  | (exact (bank_42).mp ‹_›)
  | (exact (bank_42).mpr ‹_›)
  | (exact bank_42 (by assumption))
  | (simpa using bank_42 ‹_›)
  | (exact bank_43 ‹_›)
  | (exact (bank_43).mp ‹_›)
  | (exact (bank_43).mpr ‹_›)
  | (exact bank_43 (by assumption))
  | (simpa using bank_43 ‹_›)
  | (exact bank_44 ‹_›)
  | (exact (bank_44).mp ‹_›)
  | (exact (bank_44).mpr ‹_›)
  | (exact bank_44 (by assumption))
  | (simpa using bank_44 ‹_›)
  | (exact bank_45 ‹_›)
  | (exact (bank_45).mp ‹_›)
  | (exact (bank_45).mpr ‹_›)
  | (exact bank_45 (by assumption))
  | (simpa using bank_45 ‹_›)
  | (exact bank_46 ‹_›)
  | (exact (bank_46).mp ‹_›)
  | (exact (bank_46).mpr ‹_›)
  | (exact bank_46 (by assumption))
  | (simpa using bank_46 ‹_›)
  | (exact bank_47 ‹_›)
  | (exact (bank_47).mp ‹_›)
  | (exact (bank_47).mpr ‹_›)
  | (exact bank_47 (by assumption))
  | (simpa using bank_47 ‹_›)
  | (exact bank_48 ‹_›)
  | (exact (bank_48).mp ‹_›)
  | (exact (bank_48).mpr ‹_›)
  | (exact bank_48 (by assumption))
  | (simpa using bank_48 ‹_›)
  | (exact bank_49 ‹_›)
  | (exact (bank_49).mp ‹_›)
  | (exact (bank_49).mpr ‹_›)
  | (exact bank_49 (by assumption))
  | (simpa using bank_49 ‹_›)
  | (exact bank_50 ‹_›)
  | (exact (bank_50).mp ‹_›)
  | (exact (bank_50).mpr ‹_›)
  | (exact bank_50 (by assumption))
  | (simpa using bank_50 ‹_›)
  | (exact bank_51 ‹_›)
  | (exact (bank_51).mp ‹_›)
  | (exact (bank_51).mpr ‹_›)
  | (exact bank_51 (by assumption))
  | (simpa using bank_51 ‹_›)
  | (exact bank_52 ‹_›)
  | (exact (bank_52).mp ‹_›)
  | (exact (bank_52).mpr ‹_›)
  | (exact bank_52 (by assumption))
  | (simpa using bank_52 ‹_›)
  | (exact bank_53 ‹_›)
  | (exact (bank_53).mp ‹_›)
  | (exact (bank_53).mpr ‹_›)
  | (exact bank_53 (by assumption))
  | (simpa using bank_53 ‹_›)
  | (exact bank_54 ‹_›)
  | (exact (bank_54).mp ‹_›)
  | (exact (bank_54).mpr ‹_›)
  | (exact bank_54 (by assumption))
  | (simpa using bank_54 ‹_›)
  | (exact bank_55 ‹_›)
  | (exact (bank_55).mp ‹_›)
  | (exact (bank_55).mpr ‹_›)
  | (exact bank_55 (by assumption))
  | (simpa using bank_55 ‹_›)
  | (exact bank_56 ‹_›)
  | (exact (bank_56).mp ‹_›)
  | (exact (bank_56).mpr ‹_›)
  | (exact bank_56 (by assumption))
  | (simpa using bank_56 ‹_›)
  | (exact bank_57 ‹_›)
  | (exact (bank_57).mp ‹_›)
  | (exact (bank_57).mpr ‹_›)
  | (exact bank_57 (by assumption))
  | (simpa using bank_57 ‹_›)
  | (exact bank_58 ‹_›)
  | (exact (bank_58).mp ‹_›)
  | (exact (bank_58).mpr ‹_›)
  | (exact bank_58 (by assumption))
  | (simpa using bank_58 ‹_›)
  | (exact bank_59 ‹_›)
  | (exact (bank_59).mp ‹_›)
  | (exact (bank_59).mpr ‹_›)
  | (exact bank_59 (by assumption))
  | (simpa using bank_59 ‹_›)
  | (exact bank_60 ‹_›)
  | (exact (bank_60).mp ‹_›)
  | (exact (bank_60).mpr ‹_›)
  | (exact bank_60 (by assumption))
  | (simpa using bank_60 ‹_›)
  | (exact bank_61 ‹_›)
  | (exact (bank_61).mp ‹_›)
  | (exact (bank_61).mpr ‹_›)
  | (exact bank_61 (by assumption))
  | (simpa using bank_61 ‹_›)
  | (exact bank_62 ‹_›)
  | (exact (bank_62).mp ‹_›)
  | (exact (bank_62).mpr ‹_›)
  | (exact bank_62 (by assumption))
  | (simpa using bank_62 ‹_›)
  | (exact bank_63 ‹_›)
  | (exact (bank_63).mp ‹_›)
  | (exact (bank_63).mpr ‹_›)
  | (exact bank_63 (by assumption))
  | (simpa using bank_63 ‹_›)
  | (exact bank_64 ‹_›)
  | (exact (bank_64).mp ‹_›)
  | (exact (bank_64).mpr ‹_›)
  | (exact bank_64 (by assumption))
  | (simpa using bank_64 ‹_›)
  | (exact bank_65 ‹_›)
  | (exact (bank_65).mp ‹_›)
  | (exact (bank_65).mpr ‹_›)
  | (exact bank_65 (by assumption))
  | (simpa using bank_65 ‹_›)
  | (exact bank_66 ‹_›)
  | (exact (bank_66).mp ‹_›)
  | (exact (bank_66).mpr ‹_›)
  | (exact bank_66 (by assumption))
  | (simpa using bank_66 ‹_›)
  | (exact bank_67 ‹_›)
  | (exact (bank_67).mp ‹_›)
  | (exact (bank_67).mpr ‹_›)
  | (exact bank_67 (by assumption))
  | (simpa using bank_67 ‹_›)
  | (exact bank_68 ‹_›)
  | (exact (bank_68).mp ‹_›)
  | (exact (bank_68).mpr ‹_›)
  | (exact bank_68 (by assumption))
  | (simpa using bank_68 ‹_›)
  | (exact bank_69 ‹_›)
  | (exact (bank_69).mp ‹_›)
  | (exact (bank_69).mpr ‹_›)
  | (exact bank_69 (by assumption))
  | (simpa using bank_69 ‹_›)
  | (exact bank_70 ‹_›)
  | (exact (bank_70).mp ‹_›)
  | (exact (bank_70).mpr ‹_›)
  | (exact bank_70 (by assumption))
  | (simpa using bank_70 ‹_›)
  | (exact bank_71 ‹_›)
  | (exact (bank_71).mp ‹_›)
  | (exact (bank_71).mpr ‹_›)
  | (exact bank_71 (by assumption))
  | (simpa using bank_71 ‹_›)
  | (exact bank_72 ‹_›)
  | (exact (bank_72).mp ‹_›)
  | (exact (bank_72).mpr ‹_›)
  | (exact bank_72 (by assumption))
  | (simpa using bank_72 ‹_›)
  | (exact bank_73 ‹_›)
  | (exact (bank_73).mp ‹_›)
  | (exact (bank_73).mpr ‹_›)
  | (exact bank_73 (by assumption))
  | (simpa using bank_73 ‹_›)
  | (exact bank_74 ‹_›)
  | (exact (bank_74).mp ‹_›)
  | (exact (bank_74).mpr ‹_›)
  | (exact bank_74 (by assumption))
  | (simpa using bank_74 ‹_›)
  | (exact bank_75 ‹_›)
  | (exact (bank_75).mp ‹_›)
  | (exact (bank_75).mpr ‹_›)
  | (exact bank_75 (by assumption))
  | (simpa using bank_75 ‹_›)
  | (exact bank_76 ‹_›)
  | (exact (bank_76).mp ‹_›)
  | (exact (bank_76).mpr ‹_›)
  | (exact bank_76 (by assumption))
  | (simpa using bank_76 ‹_›)
  | (exact bank_77 ‹_›)
  | (exact (bank_77).mp ‹_›)
  | (exact (bank_77).mpr ‹_›)
  | (exact bank_77 (by assumption))
  | (simpa using bank_77 ‹_›)
  | (exact bank_78 ‹_›)
  | (exact (bank_78).mp ‹_›)
  | (exact (bank_78).mpr ‹_›)
  | (exact bank_78 (by assumption))
  | (simpa using bank_78 ‹_›)
  | (exact bank_79 ‹_›)
  | (exact (bank_79).mp ‹_›)
  | (exact (bank_79).mpr ‹_›)
  | (exact bank_79 (by assumption))
  | (simpa using bank_79 ‹_›)
  | (linarith [bank_60, bank_61, bank_62, bank_63, bank_64, bank_65, bank_66, bank_67, bank_68, bank_69, bank_70, bank_71, bank_72, bank_73, bank_74, bank_75, bank_76, bank_77, bank_78, bank_79])

#print axioms compose_landau_oscillation_T
