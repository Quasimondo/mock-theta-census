module

public import MockTheta.N77XCor6
public import QSeries.Analytic.AltConvexGauss
import Mathlib.Tactic

/-!
# `F₁(k, ℓ; ρ)` and `F₃(k, ℓ; ρ)` for real `ρ` as Hecke-type double sums

For `0 < ρ < 1` and `1 ≤ ℓ ≤ k`, Bailey's lemma (`n77_xx_F1_hecke`, `n77_xx_F3_hecke`) gives
`F₁(k, ℓ; ρ) = Σ_r t₁(r)`, `t₁(r) = (−1)^r ρ^{A(r)}(1 − ρ^{2r+1})I(r)` with
`A(r) = r(r+1)/2 + (k + 1)r² + kr`, `I(r) = Σ_{|ν|≤r}(−1)^ν ρ^{−e(ν)}`, and
`F₃(k, ℓ; ρ) = Σ_r t₃(r)`, `t₃(r) = (−1)^{r+1}ρ^{A₃(r+1)}(1 + ρ^{r+1})Σ_{i≤r}(−1)^i h(i)` with
`A₃(n) = n(n−1)/2 + (k + 1)n²`, `h(i) = ρ^{−e(−1−i)} − ρ^{−e(i)}` (the terms `ν` and `−1 − ν`
of `Ico (−n) n` paired); here `e(i) = E₊(i)`, `e(−i) = E₋(i)` with
`E₊(i) = (2k + 1)C(i, 2) + (2k + 1 − ℓ)i`, `E₋(i) = (2k + 1)C(i, 2) + ℓi`
(`n77_v7_F1_real`, `n77_v7_F3_real`).
-/

@[expose] public section

open Complex Filter Topology Finset MockTheta.N60 MockTheta.N65 MockTheta.N73
open scoped Real QTheory

noncomputable section

namespace MockTheta.N77

/-! ## Exponents -/

/-- `E₊(i) = e(i) = ((2k + 1)i² + (2(k − ℓ) + 1)i)/2`. -/
def n77_v7_Ep (k ℓ i : ℕ) : ℕ := (2 * k + 1) * i.choose 2 + (2 * k + 1 - ℓ) * i

/-- `E₋(i) = e(−i) = ((2k + 1)i² − (2(k − ℓ) + 1)i)/2`. -/
def n77_v7_Em (k ℓ i : ℕ) : ℕ := (2 * k + 1) * i.choose 2 + ℓ * i

/-- `A(r) = r(r + 1)/2 + (k + 1)r² + kr`. -/
def n77_v7_A (k r : ℕ) : ℕ := (r + 1).choose 2 + ((k + 1) * r ^ 2 + k * r)

/-- `A₃(n) = n(n − 1)/2 + (k + 1)n²`. -/
def n77_v7_A3 (k n : ℕ) : ℕ := n.choose 2 + (k + 1) * n ^ 2

lemma n77_v7_sq (i : ℕ) : 2 * i.choose 2 + i = i ^ 2 := by
  induction i with
  | zero => simp
  | succ i ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith

lemma n77_v7_choose_succ (i : ℕ) : (i + 1).choose 2 = i.choose 2 + i := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring

lemma n77_v7_Ep_succ (k ℓ i : ℕ) :
    n77_v7_Ep k ℓ (i + 1) = n77_v7_Ep k ℓ i + ((2 * k + 1) * i + (2 * k + 1 - ℓ)) := by
  simp only [n77_v7_Ep, n77_v7_choose_succ]; ring

lemma n77_v7_Em_succ (k ℓ i : ℕ) :
    n77_v7_Em k ℓ (i + 1) = n77_v7_Em k ℓ i + ((2 * k + 1) * i + ℓ) := by
  simp only [n77_v7_Em, n77_v7_choose_succ]; ring

lemma n77_v7_eν_pos {k ℓ : ℕ} (hℓ : ℓ ≤ k) (i : ℕ) :
    V105.eν k ℓ (i : ℤ) = (n77_v7_Ep k ℓ i : ℤ) := by
  have h2 := V105.two_eν k ℓ (i : ℤ)
  have hs : (2 * (i.choose 2 : ℤ) + i) = (i : ℤ) ^ 2 := by exact_mod_cast n77_v7_sq i
  have hl : ((2 * k + 1 - ℓ : ℕ) : ℤ) = 2 * k + 1 - ℓ := by
    push_cast [show ℓ ≤ 2 * k + 1 by omega]; ring
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [h2, n77_v7_Ep]; push_cast; rw [hl]
  linear_combination (-(2 * (k : ℤ) + 1)) * hs

lemma n77_v7_eν_neg (k ℓ : ℕ) (i : ℕ) :
    V105.eν k ℓ (-(i : ℤ)) = (n77_v7_Em k ℓ i : ℤ) := by
  have h2 := V105.two_eν k ℓ (-(i : ℤ))
  have hs : (2 * (i.choose 2 : ℤ) + i) = (i : ℤ) ^ 2 := by exact_mod_cast n77_v7_sq i
  refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
  rw [h2, n77_v7_Em]; push_cast
  linear_combination (-(2 * (k : ℤ) + 1)) * hs

/-- `A(r) = E₊(r) + r² + ℓr`. -/
lemma n77_v7_A_Ep {k ℓ : ℕ} (hℓ : ℓ ≤ k) (r : ℕ) :
    n77_v7_A k r = n77_v7_Ep k ℓ r + (r ^ 2 + ℓ * r) := by
  have hs := n77_v7_sq r
  zify [show ℓ ≤ 2 * k + 1 by omega] at hs ⊢
  simp only [n77_v7_A, n77_v7_Ep, n77_v7_choose_succ]
  push_cast [show ℓ ≤ 2 * k + 1 by omega]
  linear_combination (-(k : ℤ)) * hs

/-- `A(r) = E₋(r) + r² + (2k + 1 − ℓ)r`. -/
lemma n77_v7_A_Em {k ℓ : ℕ} (hℓ : ℓ ≤ k) (r : ℕ) :
    n77_v7_A k r = n77_v7_Em k ℓ r + (r ^ 2 + (2 * k + 1 - ℓ) * r) := by
  have hs := n77_v7_sq r
  zify [show ℓ ≤ 2 * k + 1 by omega] at hs ⊢
  simp only [n77_v7_A, n77_v7_Em, n77_v7_choose_succ]
  push_cast [show ℓ ≤ 2 * k + 1 by omega]
  linear_combination (-(k : ℤ)) * hs

/-- `A₃(n) = E₋(n) + n² + (k − ℓ)n`. -/
lemma n77_v7_A3_Em {k ℓ : ℕ} (hℓ : ℓ ≤ k) (n : ℕ) :
    n77_v7_A3 k n = n77_v7_Em k ℓ n + (n ^ 2 + (k - ℓ) * n) := by
  have hs := n77_v7_sq n
  zify [hℓ] at hs ⊢
  simp only [n77_v7_A3, n77_v7_Em]
  push_cast [hℓ]
  linear_combination (-(k : ℤ)) * hs

/-- `E₋(i + 1) = E₊(i) + ℓ(2i + 1)`. -/
lemma n77_v7_Em_succ_Ep {k ℓ : ℕ} (hℓ : ℓ ≤ k) (i : ℕ) :
    n77_v7_Em k ℓ (i + 1) = n77_v7_Ep k ℓ i + ℓ * (2 * i + 1) := by
  rw [n77_v7_Em_succ]
  simp only [n77_v7_Em, n77_v7_Ep]
  zify [show ℓ ≤ 2 * k + 1 by omega]
  ring

/-! ## Splitting the inner sums -/

lemma n77_v7_Icc {M : Type*} [AddCommGroup M] (f : ℤ → M) (r : ℕ) :
    ∑ ν ∈ Icc (-(r : ℤ)) r, f ν =
      ∑ i ∈ range (r + 1), f i + ∑ i ∈ range (r + 1), f (-(i : ℤ)) - f 0 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hs : Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
        insert ((r + 1 : ℕ) : ℤ) (insert (-((r + 1 : ℕ) : ℤ)) (Icc (-(r : ℤ)) r)) := by
      ext x; simp only [mem_Icc, mem_insert]; push_cast; omega
    have hn1 : ((r + 1 : ℕ) : ℤ) ∉ insert (-((r + 1 : ℕ) : ℤ)) (Icc (-(r : ℤ)) r) := by
      simp only [mem_insert, mem_Icc]; push_cast; omega
    have hn2 : (-((r + 1 : ℕ) : ℤ)) ∉ Icc (-(r : ℤ)) r := by
      simp only [mem_Icc]; push_cast; omega
    rw [hs, sum_insert hn1, sum_insert hn2, ih, sum_range_succ _ (r + 1),
      sum_range_succ (fun i : ℕ ↦ f (-(i : ℤ))) (r + 1)]
    abel

lemma n77_v7_Ico {M : Type*} [AddCommGroup M] (f : ℤ → M) (n : ℕ) :
    ∑ ν ∈ Ico (-(n : ℤ)) n, f ν = ∑ i ∈ range n, (f i + f (-1 - (i : ℤ))) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : Ico (-((n + 1 : ℕ) : ℤ)) ((n + 1 : ℕ) : ℤ) =
        insert (n : ℤ) (insert (-1 - (n : ℤ)) (Ico (-(n : ℤ)) n)) := by
      ext x; simp only [mem_Ico, mem_insert]; push_cast; omega
    have hn1 : (n : ℤ) ∉ insert (-1 - (n : ℤ)) (Ico (-(n : ℤ)) n) := by
      simp only [mem_insert, mem_Ico]; omega
    have hn2 : (-1 - (n : ℤ)) ∉ Ico (-(n : ℤ)) n := by
      simp only [mem_Ico]; omega
    rw [hs, sum_insert hn1, sum_insert hn2, ih, sum_range_succ]
    abel

/-! ## The real forms -/

/-- `I(r) = Σ_{|ν|≤r}(−1)^ν ρ^{−e(ν)}`, split at `ν = 0`. -/
def n77_v7_I1 (k ℓ : ℕ) (ρ : ℝ) (r : ℕ) : ℝ :=
  ∑ i ∈ range (r + 1), (-1) ^ i * ρ⁻¹ ^ n77_v7_Ep k ℓ i +
    ∑ i ∈ range (r + 1), (-1) ^ i * ρ⁻¹ ^ n77_v7_Em k ℓ i - 1

/-- The `r`-th term `(−1)^r ρ^{A(r)}(1 − ρ^{2r+1})I(r)` of `F₁(k, ℓ; ρ)`. -/
def n77_v7_t1 (k ℓ : ℕ) (ρ : ℝ) (r : ℕ) : ℝ :=
  (-1) ^ r * ρ ^ n77_v7_A k r * (1 - ρ ^ (2 * r + 1)) * n77_v7_I1 k ℓ ρ r

/-- `h(i) = ρ^{−E₋(i+1)} − ρ^{−E₊(i)}`. -/
def n77_v7_h (k ℓ : ℕ) (ρ : ℝ) (i : ℕ) : ℝ :=
  ρ⁻¹ ^ n77_v7_Em k ℓ (i + 1) - ρ⁻¹ ^ n77_v7_Ep k ℓ i

/-- The `r`-th term `(−1)^{r+1}ρ^{A₃(r+1)}(1 + ρ^{r+1})Σ_{i≤r}(−1)^i h(i)` of `F₃(k, ℓ; ρ)`. -/
def n77_v7_t3 (k ℓ : ℕ) (ρ : ℝ) (r : ℕ) : ℝ :=
  (-1) ^ (r + 1) * ρ ^ n77_v7_A3 k (r + 1) * (1 + ρ ^ (r + 1)) *
    ∑ i ∈ range (r + 1), (-1) ^ i * n77_v7_h k ℓ ρ i

lemma n77_v7_neg_one_zpow_nat (i : ℕ) : (-1 : ℂ) ^ (i : ℤ) = (-1) ^ i := zpow_natCast _ _

lemma n77_v7_neg_one_zpow_neg (i : ℕ) : (-1 : ℂ) ^ (-(i : ℤ)) = (-1) ^ i := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, inv_neg, inv_one]

lemma n77_v7_neg_one_zpow_neg1 (i : ℕ) : (-1 : ℂ) ^ (-1 - (i : ℤ)) = -(-1) ^ i := by
  rw [show -1 - (i : ℤ) = -((i + 1 : ℕ) : ℤ) by push_cast; ring, n77_v7_neg_one_zpow_neg,
    pow_succ]; ring

lemma n77_v7_zpow_neg (ρ : ℝ) (e : ℕ) : (ρ : ℂ) ^ (-(e : ℤ)) = ((ρ⁻¹ ^ e : ℝ) : ℂ) := by
  rw [zpow_neg, zpow_natCast]; push_cast; rw [inv_pow]

/-- The inner sum of `α_r` at `q = ρ` is `I(r)`. -/
lemma n77_v7_inner1 {k ℓ : ℕ} (hℓ : ℓ ≤ k) (ρ : ℝ) (r : ℕ) :
    ∑ ν ∈ Icc (-(r : ℤ)) r, (-1 : ℂ) ^ ν * (ρ : ℂ) ^ (-V105.eν k ℓ ν) =
      ((n77_v7_I1 k ℓ ρ r : ℝ) : ℂ) := by
  rw [n77_v7_Icc]
  have h0 : V105.eν k ℓ 0 = 0 := by
    have := n77_v7_eν_pos hℓ 0; simpa [n77_v7_Ep] using this
  simp only [n77_v7_I1, n77_v7_neg_one_zpow_nat, n77_v7_neg_one_zpow_neg, n77_v7_eν_pos hℓ,
    n77_v7_eν_neg, n77_v7_zpow_neg, h0, neg_zero, zpow_zero, mul_one]
  push_cast; ring

/-- The inner sum of `α₁_n` at `q = ρ` is `−Σ_{i<n}(−1)^i h(i)`. -/
lemma n77_v7_inner3 {k ℓ : ℕ} (hℓ : ℓ ≤ k) (ρ : ℝ) (n : ℕ) :
    ∑ ν ∈ Ico (-(n : ℤ)) n, (-1 : ℂ) ^ ν * (ρ : ℂ) ^ (-V105.eν k ℓ ν) =
      -((∑ i ∈ range n, (-1) ^ i * n77_v7_h k ℓ ρ i : ℝ) : ℂ) := by
  rw [n77_v7_Ico]
  have he : ∀ i : ℕ, -1 - (i : ℤ) = -((i + 1 : ℕ) : ℤ) := fun i ↦ by push_cast; ring
  simp only [he, n77_v7_neg_one_zpow_nat, n77_v7_neg_one_zpow_neg, n77_v7_eν_pos hℓ,
    n77_v7_eν_neg, n77_v7_zpow_neg, n77_v7_h]
  push_cast
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [pow_succ]; ring

lemma n77_v7_q_ne {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) (j : ℕ) (hj : 0 < j) :
    (1 : ℂ) - (ρ : ℂ) ^ j ≠ 0 := by
  intro h
  have : (ρ : ℂ) ^ j = 1 := by linear_combination -h
  have h' : ρ ^ j = 1 := by exact_mod_cast this
  exact (pow_lt_one₀ h0.le h1 hj.ne').ne h'

/-- **`F₁(k, ℓ; ρ)` as a Hecke-type double sum.** -/
theorem n77_v7_F1_real {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ < 1) :
    n77_xx_F1 k ℓ (ρ : ℂ) = ((∑' r, n77_v7_t1 k ℓ ρ r : ℝ) : ℂ) := by
  have hq0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hq : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact hρ
  rw [n77_xx_F1, (n77_xx_F1_hecke k ℓ h1 h2 hq0 hq).tsum_eq, ← tsum_mul_left,
    Complex.ofReal_tsum]
  refine tsum_congr fun r ↦ ?_
  have hne := n77_v7_q_ne h0 hρ 1 one_pos
  rw [pow_one] at hne
  rw [N75.n75_l_alpha, n77_v7_inner1 h2, n77_v7_t1, n77_v7_A]
  push_cast
  field_simp
  ring

/-- **`F₃(k, ℓ; ρ)` as a Hecke-type double sum.** -/
theorem n77_v7_F3_real {k ℓ : ℕ} (h1 : 1 ≤ ℓ) (h2 : ℓ ≤ k) {ρ : ℝ} (h0 : 0 < ρ) (hρ : ρ < 1) :
    n77_xx_F3 k ℓ (ρ : ℂ) = ((∑' r, n77_v7_t3 k ℓ ρ r : ℝ) : ℂ) := by
  have hq0 : (ρ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  have hq : ‖(ρ : ℂ)‖ < 1 := by rw [Complex.norm_real, Real.norm_of_nonneg h0.le]; exact hρ
  rw [n77_xx_F3, (n77_xx_F3_hecke k ℓ h1 h2 hq0 hq).tsum_eq, Complex.ofReal_tsum]
  refine tsum_congr fun r ↦ ?_
  have hne := n77_v7_q_ne h0 hρ (r + 1) (Nat.succ_pos r)
  have hexp : (r + 2).choose 2 + ((k + 1) * (r + 1) ^ 2 - (r + 1)) = n77_v7_A3 k (r + 1) := by
    have hm : r + 1 ≤ (k + 1) * (r + 1) ^ 2 := by nlinarith
    rw [n77_v7_A3, show r + 2 = (r + 1) + 1 by ring, n77_v7_choose_succ]
    omega
  have h2n : (1 : ℂ) - (ρ : ℂ) ^ (2 * (r + 1)) =
      (1 - (ρ : ℂ) ^ (r + 1)) * (1 + (ρ : ℂ) ^ (r + 1)) := by
    rw [mul_comm 2, pow_mul]; ring
  rw [N75.n75_l_alpha1, n77_v7_inner3 h2, n77_v7_t3, ← hexp, pow_add, h2n]
  push_cast
  field_simp
  ring

end MockTheta.N77
