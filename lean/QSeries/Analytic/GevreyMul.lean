module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Gevrey-1 remainder bounds: coefficient bounds and products with `e^{βt}`

* `gevrey_coeff_le`: if `‖v − Σ_{k<K} aₖtᵏ‖ ≤ A·K!·(B‖t‖)ᴷ` for all `K` at points `t` of every
  small modulus `r ∈ (0, r₀]`, then `‖aₖ‖ ≤ 2A·k!·Bᵏ`;
* `gevreyExpMul β a k = Σ_{m≤k} β^{k−m}/(k−m)!·aₘ`, the Cauchy product of `e^{βt}` and `Σ aₖtᵏ`;
* `gevrey_exp_mul`: at a point `t`, a Gevrey-1 bound for `f` with coefficients `aₖ`
  (`‖aₖ‖ ≤ A₀·k!·Bᵏ`) gives `‖e^{βt}f − Σ_{k<K} dₖtᵏ‖ ≤ e^{‖β‖‖t‖}(A + A₀)·K!·(2max(B, ‖β‖)‖t‖)ᴷ`
  with `dₖ = gevreyExpMul β a k`.
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Finset
open scoped Nat

/-- **Coefficient bound from a Gevrey-1 remainder bound** at points of every small modulus. -/
theorem gevrey_coeff_le {a : ℕ → ℂ} {A B r₀ : ℝ} (hA : 0 ≤ A) (hB : 0 < B) (hr₀ : 0 < r₀)
    (h : ∀ r : ℝ, 0 < r → r ≤ r₀ → ∃ t v : ℂ, ‖t‖ = r ∧ ∀ K : ℕ,
      ‖v - ∑ k ∈ range K, a k * t ^ k‖ ≤ A * K ! * (B * ‖t‖) ^ K) (k : ℕ) :
    ‖a k‖ ≤ 2 * A * k ! * B ^ k := by
  set r := min r₀ (1 / ((k + 1) * B)) with hr
  have hr0 : 0 < r := lt_min hr₀ (by positivity)
  have hrB : (k + 1 : ℝ) * B * r ≤ 1 := by
    have h1 : r ≤ 1 / ((k + 1) * B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  obtain ⟨t, v, ht, hv⟩ := h r hr0 (min_le_left _ _)
  have e : a k * t ^ k =
      (v - ∑ j ∈ range k, a j * t ^ j) - (v - ∑ j ∈ range (k + 1), a j * t ^ j) := by
    rw [sum_range_succ]; ring
  have h1 := hv k
  have h2 := hv (k + 1)
  have hn : ‖a k‖ * r ^ k ≤ A * k ! * (B * r) ^ k + A * (k + 1)! * (B * r) ^ (k + 1) := by
    rw [← ht, ← norm_pow, ← norm_mul, e]
    exact (norm_sub_le _ _).trans (add_le_add h1 h2)
  have hfac : ((k + 1)! : ℝ) = (k + 1) * k ! := by push_cast [Nat.factorial_succ]; ring
  have hrk : 0 < r ^ k := pow_pos hr0 k
  have : ‖a k‖ * r ^ k ≤ (2 * A * k ! * B ^ k) * r ^ k := by
    refine hn.trans ?_
    rw [hfac, mul_pow, pow_succ, mul_pow]
    have hk : (0 : ℝ) ≤ A * k ! * B ^ k * r ^ k := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hrB hk]
  exact le_of_mul_le_mul_right this hrk

/-- The Cauchy product `dₖ = Σ_{m≤k} β^{k−m}/(k−m)!·aₘ` of `e^{βt}` with `Σ aₖtᵏ`. -/
noncomputable def gevreyExpMul (β : ℂ) (a : ℕ → ℂ) (k : ℕ) : ℂ :=
  ∑ m ∈ range (k + 1), β ^ (k - m) / ((k - m)! : ℂ) * a m

lemma gevreyExpMul_sum (β t : ℂ) (a : ℕ → ℂ) (K : ℕ) :
    ∑ k ∈ range K, gevreyExpMul β a k * t ^ k =
      ∑ m ∈ range K, a m * t ^ m * ∑ j ∈ range (K - m), (β * t) ^ j / (j ! : ℂ) := by
  have h := sum_Ico_Ico_comm 0 K
    (fun m k ↦ β ^ (k - m) / ((k - m)! : ℂ) * a m * t ^ k)
  simp only [Nat.Ico_zero_eq_range] at h
  simp only [gevreyExpMul, sum_mul]
  rw [← h]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [sum_Ico_eq_sum_range, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [show m + j - m = j by omega, pow_add, mul_pow]
  ring

/-- **Gevrey-1 bound for `e^{βt}·f`** at a point `t`. -/
theorem gevrey_exp_mul {β t f : ℂ} {a : ℕ → ℂ} {A A₀ B : ℝ} (hA : 0 ≤ A) (hA₀ : 0 ≤ A₀)
    (hB : 0 ≤ B) (hf : ∀ K : ℕ, ‖f - ∑ k ∈ range K, a k * t ^ k‖ ≤ A * K ! * (B * ‖t‖) ^ K)
    (ha : ∀ k, ‖a k‖ ≤ A₀ * k ! * B ^ k) (K : ℕ) :
    ‖cexp (β * t) * f - ∑ k ∈ range K, gevreyExpMul β a k * t ^ k‖ ≤
      Real.exp (‖β‖ * ‖t‖) * (A + A₀) * K ! * (2 * max B ‖β‖ * ‖t‖) ^ K := by
  set M := max B ‖β‖
  set T := ‖t‖
  have hT : 0 ≤ T := norm_nonneg _
  have hM : 0 ≤ M := le_max_of_le_left hB
  have hBM : B ≤ M := le_max_left _ _
  have hβM : ‖β‖ ≤ M := le_max_right _ _
  set X := Real.exp (‖β‖ * T)
  have hX : 0 ≤ X := (Real.exp_pos _).le
  rw [gevreyExpMul_sum]
  have e : cexp (β * t) * f -
      ∑ m ∈ range K, a m * t ^ m * ∑ j ∈ range (K - m), (β * t) ^ j / (j ! : ℂ) =
      cexp (β * t) * (f - ∑ m ∈ range K, a m * t ^ m) + ∑ m ∈ range K, a m * t ^ m *
        (cexp (β * t) - ∑ j ∈ range (K - m), (β * t) ^ j / (j ! : ℂ)) := by
    simp only [mul_sub, sum_sub_distrib, mul_sum]; ring
  rw [e]
  have hE : ‖cexp (β * t)‖ ≤ X := by
    refine (norm_exp_le_exp_norm _).trans (le_of_eq ?_); rw [norm_mul]
  have h1 : ‖cexp (β * t) * (f - ∑ m ∈ range K, a m * t ^ m)‖ ≤ X * (A * K ! * (M * T) ^ K) := by
    rw [norm_mul]
    exact mul_le_mul hE ((hf K).trans (by gcongr)) (norm_nonneg _) hX
  have hterm : ∀ m ∈ range K, ‖a m * t ^ m *
      (cexp (β * t) - ∑ j ∈ range (K - m), (β * t) ^ j / (j ! : ℂ))‖ ≤
      X * (A₀ * K ! * (M * T) ^ K) := fun m hm ↦ by
    have hm : m < K := mem_range.1 hm
    have hr := Complex.norm_exp_sub_sum_le_norm_mul_exp (β * t) (K - m)
    rw [norm_mul, norm_mul, norm_pow]
    have hβt : ‖β * t‖ = ‖β‖ * T := norm_mul _ _
    rw [hβt] at hr
    have hmf : (m ! : ℝ) ≤ K ! := by exact_mod_cast Nat.factorial_le hm.le
    calc ‖a m‖ * T ^ m * ‖cexp (β * t) - ∑ j ∈ range (K - m), (β * t) ^ j / (j ! : ℂ)‖
        ≤ (A₀ * m ! * B ^ m) * T ^ m * ((‖β‖ * T) ^ (K - m) * X) := by gcongr; exact ha m
      _ ≤ (A₀ * K ! * M ^ m) * T ^ m * ((M * T) ^ (K - m) * X) := by gcongr
      _ = X * (A₀ * K ! * (M * T) ^ K) := by
          rw [mul_pow, mul_pow]
          have h1 : M ^ m * M ^ (K - m) = M ^ K := by rw [← pow_add]; congr 1; omega
          have h2 : T ^ m * T ^ (K - m) = T ^ K := by rw [← pow_add]; congr 1; omega
          linear_combination (X * A₀ * K !) * (T ^ m * T ^ (K - m) * h1 + M ^ K * h2)
  have h2 := norm_sum_le_of_le (range K) hterm
  rw [sum_const, card_range, nsmul_eq_mul] at h2
  have hK : (K : ℝ) ≤ 2 ^ K := by exact_mod_cast (Nat.lt_two_pow_self).le
  calc _ ≤ X * (A * K ! * (M * T) ^ K) + K * (X * (A₀ * K ! * (M * T) ^ K)) :=
        (norm_add_le _ _).trans (add_le_add h1 h2)
    _ ≤ X * (A * K ! * (M * T) ^ K) * 2 ^ K + 2 ^ K * (X * (A₀ * K ! * (M * T) ^ K)) := by
        have h0 : 0 ≤ X * (A * K ! * (M * T) ^ K) := by positivity
        have h0' : 0 ≤ X * (A₀ * K ! * (M * T) ^ K) := by positivity
        have h1K : (1 : ℝ) ≤ 2 ^ K := one_le_pow₀ (by norm_num)
        exact add_le_add (le_mul_of_one_le_right h0 h1K) (mul_le_mul_of_nonneg_right hK h0')
    _ = X * (A + A₀) * K ! * (2 * M * T) ^ K := by rw [mul_pow, mul_pow, mul_pow]; ring

end QSeries.Analytic
