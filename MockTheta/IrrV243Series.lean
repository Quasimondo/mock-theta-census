module

public import MockTheta.IrrMaassDefs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

/-!
# v243 Theorem 262, Step 1 for `f` and `ω`: the series `F_c(z; Q)`

`Fs Q c z = F_c(z; Q) = Σ_{n ≥ 0} zⁿ/(c; Q)_n` over `ℝ` or `ℂ` (any `RCLike` field). For
`‖Q‖, ‖β‖, ‖τ‖ ≤ 1/2`, the one-step equation `(1 − β)(1 − τ) F_β(τ) = (1 − β) + βτ F_{βQ}(τQ)`
(from `F_β(τ) = 1 + τ F_{βQ}(τ)/(1 − β)` and `(1 − β) F_β(τ) = F_{βQ}(τ) − β F_{βQ}(τQ)`),
iterated, gives the Rogers–Fine identity with `α = 0`:
`F_β(τ; Q) = Σ_n βⁿ τⁿ Q^{n(n−1)}/((β; Q)_n (τ; Q)_{n+1})` (`fs243_rogers_fine`).

For real `|q| ≤ 1/2` this gives Ramanujan's third-order
`f(q) = Σ q^{n²}/(−q; q)_n² = 2 − F_{−q}(−q; q)` (the terms `s_n` of the Rogers–Fine side and
`t_n` of `f` satisfy `s_n + t_n = d_n − d_{n+1}` with `d_n = t_n (1 + qⁿ)`, `d_0 = 2`) and
`(1 − q) ω(q) = F_{q³}(q; q²)` for `ω(q) = Σ q^{2n²+2n}/(q; q²)_{n+1}²`.
-/

@[expose] public section

open Finset Filter Topology

namespace MockTheta.V243

open MockTheta.V239

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `F_c(z; Q) = Σ_{n ≥ 0} zⁿ/(c; Q)_n`. -/
noncomputable def Fs (Q c z : 𝕜) : 𝕜 := ∑' n : ℕ, z ^ n / apoch c Q 0 n

/-- Ramanujan's third-order `f(q) = Σ q^{n²}/(−q; q)_n²`. -/
noncomputable def mtf (q : ℝ) : ℝ := ∑' n : ℕ, q ^ (n ^ 2) / apoch (-q) q 0 n ^ 2

/-- Ramanujan's third-order `ω(q) = Σ q^{2n²+2n}/(q; q²)_{n+1}²`. -/
noncomputable def mtω (q : ℝ) : ℝ :=
  ∑' n : ℕ, q ^ (2 * n ^ 2 + 2 * n) / apoch q (q ^ 2) 0 (n + 1) ^ 2

lemma fs243_apoch_succ (c Q : 𝕜) (k n : ℕ) :
    apoch c Q k (n + 1) = apoch c Q k n * (1 - c * Q ^ (k + n)) := by
  rw [apoch, apoch, prod_range_succ]

lemma fs243_apoch_shift (c Q : 𝕜) (n : ℕ) :
    apoch c Q 0 (n + 1) = (1 - c) * apoch (c * Q) Q 0 n := by
  rw [apoch, apoch, prod_range_succ', mul_comm]
  simp only [zero_add, pow_zero, mul_one]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  ring

lemma fs243_factor {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k i : ℕ) :
    1 - (1 / 2 : ℝ) ^ (i + 1) ≤ ‖1 - c * Q ^ (k + i)‖ := by
  have h1 : ‖c * Q ^ (k + i)‖ ≤ (1 / 2 : ℝ) ^ (i + 1) := by
    rw [norm_mul, norm_pow]
    have : ‖Q‖ ^ (k + i) ≤ (1 / 2 : ℝ) ^ i :=
      calc ‖Q‖ ^ (k + i) ≤ (1 / 2 : ℝ) ^ (k + i) := pow_le_pow_left₀ (norm_nonneg _) hQ _
        _ ≤ (1 / 2) ^ i := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    calc ‖c‖ * ‖Q‖ ^ (k + i) ≤ (1 / 2) * (1 / 2) ^ i :=
          mul_le_mul hc this (by positivity) (by norm_num)
      _ = (1 / 2) ^ (i + 1) := by ring
  have := norm_sub_norm_le (1 : 𝕜) (c * Q ^ (k + i))
  rw [norm_one] at this
  linarith

/-- `‖(cQ^k; Q)_n‖ ≥ 1/4` for `‖c‖, ‖Q‖ ≤ 1/2`. -/
lemma fs243_norm_apoch_ge {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k n : ℕ) :
    1 / 4 ≤ ‖apoch c Q k n‖ := by
  have key : ∀ n, 1 / 4 + (1 / 2 : ℝ) ^ (n + 2) ≤ ‖apoch c Q k (n + 1)‖ := by
    intro n
    induction n with
    | zero =>
      rw [fs243_apoch_succ, norm_mul]
      have := fs243_factor hc hQ k 0
      simp only [apoch, range_zero, prod_empty, norm_one, one_mul, add_zero] at this ⊢
      norm_num at this ⊢; linarith
    | succ n ih =>
      rw [fs243_apoch_succ, norm_mul]
      have hf := fs243_factor hc hQ k (n + 1)
      have hy : (1 / 2 : ℝ) ^ (n + 2) ≤ 1 / 4 := by
        calc (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2) ^ 2 :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
          _ = 1 / 4 := by norm_num
      have hy0 : (0 : ℝ) ≤ (1 / 2) ^ (n + 2) := by positivity
      have e : (1 / 2 : ℝ) ^ (n + 1 + 2) = (1 / 2) ^ (n + 2) / 2 := by ring
      rw [e]
      have hf' : 1 - (1 / 2 : ℝ) ^ (n + 2) ≤ ‖1 - c * Q ^ (k + (n + 1))‖ := by
        simpa [show n + 1 + 1 = n + 2 by omega] using hf
      have h0 : 0 ≤ 1 - (1 / 2 : ℝ) ^ (n + 2) := by linarith
      calc 1 / 4 + (1 / 2 : ℝ) ^ (n + 2) / 2
          ≤ (1 / 4 + (1 / 2) ^ (n + 2)) * (1 - (1 / 2) ^ (n + 2)) := by nlinarith
        _ ≤ ‖apoch c Q k (n + 1)‖ * ‖1 - c * Q ^ (k + (n + 1))‖ :=
            mul_le_mul ih hf' h0 (norm_nonneg _)
  cases n with
  | zero => simp [apoch]; norm_num
  | succ n => have := key n; have : (0 : ℝ) ≤ (1 / 2) ^ (n + 2) := by positivity
              linarith

lemma fs243_apoch_ne {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k n : ℕ) :
    apoch c Q k n ≠ 0 := by
  intro h
  have := fs243_norm_apoch_ge hc hQ k n
  rw [h, norm_zero] at this
  norm_num at this

lemma fs243_one_sub_ne {c : 𝕜} (hc : ‖c‖ ≤ 1 / 2) : 1 - c ≠ 0 := by
  intro h
  have : c = 1 := by linear_combination -h
  rw [this, norm_one] at hc
  norm_num at hc

lemma fs243_norm_term_le {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) (n : ℕ) : ‖z ^ n / apoch c Q 0 n‖ ≤ 4 * (1 / 2) ^ n := by
  rw [norm_div, norm_pow]
  have h := fs243_norm_apoch_ge hc hQ 0 n
  rw [div_le_iff₀ (by linarith)]
  have h1 : ‖z‖ ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hz n
  have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  nlinarith

lemma fs243_summable {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) : Summable fun n : ℕ ↦ z ^ n / apoch c Q 0 n :=
  Summable.of_norm_bounded (summable_geometric_two.mul_left 4) (fs243_norm_term_le hc hQ hz)

lemma fs243_norm_Fs_le {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) : ‖Fs Q c z‖ ≤ 4 * 2 :=
  tsum_of_norm_bounded (hasSum_geometric_two.mul_left 4) (fs243_norm_term_le hc hQ hz)

lemma fs243_norm_mul_le {a Q : 𝕜} (ha : ‖a‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (N : ℕ) :
    ‖a * Q ^ N‖ ≤ 1 / 2 := by
  rw [norm_mul, norm_pow]
  have : ‖Q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  nlinarith [norm_nonneg a, norm_nonneg Q, pow_nonneg (norm_nonneg Q) N]

/-- The one-step equation `(1 − β)(1 − τ) F_β(τ) = (1 − β) + βτ F_{βQ}(τQ)`. -/
lemma fs243_step {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2) (hτ : ‖τ‖ ≤ 1 / 2) :
    (1 - β) * (1 - τ) * Fs Q β τ = (1 - β) + β * τ * Fs Q (β * Q) (τ * Q) := by
  have hβQ : ‖β * Q‖ ≤ 1 / 2 := by simpa using fs243_norm_mul_le hβ hQ 1
  have hτQ : ‖τ * Q‖ ≤ 1 / 2 := by simpa using fs243_norm_mul_le hτ hQ 1
  have h1β := fs243_one_sub_ne hβ
  have hsA := fs243_summable hβ hQ hτ
  have hsB := fs243_summable hβQ hQ hτ
  have hsC := fs243_summable hβQ hQ hτQ
  -- `(1 − β) F_β(τ) = (1 − β) + τ F_{βQ}(τ)`
  have f1 : (1 - β) * Fs Q β τ = (1 - β) + τ * Fs Q (β * Q) τ := by
    rw [Fs, hsA.tsum_eq_zero_add]
    have : ∀ n : ℕ, τ ^ (n + 1) / apoch β Q 0 (n + 1) =
        τ / (1 - β) * (τ ^ n / apoch (β * Q) Q 0 n) := by
      intro n
      have := fs243_apoch_ne hβQ hQ 0 n
      rw [fs243_apoch_shift]
      field_simp
      ring
    simp_rw [this, tsum_mul_left]
    rw [show τ ^ 0 / apoch β Q 0 0 = 1 by simp [apoch], Fs]
    field_simp
  -- `(1 − β) F_β(τ) = F_{βQ}(τ) − β F_{βQ}(τQ)`
  have f2 : (1 - β) * Fs Q β τ = Fs Q (β * Q) τ - β * Fs Q (β * Q) (τ * Q) := by
    have : ∀ n : ℕ, τ ^ n / apoch β Q 0 n =
        (τ ^ n / apoch (β * Q) Q 0 n - β * ((τ * Q) ^ n / apoch (β * Q) Q 0 n)) / (1 - β) := by
      intro n
      have hrel : apoch β Q 0 n * (1 - β * Q ^ n) = (1 - β) * apoch (β * Q) Q 0 n := by
        rw [← fs243_apoch_shift, fs243_apoch_succ, zero_add]
      have h0 := fs243_apoch_ne hβ hQ 0 n
      have h0' := fs243_apoch_ne hβQ hQ 0 n
      rw [mul_pow, div_eq_div_iff h0 h1β, ← sub_eq_zero]
      field_simp
      linear_combination (-(τ ^ n)) * hrel
    rw [Fs, tsum_congr this, tsum_div_const, hsB.tsum_sub (hsC.mul_left β), tsum_mul_left]
    rw [Fs, Fs]
    field_simp
  linear_combination f1 - τ * f2

/-- The Rogers–Fine term `βⁿ τⁿ Q^{n(n−1)}/((β; Q)_n (τ; Q)_{n+1})`. -/
noncomputable def fs243_T (Q β τ : 𝕜) (n : ℕ) : 𝕜 :=
  β ^ n * τ ^ n * Q ^ (n * (n - 1)) / (apoch β Q 0 n * apoch τ Q 0 (n + 1))

/-- The factor `β^N τ^N Q^{N(N−1)}/((β; Q)_N (τ; Q)_N)` in front of the `N`-th tail. -/
noncomputable def fs243_P (Q β τ : 𝕜) (N : ℕ) : 𝕜 :=
  β ^ N * τ ^ N * Q ^ (N * (N - 1)) / (apoch β Q 0 N * apoch τ Q 0 N)

/-- `F_β(τ) = Σ_{n < N} T_n + P_N F_{βQ^N}(τQ^N)`. -/
lemma fs243_iter {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2) (hτ : ‖τ‖ ≤ 1 / 2)
    (N : ℕ) : Fs Q β τ = ∑ n ∈ range N, fs243_T Q β τ n +
      fs243_P Q β τ N * Fs Q (β * Q ^ N) (τ * Q ^ N) := by
  induction N with
  | zero => simp [fs243_P, apoch]
  | succ N ih =>
    have hβN := fs243_norm_mul_le hβ hQ N
    have hτN := fs243_norm_mul_le hτ hQ N
    have hs := fs243_step hQ hβN hτN
    rw [show β * Q ^ N * Q = β * Q ^ (N + 1) by ring,
      show τ * Q ^ N * Q = τ * Q ^ (N + 1) by ring] at hs
    have h1 := fs243_one_sub_ne hβN
    have h2 := fs243_one_sub_ne hτN
    have hb := fs243_apoch_ne hβ hQ 0 N
    have ht := fs243_apoch_ne hτ hQ 0 N
    have hexp : (N + 1) * (N + 1 - 1) = N * (N - 1) + 2 * N := by
      cases N with
      | zero => rfl
      | succ N => simp only [Nat.add_sub_cancel]; ring
    have hF : Fs Q (β * Q ^ N) (τ * Q ^ N) = (1 - β * Q ^ N + β * Q ^ N * (τ * Q ^ N) *
        Fs Q (β * Q ^ (N + 1)) (τ * Q ^ (N + 1))) / ((1 - β * Q ^ N) * (1 - τ * Q ^ N)) := by
      rw [eq_div_iff (mul_ne_zero h1 h2), mul_comm, hs]
    rw [ih, sum_range_succ, add_assoc, hF]
    congr 1
    rw [fs243_T, fs243_P, fs243_P, fs243_apoch_succ β Q 0 N, fs243_apoch_succ τ Q 0 N, hexp,
      pow_add, zero_add]
    field_simp
    ring

lemma fs243_norm_num_le {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2)
    (hτ : ‖τ‖ ≤ 1 / 2) (n m : ℕ) : ‖β ^ n * τ ^ n * Q ^ m‖ ≤ (1 / 4) ^ n := by
  rw [norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  have h1 : ‖β‖ ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hβ n
  have h2 : ‖τ‖ ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hτ n
  have h3 : ‖Q‖ ^ m ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  have e : (1 / 4 : ℝ) ^ n = (1 / 2) ^ n * (1 / 2) ^ n := by rw [← mul_pow]; norm_num
  rw [e]
  calc ‖β‖ ^ n * ‖τ‖ ^ n * ‖Q‖ ^ m ≤ ‖β‖ ^ n * ‖τ‖ ^ n * 1 := by
        gcongr
    _ ≤ (1 / 2) ^ n * (1 / 2) ^ n := by rw [mul_one]; gcongr

lemma fs243_norm_frac_le {x a b : 𝕜} {r : ℝ} (hx : ‖x‖ ≤ r) (ha : 1 / 4 ≤ ‖a‖)
    (hb : 1 / 4 ≤ ‖b‖) : ‖x / (a * b)‖ ≤ 16 * r := by
  rw [norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have : 1 / 16 ≤ ‖a‖ * ‖b‖ := by nlinarith
  nlinarith

/-- **The Rogers–Fine identity with `α = 0`**: for `‖Q‖, ‖β‖, ‖τ‖ ≤ 1/2`,
`F_β(τ; Q) = Σ_n βⁿ τⁿ Q^{n(n−1)}/((β; Q)_n (τ; Q)_{n+1})`. -/
theorem fs243_rogers_fine {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2)
    (hτ : ‖τ‖ ≤ 1 / 2) : HasSum (fs243_T Q β τ) (Fs Q β τ) := by
  have hg : Summable fun n : ℕ ↦ 16 * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 16
  have hTb : ∀ n, ‖fs243_T Q β τ n‖ ≤ 16 * (1 / 4) ^ n := fun n ↦
    fs243_norm_frac_le (fs243_norm_num_le hQ hβ hτ n _) (fs243_norm_apoch_ge hβ hQ 0 n)
      (fs243_norm_apoch_ge hτ hQ 0 (n + 1))
  have hsum : Summable (fs243_T Q β τ) := Summable.of_norm_bounded hg hTb
  have hlim : Tendsto (fun N ↦ fs243_P Q β τ N * Fs Q (β * Q ^ N) (τ * Q ^ N)) atTop
      (𝓝 0) := by
    have ha : Tendsto (fun N : ℕ ↦ 16 * (1 / 4 : ℝ) ^ N * (4 * 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul 16).mul_const (4 * 2)
    refine squeeze_zero_norm (fun N ↦ ?_) ha
    rw [norm_mul]
    have h1 : ‖fs243_P Q β τ N‖ ≤ 16 * (1 / 4) ^ N :=
      fs243_norm_frac_le (fs243_norm_num_le hQ hβ hτ N _) (fs243_norm_apoch_ge hβ hQ 0 N)
        (fs243_norm_apoch_ge hτ hQ 0 N)
    have h2 := fs243_norm_Fs_le (fs243_norm_mul_le hβ hQ N) hQ (fs243_norm_mul_le hτ hQ N)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have h2 : Tendsto (fun N ↦ ∑ n ∈ range N, fs243_T Q β τ n) atTop (𝓝 (Fs Q β τ)) := by
    have e : (fun N ↦ ∑ n ∈ range N, fs243_T Q β τ n) =
        fun N ↦ Fs Q β τ - fs243_P Q β τ N * Fs Q (β * Q ^ N) (τ * Q ^ N) := by
      funext N; rw [fs243_iter hQ hβ hτ N]; ring
    rw [e]
    simpa using (tendsto_const_nhds (x := Fs Q β τ)).sub hlim
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat h2]
  exact hsum.hasSum

/-- The term `t_n = q^{n²}/(−q; q)_n²` of `f(q)`. -/
noncomputable def fs243_t (q : ℝ) (n : ℕ) : ℝ := q ^ (n ^ 2) / apoch (-q) q 0 n ^ 2

/-- `d_n = t_n (1 + qⁿ)`. -/
noncomputable def fs243_d (q : ℝ) (n : ℕ) : ℝ := fs243_t q n * (1 + q ^ n)

lemma fs243_exp1 (n : ℕ) : n ^ 2 = n * (n - 1) + n := by
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel]; ring

lemma fs243_exp2 (n : ℕ) : (n + 1) ^ 2 = n * (n - 1) + 3 * n + 1 := by
  cases n with
  | zero => rfl
  | succ n => simp only [Nat.add_sub_cancel]; ring

lemma fs243_tel {q : ℝ} (hq : |q| ≤ 1 / 2) (n : ℕ) :
    fs243_T q (-q) (-q) n + fs243_t q n = fs243_d q n - fs243_d q (n + 1) := by
  have hq' : ‖q‖ ≤ 1 / 2 := by rwa [Real.norm_eq_abs]
  have hqn : ‖-q‖ ≤ 1 / 2 := by rwa [norm_neg]
  have hA := fs243_apoch_ne hqn hq' 0 n
  have hA1 := fs243_apoch_ne hqn hq' 0 (n + 1)
  rw [fs243_apoch_succ, zero_add] at hA1
  have h1 : 1 - -q * q ^ n ≠ 0 := right_ne_zero_of_mul hA1
  have e3 : (-q) ^ n * (-q) ^ n = (q ^ n) ^ 2 := by rw [← mul_pow, neg_mul_neg, mul_pow]; ring
  simp only [fs243_T, fs243_d, fs243_t]
  have hY1 : q ^ (n ^ 2) = q ^ (n * (n - 1)) * q ^ n := by rw [fs243_exp1, pow_add]
  have hY2 : q ^ ((n + 1) ^ 2) = q ^ (n * (n - 1)) * (q ^ n) ^ 3 * q := by
    rw [fs243_exp2, pow_add, pow_add, show q ^ (3 * n) = (q ^ n) ^ 3 by rw [← pow_mul, mul_comm],
      pow_one]
  rw [fs243_apoch_succ, zero_add, e3, hY1, hY2, pow_succ q n]
  generalize apoch (-q) q 0 n = A at *
  generalize q ^ (n * (n - 1)) = Y
  generalize q ^ n = x at *
  rw [show (1 : ℝ) - -q * x = 1 + x * q by ring] at *
  field_simp
  ring

/-- **v243 Theorem 262, Step 1 for `f`**: `f(q) = 2 − F_{−q}(−q; q)` for real `|q| ≤ 1/2`.
[formalises: v243 Theorem 262 (Step 1, f and ω)] -/
theorem mtf_eq {q : ℝ} (hq : |q| ≤ 1 / 2) : mtf q = 2 - Fs q (-q) (-q) := by
  have hq' : ‖q‖ ≤ 1 / 2 := by rwa [Real.norm_eq_abs]
  have hqn : ‖-q‖ ≤ 1 / 2 := by rwa [norm_neg]
  have hRF := fs243_rogers_fine hq' hqn hqn
  have hpow : ∀ n : ℕ, ‖q ^ (n ^ 2)‖ ≤ (1 / 2) ^ n := by
    intro n
    rw [norm_pow]
    calc ‖q‖ ^ (n ^ 2) ≤ (1 / 2) ^ (n ^ 2) := pow_le_pow_left₀ (norm_nonneg _) hq' _
      _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by nlinarith)
  have htb : ∀ n, ‖fs243_t q n‖ ≤ 16 * (1 / 2) ^ n := by
    intro n
    rw [fs243_t, sq (apoch (-q) q 0 n)]
    exact fs243_norm_frac_le (hpow n) (fs243_norm_apoch_ge hqn hq' 0 n)
      (fs243_norm_apoch_ge hqn hq' 0 n)
  have hts : Summable (fs243_t q) :=
    Summable.of_norm_bounded (summable_geometric_two.mul_left 16) htb
  have hdb : ∀ n, ‖fs243_d q n‖ ≤ 16 * (1 / 2) ^ n * 2 := by
    intro n
    rw [fs243_d, norm_mul]
    have : ‖1 + q ^ n‖ ≤ 2 := by
      have h := norm_add_le (1 : ℝ) (q ^ n)
      have : ‖q ^ n‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (by linarith)
      rw [norm_one] at h; linarith
    exact mul_le_mul (htb n) this (norm_nonneg _) (by positivity)
  have hdlim : Tendsto (fs243_d q) atTop (𝓝 0) := by
    refine squeeze_zero_norm hdb ?_
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul 16).mul_const 2
  have hsum := (hRF.summable.add hts).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun N ↦ ∑ n ∈ range N, (fs243_T q (-q) (-q) n + fs243_t q n)) atTop
      (𝓝 2) := by
    have e : (fun N ↦ ∑ n ∈ range N, (fs243_T q (-q) (-q) n + fs243_t q n)) =
        fun N ↦ fs243_d q 0 - fs243_d q N := by
      funext N
      rw [sum_congr rfl fun n _ ↦ fs243_tel hq n, sum_range_sub']
    rw [e, show (2 : ℝ) = fs243_d q 0 - 0 by simp [fs243_d, fs243_t, apoch]; norm_num]
    exact tendsto_const_nhds.sub hdlim
  have key := tendsto_nhds_unique hsum h2
  rw [hRF.summable.tsum_add hts, hRF.tsum_eq] at key
  rw [mtf, ← key]
  simp only [fs243_t]
  ring

/-- **v243 Theorem 262, Step 1 for `ω`**: `(1 − q) ω(q) = F_{q³}(q; q²)` for real
`|q| ≤ 1/2`. [formalises: v243 Theorem 262 (Step 1, f and ω)] -/
theorem mtω_eq {q : ℝ} (hq : |q| ≤ 1 / 2) : (1 - q) * mtω q = Fs (q ^ 2) (q ^ 3) q := by
  have hq' : ‖q‖ ≤ 1 / 2 := by rwa [Real.norm_eq_abs]
  have hq1 : ‖q‖ ≤ 1 := by linarith
  have hQ : ‖q ^ 2‖ ≤ 1 / 2 := by
    rw [norm_pow]; nlinarith [norm_nonneg q]
  have hβ : ‖q ^ 3‖ ≤ 1 / 2 := by
    rw [norm_pow]
    have : ‖q‖ ^ 3 ≤ ‖q‖ := pow_le_of_le_one (norm_nonneg _) hq1 (by norm_num)
    linarith
  have hRF := fs243_rogers_fine hQ hβ hq'
  have h1q := fs243_one_sub_ne hq'
  have hterm : ∀ n, fs243_T (q ^ 2) (q ^ 3) q n =
      (1 - q) * (q ^ (2 * n ^ 2 + 2 * n) / apoch q (q ^ 2) 0 (n + 1) ^ 2) := by
    intro n
    have hA := fs243_apoch_ne hβ hQ 0 n
    have he : (q ^ 3) ^ n * q ^ n * (q ^ 2) ^ (n * (n - 1)) = q ^ (2 * n ^ 2 + 2 * n) := by
      rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
      congr 1
      cases n with
      | zero => rfl
      | succ n => simp only [Nat.add_sub_cancel]; ring
    rw [fs243_T, he, fs243_apoch_shift q (q ^ 2) n, show q * q ^ 2 = q ^ 3 by ring]
    generalize apoch (q ^ 3) (q ^ 2) 0 n = A at *
    field_simp
  rw [← hRF.tsum_eq, tsum_congr hterm, tsum_mul_left, mtω]

end MockTheta.V243
