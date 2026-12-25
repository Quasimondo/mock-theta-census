module

public import RogersRamanujan.NumberTheory.QTheory.Defs
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# Fine's function `F_c(z; Q) = Σ zⁿ/(c; Q)_n` and the Rogers–Fine identity (case `a = 0`)

Over `ℝ` or `ℂ` (any `RCLike` field), for `‖Q‖, ‖c‖, ‖z‖ ≤ 1/2`:

* `fineF Q c z = Σ_{n ≥ 0} zⁿ/(c; Q)_n` converges (`summable_fineF`) with `‖F‖ ≤ 8`;
* the one-step functional equation
  `(1 − c)(1 − z) F_c(z) = (1 − c) + c z F_{cQ}(zQ)` (`fineF_step`);
* the **Rogers–Fine identity** in the case `a = 0`:
  `F_c(z; Q) = Σ_n cⁿ zⁿ Q^{n(n−1)}/((c; Q)_n (z; Q)_{n+1})` (`hasSum_rogersFine`),
  whose terms decay like `16 · 4⁻ⁿ`.

With `c = bq`, `z = t`, `Q = q` this is the case `a = 0` of the Rogers–Fine identity
`Σ (aq; q)_n tⁿ/(bq; q)_n`
`  = Σ (aq; q)_n (atq/b; q)_n bⁿ tⁿ q^{n²}(1 − atq^{2n+1})/((bq; q)_n (t; q)_{n+1})`
(N. J. Fine, *Basic Hypergeometric Series and Applications*, AMS 1988, (6.3); G. E. Andrews,
*q-Series: Their Development and Application …*, CBMS 66, 1986, §2). The proof iterates the
one-step equation `N` times and lets `N → ∞`.

Not covered: the general parameter `a`, and the full disc `|Q|, |c|, |z| < 1` (the bound `1/2`
keeps every `(c; Q)_n` at norm `≥ 1/4`).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

namespace QSeries.Identities

variable {𝕜 : Type*} [RCLike 𝕜]

/-- `∏_{i<n} (1 − c Q^{k+i})`, i.e. `(cQᵏ; Q)_n`; used in the proofs only. -/
private def rfAp (c Q : 𝕜) (k n : ℕ) : 𝕜 := ∏ i ∈ range n, (1 - c * Q ^ (k + i))

private noncomputable def rfF (Q c z : 𝕜) : 𝕜 := ∑' n : ℕ, z ^ n / rfAp c Q 0 n

private lemma rf_apoch_succ (c Q : 𝕜) (k n : ℕ) :
    rfAp c Q k (n + 1) = rfAp c Q k n * (1 - c * Q ^ (k + n)) := by
  rw [rfAp, rfAp, prod_range_succ]

private lemma rf_apoch_shift (c Q : 𝕜) (n : ℕ) :
    rfAp c Q 0 (n + 1) = (1 - c) * rfAp (c * Q) Q 0 n := by
  rw [rfAp, rfAp, prod_range_succ', mul_comm]
  simp only [zero_add, pow_zero, mul_one]
  congr 1
  refine prod_congr rfl fun i _ ↦ ?_
  ring

private lemma rf_factor {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k i : ℕ) :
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

-- `‖(cQ^k; Q)_n‖ ≥ 1/4` for `‖c‖, ‖Q‖ ≤ 1/2`.
private lemma rf_norm_apoch_ge {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k n : ℕ) :
    1 / 4 ≤ ‖rfAp c Q k n‖ := by
  have key : ∀ n, 1 / 4 + (1 / 2 : ℝ) ^ (n + 2) ≤ ‖rfAp c Q k (n + 1)‖ := by
    intro n
    induction n with
    | zero =>
      rw [rf_apoch_succ, norm_mul]
      have := rf_factor hc hQ k 0
      simp only [rfAp, range_zero, prod_empty, norm_one, one_mul, add_zero] at this ⊢
      norm_num at this ⊢; linarith
    | succ n ih =>
      rw [rf_apoch_succ, norm_mul]
      have hf := rf_factor hc hQ k (n + 1)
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
        _ ≤ ‖rfAp c Q k (n + 1)‖ * ‖1 - c * Q ^ (k + (n + 1))‖ :=
            mul_le_mul ih hf' h0 (norm_nonneg _)
  cases n with
  | zero => simp [rfAp]; norm_num
  | succ n => have := key n; have : (0 : ℝ) ≤ (1 / 2) ^ (n + 2) := by positivity
              linarith

private lemma rf_apoch_ne {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (k n : ℕ) :
    rfAp c Q k n ≠ 0 := by
  intro h
  have := rf_norm_apoch_ge hc hQ k n
  rw [h, norm_zero] at this
  norm_num at this

private lemma rf_one_sub_ne {c : 𝕜} (hc : ‖c‖ ≤ 1 / 2) : 1 - c ≠ 0 := by
  intro h
  have : c = 1 := by linear_combination -h
  rw [this, norm_one] at hc
  norm_num at hc

private lemma rf_norm_term_le {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) (n : ℕ) : ‖z ^ n / rfAp c Q 0 n‖ ≤ 4 * (1 / 2) ^ n := by
  rw [norm_div, norm_pow]
  have h := rf_norm_apoch_ge hc hQ 0 n
  rw [div_le_iff₀ (by linarith)]
  have h1 : ‖z‖ ^ n ≤ (1 / 2) ^ n := pow_le_pow_left₀ (norm_nonneg _) hz n
  have h2 : (0 : ℝ) < (1 / 2) ^ n := by positivity
  nlinarith

private lemma rf_summable {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) : Summable fun n : ℕ ↦ z ^ n / rfAp c Q 0 n :=
  Summable.of_norm_bounded (summable_geometric_two.mul_left 4) (rf_norm_term_le hc hQ hz)

private lemma rf_norm_Fs_le {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) : ‖rfF Q c z‖ ≤ 4 * 2 :=
  tsum_of_norm_bounded (hasSum_geometric_two.mul_left 4) (rf_norm_term_le hc hQ hz)

private lemma rf_norm_mul_le {a Q : 𝕜} (ha : ‖a‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (N : ℕ) :
    ‖a * Q ^ N‖ ≤ 1 / 2 := by
  rw [norm_mul, norm_pow]
  have : ‖Q‖ ^ N ≤ 1 := pow_le_one₀ (norm_nonneg _) (by linarith)
  nlinarith [norm_nonneg a, norm_nonneg Q, pow_nonneg (norm_nonneg Q) N]

-- The one-step equation `(1 − β)(1 − τ) F_β(τ) = (1 − β) + βτ F_{βQ}(τQ)`.
private lemma rf_step {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2) (hτ : ‖τ‖ ≤ 1 / 2) :
    (1 - β) * (1 - τ) * rfF Q β τ = (1 - β) + β * τ * rfF Q (β * Q) (τ * Q) := by
  have hβQ : ‖β * Q‖ ≤ 1 / 2 := by simpa using rf_norm_mul_le hβ hQ 1
  have hτQ : ‖τ * Q‖ ≤ 1 / 2 := by simpa using rf_norm_mul_le hτ hQ 1
  have h1β := rf_one_sub_ne hβ
  have hsA := rf_summable hβ hQ hτ
  have hsB := rf_summable hβQ hQ hτ
  have hsC := rf_summable hβQ hQ hτQ
  -- `(1 − β) F_β(τ) = (1 − β) + τ F_{βQ}(τ)`
  have f1 : (1 - β) * rfF Q β τ = (1 - β) + τ * rfF Q (β * Q) τ := by
    rw [rfF, hsA.tsum_eq_zero_add]
    have : ∀ n : ℕ, τ ^ (n + 1) / rfAp β Q 0 (n + 1) =
        τ / (1 - β) * (τ ^ n / rfAp (β * Q) Q 0 n) := by
      intro n
      have := rf_apoch_ne hβQ hQ 0 n
      rw [rf_apoch_shift]
      field_simp
      ring
    simp_rw [this, tsum_mul_left]
    rw [show τ ^ 0 / rfAp β Q 0 0 = 1 by simp [rfAp], rfF]
    field_simp
  -- `(1 − β) F_β(τ) = F_{βQ}(τ) − β F_{βQ}(τQ)`
  have f2 : (1 - β) * rfF Q β τ = rfF Q (β * Q) τ - β * rfF Q (β * Q) (τ * Q) := by
    have : ∀ n : ℕ, τ ^ n / rfAp β Q 0 n =
        (τ ^ n / rfAp (β * Q) Q 0 n - β * ((τ * Q) ^ n / rfAp (β * Q) Q 0 n)) / (1 - β) := by
      intro n
      have hrel : rfAp β Q 0 n * (1 - β * Q ^ n) = (1 - β) * rfAp (β * Q) Q 0 n := by
        rw [← rf_apoch_shift, rf_apoch_succ, zero_add]
      have h0 := rf_apoch_ne hβ hQ 0 n
      have h0' := rf_apoch_ne hβQ hQ 0 n
      rw [mul_pow, div_eq_div_iff h0 h1β, ← sub_eq_zero]
      field_simp
      linear_combination (-(τ ^ n)) * hrel
    rw [rfF, tsum_congr this, tsum_div_const, hsB.tsum_sub (hsC.mul_left β), tsum_mul_left]
    rw [rfF, rfF]
    field_simp
  linear_combination f1 - τ * f2

-- The Rogers–Fine term `βⁿ τⁿ Q^{n(n−1)}/((β; Q)_n (τ; Q)_{n+1})`.
private noncomputable def rf_T (Q β τ : 𝕜) (n : ℕ) : 𝕜 :=
  β ^ n * τ ^ n * Q ^ (n * (n - 1)) / (rfAp β Q 0 n * rfAp τ Q 0 (n + 1))

-- The factor `β^N τ^N Q^{N(N−1)}/((β; Q)_N (τ; Q)_N)` in front of the `N`-th tail.
private noncomputable def rf_P (Q β τ : 𝕜) (N : ℕ) : 𝕜 :=
  β ^ N * τ ^ N * Q ^ (N * (N - 1)) / (rfAp β Q 0 N * rfAp τ Q 0 N)

-- `F_β(τ) = Σ_{n < N} T_n + P_N F_{βQ^N}(τQ^N)`.
private lemma rf_iter {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2) (hτ : ‖τ‖ ≤ 1 / 2)
    (N : ℕ) : rfF Q β τ = ∑ n ∈ range N, rf_T Q β τ n +
      rf_P Q β τ N * rfF Q (β * Q ^ N) (τ * Q ^ N) := by
  induction N with
  | zero => simp [rf_P, rfAp]
  | succ N ih =>
    have hβN := rf_norm_mul_le hβ hQ N
    have hτN := rf_norm_mul_le hτ hQ N
    have hs := rf_step hQ hβN hτN
    rw [show β * Q ^ N * Q = β * Q ^ (N + 1) by ring,
      show τ * Q ^ N * Q = τ * Q ^ (N + 1) by ring] at hs
    have h1 := rf_one_sub_ne hβN
    have h2 := rf_one_sub_ne hτN
    have hb := rf_apoch_ne hβ hQ 0 N
    have ht := rf_apoch_ne hτ hQ 0 N
    have hexp : (N + 1) * (N + 1 - 1) = N * (N - 1) + 2 * N := by
      cases N with
      | zero => rfl
      | succ N => simp only [Nat.add_sub_cancel]; ring
    have hF : rfF Q (β * Q ^ N) (τ * Q ^ N) = (1 - β * Q ^ N + β * Q ^ N * (τ * Q ^ N) *
        rfF Q (β * Q ^ (N + 1)) (τ * Q ^ (N + 1))) / ((1 - β * Q ^ N) * (1 - τ * Q ^ N)) := by
      rw [eq_div_iff (mul_ne_zero h1 h2), mul_comm, hs]
    rw [ih, sum_range_succ, add_assoc, hF]
    congr 1
    rw [rf_T, rf_P, rf_P, rf_apoch_succ β Q 0 N, rf_apoch_succ τ Q 0 N, hexp,
      pow_add, zero_add]
    field_simp
    ring

private lemma rf_norm_num_le {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2)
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

private lemma rf_norm_frac_le {x a b : 𝕜} {r : ℝ} (hx : ‖x‖ ≤ r) (ha : 1 / 4 ≤ ‖a‖)
    (hb : 1 / 4 ≤ ‖b‖) : ‖x / (a * b)‖ ≤ 16 * r := by
  rw [norm_div, norm_mul, div_le_iff₀ (by positivity)]
  have hr : 0 ≤ r := (norm_nonneg _).trans hx
  have : 1 / 16 ≤ ‖a‖ * ‖b‖ := by nlinarith
  nlinarith

-- The Rogers–Fine identity with `a = 0` (internal form, see `hasSum_rogersFine`).
private theorem rf_hasSum {Q β τ : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hβ : ‖β‖ ≤ 1 / 2)
    (hτ : ‖τ‖ ≤ 1 / 2) : HasSum (rf_T Q β τ) (rfF Q β τ) := by
  have hg : Summable fun n : ℕ ↦ 16 * (1 / 4 : ℝ) ^ n :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 16
  have hTb : ∀ n, ‖rf_T Q β τ n‖ ≤ 16 * (1 / 4) ^ n := fun n ↦
    rf_norm_frac_le (rf_norm_num_le hQ hβ hτ n _) (rf_norm_apoch_ge hβ hQ 0 n)
      (rf_norm_apoch_ge hτ hQ 0 (n + 1))
  have hsum : Summable (rf_T Q β τ) := Summable.of_norm_bounded hg hTb
  have hlim : Tendsto (fun N ↦ rf_P Q β τ N * rfF Q (β * Q ^ N) (τ * Q ^ N)) atTop
      (𝓝 0) := by
    have ha : Tendsto (fun N : ℕ ↦ 16 * (1 / 4 : ℝ) ^ N * (4 * 2)) atTop (𝓝 0) := by
      simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
        (by norm_num)).const_mul 16).mul_const (4 * 2)
    refine squeeze_zero_norm (fun N ↦ ?_) ha
    rw [norm_mul]
    have h1 : ‖rf_P Q β τ N‖ ≤ 16 * (1 / 4) ^ N :=
      rf_norm_frac_le (rf_norm_num_le hQ hβ hτ N _) (rf_norm_apoch_ge hβ hQ 0 N)
        (rf_norm_apoch_ge hτ hQ 0 N)
    have h2 := rf_norm_Fs_le (rf_norm_mul_le hβ hQ N) hQ (rf_norm_mul_le hτ hQ N)
    exact mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
  have h2 : Tendsto (fun N ↦ ∑ n ∈ range N, rf_T Q β τ n) atTop (𝓝 (rfF Q β τ)) := by
    have e : (fun N ↦ ∑ n ∈ range N, rf_T Q β τ n) =
        fun N ↦ rfF Q β τ - rf_P Q β τ N * rfF Q (β * Q ^ N) (τ * Q ^ N) := by
      funext N; rw [rf_iter hQ hβ hτ N]; ring
    rw [e]
    simpa using (tendsto_const_nhds (x := rfF Q β τ)).sub hlim
  rw [← tendsto_nhds_unique hsum.hasSum.tendsto_sum_nat h2]
  exact hsum.hasSum


/-! ## Public statements -/

/-- Fine's function `F_c(z; Q) = Σ_{n ≥ 0} zⁿ/(c; Q)_n`. -/
noncomputable def fineF (Q c z : 𝕜) : 𝕜 := ∑' n : ℕ, z ^ n / (c; Q)_n

private lemma rfAp_zero (c Q : 𝕜) (n : ℕ) : rfAp c Q 0 n = (c; Q)_n := by
  simp [rfAp, qPochhammer]

private lemma fineF_eq (Q c z : 𝕜) : fineF Q c z = rfF Q c z := by
  simp [fineF, rfF, rfAp_zero]

/-- `‖(c; Q)_n‖ ≥ 1/4` for `‖c‖, ‖Q‖ ≤ 1/2`. -/
theorem norm_qPochhammer_ge {c Q : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2) (n : ℕ) :
    1 / 4 ≤ ‖(c; Q)_n‖ := by
  rw [← rfAp_zero]; exact rf_norm_apoch_ge hc hQ 0 n

theorem summable_fineF {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) : Summable fun n : ℕ ↦ z ^ n / (c; Q)_n := by
  simpa [rfAp_zero] using rf_summable hc hQ hz

theorem norm_fineF_le {Q c z : 𝕜} (hc : ‖c‖ ≤ 1 / 2) (hQ : ‖Q‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) : ‖fineF Q c z‖ ≤ 8 := by
  rw [fineF_eq]; have := rf_norm_Fs_le hc hQ hz; linarith

/-- The one-step equation `(1 − c)(1 − z) F_c(z) = (1 − c) + c z F_{cQ}(zQ)`. -/
theorem fineF_step {Q c z : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hc : ‖c‖ ≤ 1 / 2) (hz : ‖z‖ ≤ 1 / 2) :
    (1 - c) * (1 - z) * fineF Q c z = (1 - c) + c * z * fineF Q (c * Q) (z * Q) := by
  simpa [fineF_eq] using rf_step hQ hc hz

/-- **The Rogers–Fine identity** (case `a = 0`): for `‖Q‖, ‖c‖, ‖z‖ ≤ 1/2`,
`F_c(z; Q) = Σ_n cⁿ zⁿ Q^{n(n−1)}/((c; Q)_n (z; Q)_{n+1})` (Fine, (6.3)). -/
theorem hasSum_rogersFine {Q c z : 𝕜} (hQ : ‖Q‖ ≤ 1 / 2) (hc : ‖c‖ ≤ 1 / 2)
    (hz : ‖z‖ ≤ 1 / 2) :
    HasSum (fun n : ℕ ↦ c ^ n * z ^ n * Q ^ (n * (n - 1)) / ((c; Q)_n * (z; Q)_(n + 1)))
      (fineF Q c z) := by
  have h := rf_hasSum hQ hc hz
  have e : rf_T Q c z = fun n : ℕ ↦ c ^ n * z ^ n * Q ^ (n * (n - 1)) /
      ((c; Q)_n * (z; Q)_(n + 1)) := by
    funext n; simp [rf_T, rfAp_zero]
  rw [e] at h
  rwa [fineF_eq]

end QSeries.Identities
