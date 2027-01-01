module

public import QSeries.Analytic.BaileyAvgLimit
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# The Rogers–Fine identity at `α = 0`, analytic, for all `‖Q‖ < 1`, `‖τ‖ < 1`

For `‖Q‖ < 1`, `‖τ‖ < 1` and `β ∉ Q^{−ℕ}` (all `(β; Q)_n ≠ 0`):

  `Σ_n τⁿ/(β; Q)_n = Σ_n βⁿτⁿQ^{n(n−1)}/((β; Q)_n(τ; Q)_{n+1})`   (`hasSum_rf0`).

Proof: the one-step equation `(1 − τ)F(β, τ) = 1 + βτ/(1 − β)·F(βQ, τQ)` (`one_step`),
iterated `N` times (`iterate`), with remainder `P_N F(βQ^N, τQ^N) → 0`. The existing
`QSeries.Identities.RogersFine` covers only `‖Q‖, ‖c‖, ‖z‖ ≤ 1/2`.
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace QSeries.Analytic.RogersFineZero

/-- Fine's function `F(β, τ) = Σ_n τⁿ/(β; Q)_n`. -/
def Fs (Q β τ : ℂ) : ℂ := ∑' n : ℕ, τ ^ n / (β; Q)_n

/-- The Rogers–Fine terms `βⁿτⁿQ^{n(n−1)}/((β; Q)_n(τ; Q)_{n+1})`. -/
def T (Q β τ : ℂ) (n : ℕ) : ℂ := β ^ n * τ ^ n * Q ^ (n * (n - 1)) / ((β; Q)_n * (τ; Q)_(n + 1))

/-- `1/(β; Q)_n` is bounded when no factor vanishes. -/
lemma inv_bdd {Q β : ℂ} (hQ : ‖Q‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) :
    ∃ C, ∀ n, ‖((β; Q)_n)⁻¹‖ ≤ C := by
  have hne : ∀ i : ℕ, β * Q ^ i ≠ 1 := fun i h ↦ hβ (i + 1) (by
    rw [qPochhammer_succ', h, sub_self, mul_zero])
  have hL := QSeries.Analytic.qPochhammerInf_ne_zero β hQ hne
  have ht := ((QSeries.Analytic.tendsto_qPochhammer_qPochhammerInf β hQ).inv₀ hL).norm
  obtain ⟨C, hC⟩ := ht.bddAbove_range
  exact ⟨C, fun n ↦ hC ⟨n, rfl⟩⟩

lemma poch_shift_ne {Q β : ℂ} (hβ : ∀ n, (β; Q)_n ≠ 0) (N n : ℕ) : (β * Q ^ N; Q)_n ≠ 0 :=
  fun h ↦ hβ (N + n) (by rw [qPochhammer_add', h, mul_zero])

lemma poch_tau_ne {Q τ : ℂ} (hQ : ‖Q‖ < 1) (hτ : ‖τ‖ < 1) (n : ℕ) : (τ; Q)_n ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _ h
  have : ‖τ * Q ^ i‖ < 1 := by
    rw [norm_mul, norm_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
      (pow_le_one₀ (norm_nonneg _) hQ.le)) hτ
  rw [show τ * Q ^ i = 1 by linear_combination -h, norm_one] at this
  exact lt_irrefl _ this

lemma summable_terms {Q β τ : ℂ} (hQ : ‖Q‖ < 1) (hτ : ‖τ‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) :
    Summable fun n ↦ τ ^ n / (β; Q)_n := by
  obtain ⟨C, hC⟩ := inv_bdd hQ hβ
  refine Summable.of_norm_bounded ((summable_geometric_of_lt_one (norm_nonneg _) hτ).mul_left C)
    fun n ↦ ?_
  rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hC n) (by positivity)

/-- The one-step equation `(1 − τ)F(β, τ) = 1 + βτ/(1 − β)·F(βQ, τQ)`. -/
lemma one_step {Q β τ : ℂ} (hQ : ‖Q‖ < 1) (hτ : ‖τ‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) :
    (1 - τ) * Fs Q β τ = 1 + β * τ / (1 - β) * Fs Q (β * Q) (τ * Q) := by
  have hs := summable_terms hQ hτ hβ
  have hβ1 : (1 : ℂ) - β ≠ 0 := by have := hβ 1; rwa [qPochhammer_one] at this
  have hβQ : ∀ n, (β * Q; Q)_n ≠ 0 := fun n ↦ by
    have := poch_shift_ne hβ 1 n; rwa [pow_one] at this
  have hτQ : ‖τ * Q‖ < 1 := by
    rw [norm_mul]; exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _) hQ.le) hτ
  have hs2 := summable_terms hQ hτQ hβQ
  -- `(1 − τ)Σ t_n = t_0 + Σ (t_{n+1} − τ t_n)`
  have h1 : HasSum (fun n ↦ τ ^ (n + 1) / (β; Q)_(n + 1) - τ * (τ ^ n / (β; Q)_n))
      (Fs Q β τ - 1 - τ * Fs Q β τ) := by
    have ha := (hasSum_nat_add_iff' 1).mpr hs.hasSum
    simp only [sum_range_one, pow_zero, qPochhammer_zero, div_one] at ha
    exact ha.sub (hs.hasSum.mul_left τ)
  have h2 : ∀ n, τ ^ (n + 1) / (β; Q)_(n + 1) - τ * (τ ^ n / (β; Q)_n) =
      β * τ / (1 - β) * ((τ * Q) ^ n / (β * Q; Q)_n) := by
    intro n
    have e1 : (β; Q)_(n + 1) = (β; Q)_n * (1 - β * Q ^ n) := qPochhammer_succ'
    have e2 : (β; Q)_(n + 1) = (1 - β) * (β * Q; Q)_n := qPochhammer_succ
    have hn := hβ n
    have hn1 := hβ (n + 1)
    have hn2 := hβQ n
    rw [e1] at hn1 ⊢
    have hf : (1 : ℂ) - β * Q ^ n ≠ 0 := right_ne_zero_of_mul hn1
    have e3 : (β * Q; Q)_n = (β; Q)_n * (1 - β * Q ^ n) / (1 - β) := by
      rw [← e1, e2]; field_simp
    rw [e3]
    field_simp
    ring
  have h3 := hs2.hasSum.mul_left (β * τ / (1 - β))
  rw [← funext h2] at h3
  have := h1.unique h3
  simp only [Fs] at this ⊢
  linear_combination this

/-- The remainder factor `P_N = β^Nτ^NQ^{N(N−1)}/((β; Q)_N(τ; Q)_N)`. -/
def P (Q β τ : ℂ) (N : ℕ) : ℂ := β ^ N * τ ^ N * Q ^ (N * (N - 1)) / ((β; Q)_N * (τ; Q)_N)

lemma iterate {Q β τ : ℂ} (hQ : ‖Q‖ < 1) (hτ : ‖τ‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) (N : ℕ) :
    Fs Q β τ = ∑ n ∈ range N, T Q β τ n + P Q β τ N * Fs Q (β * Q ^ N) (τ * Q ^ N) := by
  induction N with
  | zero => simp [P]
  | succ N ih =>
    have hτN : ‖τ * Q ^ N‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right (norm_nonneg _)
        (pow_le_one₀ (norm_nonneg _) hQ.le)) hτ
    have hst := one_step hQ hτN (poch_shift_ne hβ N)
    rw [show β * Q ^ N * Q = β * Q ^ (N + 1) by ring,
      show τ * Q ^ N * Q = τ * Q ^ (N + 1) by ring] at hst
    have hτ1 : (1 : ℂ) - τ * Q ^ N ≠ 0 := by
      have := poch_tau_ne hQ hτ (N + 1); rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    have hβ1 : (1 : ℂ) - β * Q ^ N ≠ 0 := by
      have := hβ (N + 1); rw [qPochhammer_succ'] at this
      exact right_ne_zero_of_mul this
    have hβN := hβ N
    have hτN' := poch_tau_ne hQ hτ N
    have hF : Fs Q (β * Q ^ N) (τ * Q ^ N) = (1 + β * Q ^ N * (τ * Q ^ N) / (1 - β * Q ^ N) *
        Fs Q (β * Q ^ (N + 1)) (τ * Q ^ (N + 1))) / (1 - τ * Q ^ N) := by
      exact (eq_div_iff hτ1).mpr (by rw [← hst]; ring)
    rw [ih, sum_range_succ, hF]
    have he : (N + 1) * (N + 1 - 1) = N * (N - 1) + 2 * N := by
      cases N with
      | zero => rfl
      | succ m => simp only [Nat.add_sub_cancel]; ring
    generalize ∑ n ∈ range N, T Q β τ n = S
    generalize Fs Q (β * Q ^ (N + 1)) (τ * Q ^ (N + 1)) = G
    simp only [T, P, qPochhammer_succ', he]
    simp only [div_eq_mul_inv, mul_inv, pow_add, pow_succ]
    ring

lemma pow_bdd {Q β : ℂ} (hQ : ‖Q‖ < 1) : ∃ M, ∀ n, ‖β‖ ^ n * ‖Q‖ ^ (n * (n - 1)) ≤ M := by
  obtain ⟨K, hK⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg Q) hQ).const_mul
    ‖β‖).eventually (ge_mem_nhds (show ‖β‖ * 0 < 1 by simp)) |>.exists_forall_of_atTop
  refine ⟨max 1 ‖β‖ ^ K + 1, fun n ↦ ?_⟩
  have hQ1 : ‖Q‖ ≤ 1 := hQ.le
  by_cases hn : K + 1 ≤ n
  · have h1 : ‖Q‖ ^ (n * (n - 1)) ≤ ‖Q‖ ^ (n * K) :=
      pow_le_pow_of_le_one (norm_nonneg _) hQ1 (Nat.mul_le_mul_left _ (by omega))
    have h2 : ‖β‖ * ‖Q‖ ^ K ≤ 1 := hK K le_rfl
    calc ‖β‖ ^ n * ‖Q‖ ^ (n * (n - 1)) ≤ ‖β‖ ^ n * ‖Q‖ ^ (n * K) := by gcongr
      _ = (‖β‖ * ‖Q‖ ^ K) ^ n := by rw [mul_pow, ← pow_mul, mul_comm K n]
      _ ≤ 1 := pow_le_one₀ (by positivity) h2
      _ ≤ max 1 ‖β‖ ^ K + 1 := by have : 0 ≤ max 1 ‖β‖ ^ K := by positivity
                                  linarith
  · calc ‖β‖ ^ n * ‖Q‖ ^ (n * (n - 1)) ≤ max 1 ‖β‖ ^ n * 1 := by
          gcongr
          · exact le_max_right _ _
          · exact pow_le_one₀ (norm_nonneg _) hQ1
      _ ≤ max 1 ‖β‖ ^ K := by
          rw [mul_one]; exact pow_le_pow_right₀ (le_max_left _ _) (by omega)
      _ ≤ max 1 ‖β‖ ^ K + 1 := by linarith

/-- **The Rogers–Fine identity at `α = 0`**: for `‖Q‖ < 1`, `‖τ‖ < 1`, `β ∉ Q^{−ℕ}`,
`Σ τⁿ/(β; Q)_n = Σ βⁿτⁿQ^{n(n−1)}/((β; Q)_n(τ; Q)_{n+1})`. -/
theorem hasSum_rf0 {Q β τ : ℂ} (hQ : ‖Q‖ < 1) (hτ : ‖τ‖ < 1) (hβ : ∀ n, (β; Q)_n ≠ 0) :
    HasSum (T Q β τ) (Fs Q β τ) := by
  obtain ⟨C, hC⟩ := inv_bdd hQ hβ
  have hτne := poch_tau_ne hQ hτ
  obtain ⟨Cτ, hCτ⟩ := inv_bdd hQ hτne
  obtain ⟨M, hM⟩ := pow_bdd (β := β) hQ
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  have hCτ0 : 0 ≤ Cτ := (norm_nonneg _).trans (hCτ 0)
  have hgeo := summable_geometric_of_lt_one (norm_nonneg _) hτ
  have hM0 : 0 ≤ M := (by positivity : (0 : ℝ) ≤ ‖β‖ ^ 0 * ‖Q‖ ^ (0 * (0 - 1))).trans (hM 0)
  -- bound on `T`
  have hT : ∀ n, ‖T Q β τ n‖ ≤ M * C * Cτ * ‖τ‖ ^ n := by
    intro n
    rw [T, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
      norm_pow]
    calc ‖β‖ ^ n * ‖τ‖ ^ n * ‖Q‖ ^ (n * (n - 1)) * (‖((β; Q)_n)⁻¹‖ * ‖((τ; Q)_(n + 1))⁻¹‖)
        = (‖β‖ ^ n * ‖Q‖ ^ (n * (n - 1))) * ‖((β; Q)_n)⁻¹‖ * ‖((τ; Q)_(n + 1))⁻¹‖ * ‖τ‖ ^ n := by
          ring
      _ ≤ M * C * Cτ * ‖τ‖ ^ n :=
          mul_le_mul (mul_le_mul (mul_le_mul (hM n) (hC n) (norm_nonneg _) hM0) (hCτ _)
            (norm_nonneg _) (by positivity)) le_rfl (by positivity) (by positivity)
  have hTs : Summable (T Q β τ) := Summable.of_norm_bounded (hgeo.mul_left _) hT
  -- the remainder tends to `0`
  set E := Real.exp (‖β‖ / (1 - ‖Q‖)) with hE
  have hF : ∀ N, ‖Fs Q (β * Q ^ N) (τ * Q ^ N)‖ ≤ C * E * (1 - ‖τ‖)⁻¹ := by
    intro N
    have hb : ∀ n, ‖((β * Q ^ N; Q)_n)⁻¹‖ ≤ C * E := by
      intro n
      have hsplit : (β; Q)_(N + n) = (β; Q)_N * (β * Q ^ N; Q)_n := qPochhammer_add' _ _
      have hX : (β * Q ^ N; Q)_n = (β; Q)_(N + n) / (β; Q)_N := by
        rw [hsplit]; field_simp [hβ N]
      rw [hX, inv_div, norm_div, div_eq_inv_mul, ← norm_inv]
      exact mul_le_mul (hC _) (QSeries.Analytic.BaileyAvg.norm_poch_le hQ N) (norm_nonneg _) hC0
    have hτN : ‖τ * Q ^ N‖ ≤ ‖τ‖ := by
      rw [norm_mul, norm_pow]
      exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)
    have hsum : Summable fun n ↦ C * E * ‖τ‖ ^ n := hgeo.mul_left _
    calc ‖Fs Q (β * Q ^ N) (τ * Q ^ N)‖ ≤ ∑' n, C * E * ‖τ‖ ^ n := by
          refine tsum_of_norm_bounded hsum.hasSum fun n ↦ ?_
          rw [div_eq_mul_inv, norm_mul, norm_pow, mul_comm]
          exact mul_le_mul (hb n) (pow_le_pow_left₀ (norm_nonneg _) hτN n) (by positivity)
            (by positivity)
      _ = C * E * (1 - ‖τ‖)⁻¹ := by rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg _) hτ]
  have hP : ∀ N, ‖P Q β τ N * Fs Q (β * Q ^ N) (τ * Q ^ N)‖ ≤
      M * C * Cτ * (C * E * (1 - ‖τ‖)⁻¹) * ‖τ‖ ^ N := by
    intro N
    rw [norm_mul]
    have hPN : ‖P Q β τ N‖ ≤ M * C * Cτ * ‖τ‖ ^ N := by
      rw [P, div_eq_mul_inv, mul_inv, norm_mul, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow,
        norm_pow]
      calc ‖β‖ ^ N * ‖τ‖ ^ N * ‖Q‖ ^ (N * (N - 1)) * (‖((β; Q)_N)⁻¹‖ * ‖((τ; Q)_N)⁻¹‖)
          = (‖β‖ ^ N * ‖Q‖ ^ (N * (N - 1))) * ‖((β; Q)_N)⁻¹‖ * ‖((τ; Q)_N)⁻¹‖ * ‖τ‖ ^ N := by
            ring
        _ ≤ M * C * Cτ * ‖τ‖ ^ N :=
            mul_le_mul (mul_le_mul (mul_le_mul (hM N) (hC N) (norm_nonneg _) hM0) (hCτ _)
              (norm_nonneg _) (by positivity)) le_rfl (by positivity) (by positivity)
    calc ‖P Q β τ N‖ * ‖Fs Q (β * Q ^ N) (τ * Q ^ N)‖
        ≤ (M * C * Cτ * ‖τ‖ ^ N) * (C * E * (1 - ‖τ‖)⁻¹) :=
          mul_le_mul hPN (hF N) (norm_nonneg _) ((norm_nonneg _).trans hPN)
      _ = _ := by ring
  have hlim : Tendsto (fun N ↦ P Q β τ N * Fs Q (β * Q ^ N) (τ * Q ^ N)) atTop (𝓝 0) := by
    refine squeeze_zero_norm hP ?_
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hτ).const_mul
      (M * C * Cτ * (C * E * (1 - ‖τ‖)⁻¹))
  have hpart : Tendsto (fun N ↦ ∑ n ∈ range N, T Q β τ n) atTop (𝓝 (Fs Q β τ)) := by
    have : (fun N ↦ ∑ n ∈ range N, T Q β τ n) =
        fun N ↦ Fs Q β τ - P Q β τ N * Fs Q (β * Q ^ N) (τ * Q ^ N) := by
      funext N; rw [iterate hQ hτ hβ N]; ring
    rw [this]
    simpa using (tendsto_const_nhds (x := Fs Q β τ)).sub hlim
  have h := hTs.hasSum
  rwa [tendsto_nhds_unique h.tendsto_sum_nat hpart] at h

end QSeries.Analytic.RogersFineZero
