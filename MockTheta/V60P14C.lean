module

public import QSeries.Analytic.EulerExpansion
public import MockTheta.Theorem32
import Mathlib.Tactic

/-!
# Lemma P14 of v60 over `ℂ`

For `|p| < 1` and `|c_m| ≤ C·Rᵐ`:
`(−p;p)∞·Σ_{m≥0} c_m·p^{m(m+1)/2}/(p²;p²)_m = Σ_{N≥0} p^{N(N+1)/2}·G_N/(p;p)_N`,
`G_N = Σ_{m=0}^{N} [N; m]·c_m`. The proof is v60's: `(p²;p²)_m = (p;p)_m(−p;p)_m`, Euler's
identity for `(−p^{m+1};p)∞` (`QSeries.Analytic.hasSum_qPochhammerInf_euler'`), and the
regrouping of the absolutely convergent double series by `N = m + k`. The formal counterpart is
`MockTheta.PropN.lemmaP14`.
-/

@[expose] public section

open Finset Filter
open scoped QTheory

namespace MockTheta.V60C

open QSeries.Analytic

variable {p : ℂ}

lemma cqPoch_sq (p : ℂ) (m : ℕ) :
    qPochhammer (p ^ 2) (p ^ 2) m = qPochhammer p p m * qPochhammer (-p) p m := by
  induction m with
  | zero => simp [qPochhammer]
  | succ m ih =>
    simp only [qPochhammer, prod_range_succ] at ih ⊢
    rw [ih]
    ring

lemma cqPoch_neg_ne (hp : ‖p‖ < 1) (m : ℕ) : qPochhammer (-p) p m ≠ 0 := by
  rw [qPochhammer, prod_ne_zero_iff]
  intro i _ h
  have h1 : p * p ^ i = -1 := by linear_combination h
  have h2 : ‖p * p ^ i‖ < 1 := by
    rw [← pow_succ']; rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hp (by omega)
  rw [h1, norm_neg, norm_one] at h2
  exact lt_irrefl _ h2

lemma chooseE (m k : ℕ) :
    (m + k + 1).choose 2 = (m + 1).choose 2 + k.choose 2 + (m + 1) * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by ring, choose_two_succ' (m + k + 1), ih,
      choose_two_succ' k]
    ring

/-- **Lemma P14** (v60): for `|p| < 1` and `|c_m| ≤ C·Rᵐ`, the series
`Σ_m c_m·p^{m(m+1)/2}/(p²;p²)_m` converges, and
`(−p;p)∞·Σ_{m≥0} c_m·p^{m(m+1)/2}/(p²;p²)_m = Σ_{N≥0} p^{N(N+1)/2}·G_N/(p;p)_N` with
`G_N = Σ_{m=0}^{N} [N; m]·c_m`.

Scope: over `ℂ`; `[N; m]` is `qChoose p N m`, `m(m+1)/2` is `(m+1).choose 2`; the sum over `N`
is a `HasSum`.
[formalises: v60 Lemma P14] -/
theorem lemmaP14 (hp : ‖p‖ < 1) (c : ℕ → ℂ) {C R : ℝ} (hc : ∀ m, ‖c m‖ ≤ C * R ^ m) :
    Summable (fun m : ℕ ↦ c m * p ^ ((m + 1).choose 2) / qPochhammer (p ^ 2) (p ^ 2) m) ∧
    HasSum (fun N : ℕ ↦ p ^ ((N + 1).choose 2) *
        (∑ m ∈ range (N + 1), qChoose p N m * c m) / qPochhammer p p N)
      (qPochhammerInf (-p) p *
        ∑' m : ℕ, c m * p ^ ((m + 1).choose 2) / qPochhammer (p ^ 2) (p ^ 2) m) := by
  have hP : ∀ k, qPochhammer p p k ≠ 0 := qPochhammer_self_ne_zero hp
  have hM := cqPoch_neg_ne hp
  have hA : qPochhammerInf (-p) p ≠ 0 := qPochhammerInf_ne_zero _ hp fun i h ↦ by
    have := cqPoch_neg_ne hp (i + 1)
    rw [qPochhammer, prod_ne_zero_iff] at this
    exact this i (mem_range.mpr (by omega)) (by rw [h, sub_self])
  set A := qPochhammerInf (-p) p
  have hch : ∀ m, (m + 1).choose 2 = m.choose 2 + m := choose_two_succ'
  set f : ℕ × ℕ → ℂ := fun x ↦
    c x.1 * p ^ ((x.1 + x.2 + 1).choose 2) / (qPochhammer p p x.1 * qPochhammer p p x.2)
    with hf
  -- the double series converges absolutely
  set ρ : ℝ := max ‖p‖ (1 / 2)
  have hρ0 : 0 < ρ := lt_max_of_lt_right (by norm_num)
  have hρ1 : ρ < 1 := max_lt hp (by norm_num)
  set δ := qPochhammerInf ‖p‖ ‖p‖
  have hδ : 0 < δ := qPochhammerInf_norm_pos hp
  have hD : Summable f := by
    have hs := ((summable_pow_choose_two_mul_pow hρ0 hρ1 |R|).mul_left (|C| / δ)).mul_of_nonneg
      ((summable_pow_choose_two_mul_pow hρ0 hρ1 1).div_const δ) (fun m ↦ by positivity)
      (fun k ↦ by positivity)
    refine hs.of_norm_bounded fun x ↦ ?_
    have h1 := qPochhammerInf_norm_le_norm_qPochhammer hp x.1
    have h2 := qPochhammerInf_norm_le_norm_qPochhammer hp x.2
    have hcx : ‖c x.1‖ ≤ |C| * |R| ^ x.1 :=
      (hc x.1).trans ((le_abs_self _).trans (by rw [abs_mul, abs_pow]))
    have hpow : ‖p‖ ^ ((x.1 + x.2 + 1).choose 2) ≤ ρ ^ x.1.choose 2 * ρ ^ x.2.choose 2 := by
      rw [← pow_add]
      refine (pow_le_pow_left₀ (norm_nonneg _) (le_max_left _ _) _).trans
        (pow_le_pow_of_le_one hρ0.le hρ1.le ?_)
      rw [chooseE, hch]; omega
    simp only [hf, norm_div, norm_mul, norm_pow, one_pow, mul_one]
    rw [div_le_iff₀ (mul_pos (hδ.trans_le h1) (hδ.trans_le h2))]
    calc ‖c x.1‖ * ‖p‖ ^ (x.1 + x.2 + 1).choose 2
        ≤ (|C| * |R| ^ x.1) * (ρ ^ x.1.choose 2 * ρ ^ x.2.choose 2) :=
          mul_le_mul hcx hpow (by positivity) (by positivity)
      _ = |C| / δ * (ρ ^ x.1.choose 2 * |R| ^ x.1) * (ρ ^ x.2.choose 2 / δ) * (δ * δ) := by
          field_simp
      _ ≤ _ := by gcongr
  -- the sums over `k`, by Euler's identity
  have hI : ∀ m : ℕ, HasSum (fun k ↦ f (m, k))
      (A * (c m * p ^ ((m + 1).choose 2) / qPochhammer (p ^ 2) (p ^ 2) m)) := by
    intro m
    have hE := (hasSum_qPochhammerInf_euler' hp (-(p * p ^ m))).mul_left
      (c m * p ^ ((m + 1).choose 2) / qPochhammer p p m)
    have hA' : A * (c m * p ^ ((m + 1).choose 2) / qPochhammer (p ^ 2) (p ^ 2) m) =
        c m * p ^ ((m + 1).choose 2) / qPochhammer p p m * qPochhammerInf (-(p * p ^ m)) p := by
      rw [show A = qPochhammer (-p) p m * qPochhammerInf (-p * p ^ m) p from
        qPochhammerInf_eq_qPochhammer_mul _ hp m, cqPoch_sq, neg_mul]
      have := hM m
      have := hP m
      field_simp
    rw [hA']
    convert hE using 2 with k
    have hk := hP k
    have hm := hP m
    rw [hf, eulerCoeff]
    simp only
    rw [chooseE, pow_add, pow_add, neg_pow (p * p ^ m), ← pow_succ', ← pow_mul,
      show (m + 1) * k = (m + 1) * k by rfl]
    field_simp
    ring_nf
    simp only [pow_mul', neg_one_sq, one_pow, mul_one]
  have h1 := hD.hasSum.prod_fiberwise hI
  have hS : Summable fun m : ℕ ↦ c m * p ^ ((m + 1).choose 2) / qPochhammer (p ^ 2) (p ^ 2) m := by
    have := h1.summable.mul_left A⁻¹
    simpa only [← mul_assoc, inv_mul_cancel₀ hA, one_mul] using this
  refine ⟨hS, ?_⟩
  rw [(hS.hasSum.mul_left A).unique h1]
  -- regroup by `N = m + k`
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun N ↦ Finset.hasSum (antidiagonal N) fun x ↦ f x
  convert h2 using 2 with N
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m k ↦ f (m, k)), mul_sum, sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  have hmN : m ≤ N := by omega
  rw [hf, qChoose_eq_div (fun k ↦ hP k) hmN]
  simp only
  rw [show m + (N - m) = N by omega]
  have := hP m
  have := hP (N - m)
  have := hP N
  field_simp

end MockTheta.V60C
