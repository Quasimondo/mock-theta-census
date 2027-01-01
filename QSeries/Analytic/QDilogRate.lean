module

public import QSeries.Analytic.QDilogTangent
public import QSeries.Analytic.RootQBinomReal
import Mathlib.Tactic

/-!
# Exponential rates of real Gaussian binomials and Pochhammer symbols

For `0 < Q < 1`, `ε = −log Q`, `ν ≥ 1` and `u = εν ∈ [u₀, u₁]` (`0 < u₀`), with
`Φ = qdPhi`, `G = qdG u₀ u₁` of `QSeries.Analytic.QDilogTangent`:

* `qChoose_le_exp_qdG`: `[A + C; A]_Q ≤ exp(ν·G(A/ν, C/ν))` (uses that `Φ(t)/t` is monotone);
* `qChoose_le_exp_tangent`: with the tangent plane of `G` at `(a*, c*)`,
  `[A + C; A]_Q ≤ exp(ν·G(a*, c*) + G_a·(A − a*ν) + G_c·(C − c*ν))`, `G_a, G_c ≥ 0`
  (`qdGa_nonneg`, `qdGc_nonneg`);
* `qPoch_le_rate`: `(Q; Q)_ν ≤ (ν/u₀)·e^{1 + u₁/4}·exp(ν·Φ(u₁)/u₁)`;
* without an interval: `qPoch_le_small`: `(Q; Q)_ν ≤ (εν)^ν`, and
  `qChoose_le_exp_pi`: `[A + C; A]_Q ≤ exp(π²/(6ε))`; `qChoose_le_two_pow`: `≤ 2^{A + C}`.
-/

@[expose] public section

open Finset Real
open scoped QTheory

noncomputable section

namespace QSeries.Analytic

/-- `(Φ(u(a + c)) − Φ(ua) − Φ(uc))/u ≤ G(a, c)` for `u ∈ [u₀, u₁]`. -/
lemma qdPhi_rate_le_qdG {u₀ u u₁ a c : ℝ} (h0 : 0 < u₀) (hu0 : u₀ ≤ u) (hu1 : u ≤ u₁)
    (ha : 0 ≤ a) (hc : 0 ≤ c) :
    (qdPhi (u * (a + c)) - qdPhi (u * a) - qdPhi (u * c)) / u ≤ qdG u₀ u₁ a c := by
  have hu : 0 < u := h0.trans_le hu0
  have h1 : 0 < u₁ := hu.trans_le hu1
  -- `Φ(u s)/u ≤ Φ(u₁ s)/u₁` and `−Φ(u s)/u ≤ −Φ(u₀ s)/u₀` for `s ≥ 0`
  have key : ∀ {v w s : ℝ}, 0 < v → v ≤ w → 0 ≤ s → qdPhi (v * s) / v ≤ qdPhi (w * s) / w := by
    intro v w s hv hvw hs
    rcases hs.eq_or_lt with rfl | hs'
    · simp [qdPhi_zero]
    have hw : 0 < w := hv.trans_le hvw
    have := qdPhi_div_mono (s := v * s) (t := w * s) (by positivity)
      (mul_le_mul_of_nonneg_right hvw hs)
    have e1 : qdPhi (v * s) / v = s * (qdPhi (v * s) / (v * s)) := by field_simp
    have e2 : qdPhi (w * s) / w = s * (qdPhi (w * s) / (w * s)) := by field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_left this hs
  have k1 := key hu hu1 (add_nonneg ha hc)
  have k2 := key h0 hu0 ha
  have k3 := key h0 hu0 hc
  rw [qdG, sub_div, sub_div]
  linarith

/-- `[A + C; A]_Q ≤ exp(ν·G(A/ν, C/ν))` for `u = εν ∈ [u₀, u₁]`. -/
theorem qChoose_le_exp_qdG {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) {ν : ℕ} (hν : 1 ≤ ν)
    {u₀ u₁ : ℝ} (h0 : 0 < u₀) (hu0 : u₀ ≤ -log Q * ν) (hu1 : -log Q * ν ≤ u₁) (A C : ℕ) :
    qChoose Q (A + C) A ≤ exp (ν * qdG u₀ u₁ (A / ν) (C / ν)) := by
  refine (qChoose_le_exp_qdPhi hQ0 hQ1 A C).trans (exp_le_exp.2 ?_)
  set ε := -log Q
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
  have hε : 0 < ε := neg_pos.2 (log_neg hQ0 hQ1)
  have h := qdPhi_rate_le_qdG (a := A / ν) (c := C / ν) h0 hu0 hu1 (by positivity) (by positivity)
  have e1 : ε * ν * ((A : ℝ) / ν + C / ν) = ε * (A + C) := by field_simp
  have e2 : ε * ν * ((A : ℝ) / ν) = ε * A := by field_simp
  have e3 : ε * ν * ((C : ℝ) / ν) = ε * C := by field_simp
  rw [e1, e2, e3] at h
  have := mul_le_mul_of_nonneg_left h hν'.le
  rw [show (ν : ℝ) * ((qdPhi (ε * (A + C)) - qdPhi (ε * A) - qdPhi (ε * C)) / (ε * ν)) =
    (qdPhi (ε * (A + C)) - qdPhi (ε * A) - qdPhi (ε * C)) / ε by field_simp] at this
  exact this

lemma qdGa_nonneg {u₀ u₁ a c : ℝ} (h0 : 0 < u₀) (h01 : u₀ ≤ u₁) (ha : 0 < a) (hc : 0 ≤ c) :
    0 ≤ qdGa u₀ u₁ a c := by
  rw [qdGa, sub_nonneg]
  exact qdLog_mono (by positivity) (by nlinarith)

lemma qdGc_nonneg {u₀ u₁ a c : ℝ} (h0 : 0 < u₀) (h01 : u₀ ≤ u₁) (ha : 0 ≤ a) (hc : 0 < c) :
    0 ≤ qdGc u₀ u₁ a c := by
  rw [qdGc, sub_nonneg]
  exact qdLog_mono (by positivity) (by nlinarith)

/-- **The tangent-plane bound**: `[A + C; A]_Q ≤ exp(ν·G(a*, c*) + G_a·(A − a*ν) + G_c·(C − c*ν))`
for `u = εν ∈ [u₀, u₁]`, `a*, c* > 0`. -/
theorem qChoose_le_exp_tangent {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) {ν : ℕ} (hν : 1 ≤ ν)
    {u₀ u₁ : ℝ} (h0 : 0 < u₀) (hu0 : u₀ ≤ -log Q * ν) (hu1 : -log Q * ν ≤ u₁) {a₀ c₀ : ℝ}
    (ha₀ : 0 < a₀) (hc₀ : 0 < c₀) (A C : ℕ) :
    qChoose Q (A + C) A ≤ exp (ν * qdG u₀ u₁ a₀ c₀ + qdGa u₀ u₁ a₀ c₀ * (A - a₀ * ν) +
      qdGc u₀ u₁ a₀ c₀ * (C - c₀ * ν)) := by
  refine (qChoose_le_exp_qdG hQ0 hQ1 hν h0 hu0 hu1 A C).trans (exp_le_exp.2 ?_)
  have hν' : (0 : ℝ) < ν := by exact_mod_cast hν
  have h01 : u₀ ≤ u₁ := hu0.trans hu1
  have h := qdG_tangent (a := A / ν) (c := C / ν) h0 h01 ha₀ hc₀ (by positivity) (by positivity)
  have := mul_le_mul_of_nonneg_left h hν'.le
  have e : (ν : ℝ) * (qdG u₀ u₁ a₀ c₀ + qdGa u₀ u₁ a₀ c₀ * (A / ν - a₀) +
      qdGc u₀ u₁ a₀ c₀ * (C / ν - c₀)) = ν * qdG u₀ u₁ a₀ c₀ + qdGa u₀ u₁ a₀ c₀ * (A - a₀ * ν) +
      qdGc u₀ u₁ a₀ c₀ * (C - c₀ * ν) := by field_simp
  linarith

/-- `(Q; Q)_ν ≤ (ν/u₀)·e^{1 + u₁/4}·exp(ν·Φ(u₁)/u₁)` for `u = εν ∈ [u₀, u₁]`, `ν ≥ 1`. -/
theorem qPoch_le_rate {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) {ν : ℕ} (hν : 1 ≤ ν)
    {u₀ u₁ : ℝ} (h0 : 0 < u₀) (hu0 : u₀ ≤ -log Q * ν) (hu1 : -log Q * ν ≤ u₁) :
    ∏ j ∈ range ν, (1 - Q ^ (j + 1)) ≤
      ν / u₀ * exp (1 + u₁ / 4) * exp (ν * (qdPhi u₁ / u₁)) := by
  refine (qPoch_le_exp_qdPhi hQ0 hQ1 ν).trans ?_
  set ε := -log Q
  have hν' : (1 : ℝ) ≤ ν := by exact_mod_cast hν
  have hε : 0 < ε := neg_pos.2 (log_neg hQ0 hQ1)
  have hu : 0 < ε * ν := by positivity
  have hεu1 : ε ≤ u₁ := le_trans (by nlinarith) hu1
  -- the main part
  have h1 : qdPhi (ε * ν) / ε ≤ ν * (qdPhi u₁ / u₁) := by
    have := qdPhi_div_mono hu hu1
    have e : qdPhi (ε * ν) / ε = ν * (qdPhi (ε * ν) / (ε * ν)) := by field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left this (by linarith)
  -- the correction `−Φ(ε)/ε ≤ −log ε + 1 + ε/4`
  have h2 : -qdPhi ε / ε ≤ log (ν / u₀) + (1 + u₁ / 4) := by
    have hg := qdPhi_ge hε.le
    have : -qdPhi ε / ε ≤ -log ε + 1 + ε / 4 := by
      rw [div_le_iff₀ hε]; nlinarith
    have hl : -log ε ≤ log (ν / u₀) := by
      rw [← log_inv]
      apply log_le_log (by positivity)
      rw [le_div_iff₀ h0, inv_mul_eq_div, div_le_iff₀ hε]
      linarith
    linarith
  have hsplit : (qdPhi (ε * ν) - qdPhi ε) / ε = qdPhi (ε * ν) / ε + -qdPhi ε / ε := by ring
  have hpos : 0 < (ν : ℝ) / u₀ := by positivity
  rw [hsplit]
  calc exp (qdPhi (ε * ν) / ε + -qdPhi ε / ε)
      ≤ exp (ν * (qdPhi u₁ / u₁) + (log (ν / u₀) + (1 + u₁ / 4))) := exp_le_exp.2 (by linarith)
    _ = ν / u₀ * exp (1 + u₁ / 4) * exp (ν * (qdPhi u₁ / u₁)) := by
        rw [exp_add, exp_add, exp_log hpos]; ring

/-- `(Q; Q)_ν ≤ (εν)^ν`, `ε = −log Q`. -/
theorem qPoch_le_small {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q ≤ 1) (ν : ℕ) :
    ∏ j ∈ range ν, (1 - Q ^ (j + 1)) ≤ (-log Q * ν) ^ ν := by
  have hc : (-log Q * ν) ^ ν = ∏ _j ∈ range ν, (-log Q * ν) := by
    rw [prod_const, card_range]
  rw [hc]
  refine Finset.prod_le_prod₀ (fun j _ ↦ ?_) fun j hj ↦ ?_
  · rw [sub_nonneg]; exact pow_le_one₀ hQ0.le hQ1
  · have hε : 0 ≤ -log Q := neg_nonneg.2 (log_nonpos hQ0.le hQ1)
    have hQe : Q ^ (j + 1) = exp (-(-log Q * ((j : ℝ) + 1))) := by
      rw [neg_mul, neg_neg, mul_comm, ← log_rpow hQ0, exp_log (by positivity)]
      norm_cast
    rw [hQe]
    have := add_one_le_exp (-(-log Q * ((j : ℝ) + 1)))
    have hj : (j : ℝ) + 1 ≤ ν := by exact_mod_cast mem_range.1 hj
    nlinarith

/-- `[A + C; A]_Q ≤ exp(π²/(6ε))`, `ε = −log Q`. -/
theorem qChoose_le_exp_pi {Q : ℝ} (hQ0 : 0 < Q) (hQ1 : Q < 1) (A C : ℕ) :
    qChoose Q (A + C) A ≤ exp (π ^ 2 / 6 / (-log Q)) := by
  refine (qChoose_le_exp_qdPhi hQ0 hQ1 A C).trans (exp_le_exp.2 ?_)
  have hε : 0 < -log Q := neg_pos.2 (log_neg hQ0 hQ1)
  apply div_le_div_of_nonneg_right _ hε.le
  have hB := qdPhi_add_sub (A := -log Q * A) (C := -log Q * C) (by positivity) (by positivity)
  rw [show -log Q * ((A : ℝ) + C) = -log Q * A + -log Q * C by ring]
  refine hasSum_le (fun r ↦ ?_) hB hasSum_inv_succ_sq
  have h1 : 0 ≤ 1 - exp (-(((r : ℝ) + 1) * (-log Q * A))) := by
    rw [sub_nonneg, exp_le_one_iff, neg_nonpos]; positivity
  have h2 : 0 ≤ 1 - exp (-(((r : ℝ) + 1) * (-log Q * C))) := by
    rw [sub_nonneg, exp_le_one_iff, neg_nonpos]; positivity
  have h1' : 1 - exp (-(((r : ℝ) + 1) * (-log Q * A))) ≤ 1 := by
    linarith [exp_pos (-(((r : ℝ) + 1) * (-log Q * A)))]
  have h2' : 1 - exp (-(((r : ℝ) + 1) * (-log Q * C))) ≤ 1 := by
    linarith [exp_pos (-(((r : ℝ) + 1) * (-log Q * C)))]
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith

/-- `[A + C; A]_Q ≤ 2^{A + C}` for `0 ≤ Q ≤ 1`. -/
theorem qChoose_le_two_pow {Q : ℝ} (hQ0 : 0 ≤ Q) (hQ1 : Q ≤ 1) (A C : ℕ) :
    qChoose Q (A + C) A ≤ 2 ^ (A + C) := by
  refine ((qChoose_real_le_choose hQ0 hQ1 (A + C) A).2).trans ?_
  exact_mod_cast Nat.choose_le_two_pow (A + C) A

end QSeries.Analytic
