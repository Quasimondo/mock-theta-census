module

public import MockTheta.N77AC1T330
public import QSeries.Analytic.PentagonalConjPair
public import QSeries.Identities.BaileyPairA2
import Mathlib.Tactic

/-!
# `χ₀`, `χ₁` as double sums by Bailey's transform with Garvan's conjugate pair

Over `ℂ`, `0 < ‖q‖ < 1`, with `γ_r = Σ_t pcGt q r t`,
`pcGt q r t = (−1)^t q^{r+3rt+3t(t−1)/2+4t}(1 + q^{r+1+t})` (Garvan's conjugate pair,
`QSeries.Analytic.PentConj.hasSum_conj`):

* `n77_ajc_chi0_double`: `(q; q)_∞ χ₀(q) = Σ_{r,t≥0} (1 − q)α_r · pcGt q r t`, `α = alphaA` of
  Slater's pair `βₙ = 1/(q; q)_{2n}` relative to `a = q`;
* `n77_ajc_chi1_double`: `(q; q)_∞ χ₁(q) = Σ_{r,t≥0} α′_r · pcGt q r t`, `α′ = alphaA2` of Slater's
  `A(2)`, `βₙ = 1/(q²; q)_{2n}` relative to `a = q`;

both absolutely convergent over `ℕ × ℕ` (F. G. Garvan, arXiv:1907.04803, proof of Theorem 1.1;
here with `A(2)`-type pairs for both functions).
-/

@[expose] public section

open Finset Filter Topology
open scoped QTheory

noncomputable section

namespace MockTheta.N77

open QSeries.Analytic QSeries.Analytic.PentConj QSeries.Identities.PentagonalQBinomial

variable {q : ℂ}

lemma n77_ajc_norm_binv (hq : ‖q‖ < 1) (m : ℕ) :
    ‖bInv (q; q)_m‖ ≤ (qPochhammerInf ‖q‖ ‖q‖)⁻¹ := by
  rw [binv_eq (qPochhammer_self_ne_zero hq m)]; exact norm_inv_qq_le hq m

lemma n77_ajc_norm_binv2 (hq : ‖q‖ < 1) (m : ℕ) :
    ‖bInv (q * q; q)_m‖ ≤ 2 * (qPochhammerInf ‖q‖ ‖q‖)⁻¹ := by
  have hs : (q; q)_(m + 1) = (1 - q) * (q * q; q)_m := qPochhammer_succ
  have h0 := qPochhammer_self_ne_zero hq (m + 1)
  have h2 : (q * q; q)_m ≠ 0 := by intro h; rw [h, mul_zero] at hs; exact h0 hs
  have h1q : (1 : ℂ) - q ≠ 0 := left_ne_zero_of_mul (hs ▸ h0)
  rw [binv_eq h2, show ((q * q; q)_m)⁻¹ = (1 - q) * ((q; q)_(m + 1))⁻¹ by
    rw [hs, mul_inv, ← mul_assoc, mul_inv_cancel₀ h1q, one_mul]]
  rw [norm_mul]
  have h1 : ‖1 - q‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_one]; linarith
  have := norm_inv_qq_le hq (m + 1)
  calc ‖1 - q‖ * ‖((q; q)_(m + 1))⁻¹‖ ≤ 2 * (qPochhammerInf ‖q‖ ‖q‖)⁻¹ := by gcongr

/-- Absolute convergence of the double series of Bailey's transform for `δ_n = qⁿ(q; q)_n`. -/
lemma n77_ajc_summable_bailey (hq : ‖q‖ < 1) {α : ℕ → ℂ} {C : ℝ} (hα : ∀ r, ‖α r‖ ≤ C) :
    Summable fun p : ℕ × ℕ ↦ α p.1 * (q ^ (p.1 + p.2) * (q; q)_(p.1 + p.2) *
      bInv (q; q)_p.2 * bInv (q * q; q)_(2 * p.1 + p.2)) := by
  set c := (qPochhammerInf ‖q‖ ‖q‖)⁻¹
  set E := Real.exp (‖q‖ / (1 - ‖q‖))
  have hC : 0 ≤ C := (norm_nonneg _).trans (hα 0)
  refine Summable.of_norm_bounded ((Summable.mul_of_nonneg
    (summable_geometric_of_lt_one (norm_nonneg q) hq)
    (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun _ ↦ by positivity)
    (fun _ ↦ by positivity)).mul_left (C * E * c * (2 * c))) fun p ↦ ?_
  simp only [norm_mul, norm_pow, pow_add]
  have h1 := n77_ajc_norm_binv hq p.2
  have h2 := n77_ajc_norm_binv2 hq (2 * p.1 + p.2)
  have h3 := norm_qPochhammer_le q hq (p.1 + p.2)
  calc ‖α p.1‖ * (‖q‖ ^ p.1 * ‖q‖ ^ p.2 * ‖(q; q)_(p.1 + p.2)‖ * ‖bInv (q; q)_p.2‖ *
        ‖bInv (q * q; q)_(2 * p.1 + p.2)‖)
      ≤ C * (‖q‖ ^ p.1 * ‖q‖ ^ p.2 * E * c * (2 * c)) := by
        have hc : 0 ≤ c := inv_nonneg.mpr (qPochhammerInf_norm_pos hq).le
        have hE : 0 ≤ E := (Real.exp_pos _).le
        gcongr
        exact hα _
    _ = _ := by ring

lemma n77_ajc_norm_alphaA (hq : ‖q‖ < 1) (r : ℕ) : ‖(1 - q) * alphaA q r‖ ≤ 2 := by
  have h1q : (1 : ℂ) - q ≠ 0 := by
    intro h0; have : ‖q‖ = 1 := by rw [show q = 1 by linear_combination -h0, norm_one]
    linarith
  have hb : ∀ e f : ℕ, ‖q ^ e * (1 - q ^ f)‖ ≤ 2 := by
    intro e f
    rw [norm_mul, norm_pow]
    have : ‖1 - q ^ f‖ ≤ 2 := by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_one, norm_pow]; linarith [pow_le_one₀ (n := f) (norm_nonneg q) hq.le]
    calc ‖q‖ ^ e * ‖1 - q ^ f‖ ≤ 1 * 2 := by
          gcongr; exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = 2 := by ring
  simp only [alphaA]
  split_ifs
  · rw [mul_div_cancel₀ _ h1q]; exact hb _ _
  · simp
  · rw [mul_neg, norm_neg, mul_div_cancel₀ _ h1q]; exact hb _ _

lemma n77_ajc_norm_alphaA2 (hq : ‖q‖ < 1) (r : ℕ) : ‖alphaA2 q r‖ ≤ 2 := by
  have hp : ∀ e : ℕ, ‖q ^ e‖ ≤ 1 := fun e ↦ by
    rw [norm_pow]; exact pow_le_one₀ (norm_nonneg q) hq.le
  simp only [alphaA2]
  split_ifs
  · linarith [hp (6 * (r / 3) ^ 2 + r / 3)]
  · rw [norm_neg]
    refine (norm_add_le _ _).trans ?_
    linarith [hp (6 * (r / 3) ^ 2 + 5 * (r / 3) + 1), hp (6 * (r / 3) ^ 2 + 7 * (r / 3) + 2)]
  · linarith [hp (6 * (r / 3) ^ 2 + 11 * (r / 3) + 5)]

lemma n77_ajc_norm_pcGt (hq : ‖q‖ < 1) (n t : ℕ) :
    ‖pcGt q n t‖ ≤ 2 * (‖q‖ ^ n * ‖q‖ ^ t) := by
  simp only [pcGt, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
  have h1 : ‖q‖ ^ (n + 3 * n * t + 3 * t.choose 2 + 4 * t) ≤ ‖q‖ ^ n * ‖q‖ ^ t := by
    rw [← pow_add]; exact pow_le_pow_of_le_one (norm_nonneg _) hq.le (by omega)
  have h2 : ‖1 + q ^ (n + 1 + t)‖ ≤ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_pow]
    linarith [pow_le_one₀ (n := n + 1 + t) (norm_nonneg q) hq.le]
  calc ‖q‖ ^ (n + 3 * n * t + 3 * t.choose 2 + 4 * t) * ‖1 + q ^ (n + 1 + t)‖
      ≤ (‖q‖ ^ n * ‖q‖ ^ t) * 2 := by gcongr
    _ = _ := by ring

/-- From `Σ_r α_r·(1 − q)γ_r/(q; q)_∞ = S` to the double series `Σ_{r,t} α_r·pcGt q r t`. -/
lemma n77_ajc_double_of {α : ℕ → ℂ} {C : ℝ} {T : ℂ} (hq : ‖q‖ < 1) (hα : ∀ r, ‖α r‖ ≤ C)
    (h : HasSum (fun r ↦ α r * ((1 - q) * ((q; q)_∞)⁻¹ * pcG q r)) T) :
    HasSum (fun p : ℕ × ℕ ↦ α p.1 * pcGt q p.1 p.2) ((q; q)_∞ * T / (1 - q)) := by
  have hQ := qPochhammerInf_self_ne_zero hq
  have h1q : (1 : ℂ) - q ≠ 0 := by
    intro h0; have : ‖q‖ = 1 := by rw [show q = 1 by linear_combination -h0, norm_one]
    linarith
  have hC : 0 ≤ C := (norm_nonneg _).trans (hα 0)
  have hs : Summable fun p : ℕ × ℕ ↦ α p.1 * pcGt q p.1 p.2 := by
    refine Summable.of_norm_bounded ((Summable.mul_of_nonneg
      (summable_geometric_of_lt_one (norm_nonneg q) hq)
      (summable_geometric_of_lt_one (norm_nonneg q) hq) (fun _ ↦ by positivity)
      (fun _ ↦ by positivity)).mul_left (C * 2)) fun p ↦ ?_
    rw [norm_mul]
    calc ‖α p.1‖ * ‖pcGt q p.1 p.2‖ ≤ C * (2 * (‖q‖ ^ p.1 * ‖q‖ ^ p.2)) := by
          gcongr
          · exact hα _
          · exact n77_ajc_norm_pcGt hq _ _
      _ = _ := by ring
  have h2 := hs.hasSum.prod_fiberwise fun r ↦ (summable_pcGt hq r).hasSum.mul_left (α r)
  have h3 := h.mul_left ((q; q)_∞ / (1 - q))
  have e : (fun r ↦ (q; q)_∞ / (1 - q) * (α r * ((1 - q) * ((q; q)_∞)⁻¹ * pcG q r))) =
      fun r ↦ α r * ∑' t, pcGt q r t := by
    ext r; simp only [pcG]; field_simp
  rw [e] at h3
  have h5 := h2.unique h3
  rw [show (q; q)_∞ * T / (1 - q) = ∑' p : ℕ × ℕ, α p.1 * pcGt q p.1 p.2 by rw [h5]; ring]
  exact hs.hasSum

/-- **`(q; q)_∞χ₀` as a double series**: `Σ_{r,t≥0} (1 − q)α_r · pcGt q r t`. -/
theorem n77_ajc_chi0_double (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ (1 - q) * alphaA q p.1 * pcGt q p.1 p.2)
      (qPochhammerInf q q * n77_ac1_chi0 q) := by
  have hk := qPochhammer_self_ne_zero hq
  have h1q : (1 : ℂ) - q ≠ 0 := by
    intro h0; have : ‖q‖ = 1 := by rw [show q = 1 by linear_combination -h0, norm_one]
    linarith
  have hb : ∀ r, ‖alphaA q r‖ ≤ 2 / ‖1 - q‖ := fun r ↦ by
    rw [le_div_iff₀ (norm_pos_iff.mpr h1q), mul_comm, ← norm_mul]; exact n77_ajc_norm_alphaA hq r
  have hS := (n77_ajc_summable_bailey hq hb).hasSum
  obtain ⟨h1, h2⟩ := hasSum_bailey_transform (δ := fun n ↦ q ^ n * (q; q)_n)
    (baileyPairA q hk) hS fun r ↦ hasSum_conj hq0 hq r
  have hchi : n77_ac1_chi0 q = ∑' p : ℕ × ℕ, alphaA q p.1 * (q ^ (p.1 + p.2) *
      (q; q)_(p.1 + p.2) * bInv (q; q)_p.2 * bInv (q * q; q)_(2 * p.1 + p.2)) := by
    rw [← h2.tsum_eq, n77_ac1_chi0]
    refine tsum_congr fun n ↦ ?_
    have hsplit : (q; q)_(2 * n) = (q; q)_n * (q ^ (n + 1); q)_n := by
      rw [two_mul, qPochhammer_add', pow_succ']
    have h3 : (q ^ (n + 1); q)_n ≠ 0 := by
      intro h0; apply hk (2 * n); rw [hsplit, h0, mul_zero]
    rw [hsplit]
    field_simp [hk n]
  have h1' : HasSum (fun r ↦ (1 - q) * alphaA q r * ((1 - q) * ((q; q)_∞)⁻¹ * pcG q r))
      ((1 - q) * ∑' p : ℕ × ℕ, alphaA q p.1 * (q ^ (p.1 + p.2) *
      (q; q)_(p.1 + p.2) * bInv (q; q)_p.2 * bInv (q * q; q)_(2 * p.1 + p.2))) :=
    (h1.mul_left (1 - q)).congr_fun fun r ↦ by ring
  have h4 := n77_ajc_double_of hq (α := fun r ↦ (1 - q) * alphaA q r)
    (n77_ajc_norm_alphaA hq) h1'
  rw [hchi]
  convert h4 using 1
  field_simp

/-- **`(q; q)_∞χ₁` as a double series**: `Σ_{r,t≥0} α′_r · pcGt q r t`, `α′ = alphaA2`. -/
theorem n77_ajc_chi1_double (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    HasSum (fun p : ℕ × ℕ ↦ alphaA2 q p.1 * pcGt q p.1 p.2)
      (qPochhammerInf q q * n77_ac1_chi1 q) := by
  have hk := qPochhammer_self_ne_zero hq
  have h1q : (1 : ℂ) - q ≠ 0 := by
    intro h0; have : ‖q‖ = 1 := by rw [show q = 1 by linear_combination -h0, norm_one]
    linarith
  have hS := (n77_ajc_summable_bailey hq (n77_ajc_norm_alphaA2 hq)).hasSum
  obtain ⟨h1, h2⟩ := hasSum_bailey_transform (δ := fun n ↦ q ^ n * (q; q)_n)
    (baileyPairA2 q hk) hS fun r ↦ hasSum_conj hq0 hq r
  have hchi : (1 - q) * n77_ac1_chi1 q = ∑' p : ℕ × ℕ, alphaA2 q p.1 * (q ^ (p.1 + p.2) *
      (q; q)_(p.1 + p.2) * bInv (q; q)_p.2 * bInv (q * q; q)_(2 * p.1 + p.2)) := by
    rw [← h2.tsum_eq, n77_ac1_chi1, ← tsum_mul_left]
    refine tsum_congr fun n ↦ ?_
    have hsplit : (q; q)_(2 * n + 1) = (q; q)_n * (q ^ (n + 1); q)_(n + 1) := by
      rw [show 2 * n + 1 = n + (n + 1) by ring, qPochhammer_add', pow_succ']
    have hs2 : (q; q)_(2 * n + 1) = (1 - q) * (q * q; q)_(2 * n) := qPochhammer_succ
    have h3 : (q ^ (n + 1); q)_(n + 1) ≠ 0 := by
      intro h0; apply hk (2 * n + 1); rw [hsplit, h0, mul_zero]
    have h5 : (q * q; q)_(2 * n) ≠ 0 := by
      intro h0; apply hk (2 * n + 1); rw [hs2, h0, mul_zero]
    have h6 : (q ^ (n + 1); q)_(n + 1) = (1 - q) * (q * q; q)_(2 * n) / (q; q)_n := by
      rw [← hs2, hsplit]; field_simp [hk n]
    rw [h6]
    field_simp [hk n]
  have h4 := n77_ajc_double_of hq (n77_ajc_norm_alphaA2 hq) h1
  convert h4 using 1
  rw [← hchi]
  field_simp

end MockTheta.N77
