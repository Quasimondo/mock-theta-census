module

public import QSeries.Analytic.LaurentEvalInv
public import RogersRamanujan.NumberTheory.QTheory.RogersRamanujan
public import RogersRamanujan.NumberTheory.QTheory.Nonarchimedean
public import RogersRamanujan.Topology.Algebra.TopologicallyNilpotent
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan sums over a complete normed field, in Bailey form

For `‖Q‖ < 1` in a complete normed field, with the Bailey pairs `αt₁`, `αt₂` of RogersRamanujan
(`αt₁ Q r = Q^{r²}·(−1)^r Q^{r(r−1)/2}(1 + Q^r)` for `r ≥ 1`,
`αt₂ Q r = (−1)^r Q^{r²+r+r(r−1)/2}(1 + Q + ⋯ + Q^{2r})`):

* `hasSum_rr_first_bailey`: `G(Q) = Σ_j Q^{j²}/(Q; Q)_j = (Q; Q)_∞⁻¹ Σ_r Q^{r²} αt₁ Q r`,
  and `|Σ_r Q^{r²} αt₁ Q r| ≤ 2/(1 − ‖Q‖)`;
* `hasSum_rr_second_bailey`:
  `H(Q) = Σ_j Q^{j²+j}/(Q; Q)_j = (1 − Q)(Q; Q)_∞⁻¹ Σ_r Q^r Q^{r²} αt₂ Q r`, and
  `|Σ_r Q^r Q^{r²} αt₂ Q r| ≤ 1/(1 − ‖Q‖)²`;
* `norm_rr_first_le`, `norm_rr_second_le`: `|G(Q)| ≤ 2/((1 − ‖Q‖)|(Q; Q)_∞|)` and
  `|H(Q)| ≤ 2/((1 − ‖Q‖)²|(Q; Q)_∞|)`.

The identities are Bailey's lemma in `𝕜⸨X⸩` (`Bailey.qBaileyLemma_limit'_hasSum`, the step of the
Rogers–Ramanujan identities before the Jacobi triple product), evaluated at `Q` with `LEv`.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped LaurentSeries QTheory

namespace QSeries.Analytic

open QSeries.Identities RogersRamanujan Bailey

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- In `K⸨X⸩`, `bInv f = f⁻¹` for `f ≠ 0`. -/
lemma laurent_bInv_eq_inv {K : Type*} [Field K] {f : K⸨X⸩} (hf : f ≠ 0) : bInv f = f⁻¹ := by
  rw [IsUnit.bInv_eq_inv_unit (isUnit_iff_ne_zero.mpr hf)]
  simp

lemma laurent_qPochhammer_ne_zero {K : Type*} [Field K] (n : ℕ) :
    ((HahnSeries.single 1 1 : K⸨X⸩); HahnSeries.single 1 1)_n ≠ 0 := fun h0 ↦ by
  have hvx : Valued.v (HahnSeries.single 1 1 : K⸨X⸩) ≤ exp (-1) := v_single_one_le
  have := valuation_qPochhammer (hvx.trans_lt exp_neg_one_lt_one)
    (hvx.trans exp_neg_one_lt_one.le) n
  rw [h0, map_zero] at this
  exact zero_ne_one this

/-- The terms `x^{r²} αt₁ x r` evaluated at `Q`. -/
lemma LEv.rr_alpha_one {Q : 𝕜} (hQ : ‖Q‖ ≤ 1) (r : ℕ) :
    LEv ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ r ^ 2 * αt₁ (HahnSeries.single 1 1 : 𝕜⸨X⸩) r) Q
      (Q ^ r ^ 2 * αt₁ Q r) (2 * ‖Q‖ ^ r) := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1
  set ρ := ‖Q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hα : LEv (α₁ x r) Q (α₁ Q r) 2 := by
    unfold α₁
    split_ifs with hr
    · exact (LEv.one Q).mono one_le_two
    · refine ((((LEv.one Q).neg.pow r).mul (LEv.X_pow Q (r.choose 2))).mul
        ((LEv.one Q).add (LEv.X_pow Q r))).mono ?_
      have h1 : ρ ^ r.choose 2 ≤ 1 := pow_le_one₀ hρ0 hQ
      have h2 : ρ ^ r ≤ 1 := pow_le_one₀ hρ0 hQ
      rw [one_pow, one_mul]
      nlinarith [pow_nonneg hρ0 (r.choose 2), pow_nonneg hρ0 r]
  refine ((LEv.X_pow Q (r ^ 2)).mul ((LEv.X_pow Q (r ^ 2)).mul hα)).mono ?_
  have h1 : ρ ^ r ^ 2 ≤ ρ ^ r := pow_le_pow_of_le_one hρ0 hQ (Nat.le_self_pow two_ne_zero r)
  have h2 : ρ ^ r ^ 2 ≤ 1 := pow_le_one₀ hρ0 hQ
  nlinarith [pow_nonneg hρ0 (r ^ 2), pow_nonneg hρ0 r]

omit [CompleteSpace 𝕜] in
/-- `[n]_x = 1 + x + ⋯ + x^{n−1}` evaluated at `Q`. -/
lemma LEv.qInt {Q : 𝕜} (hQ : ‖Q‖ < 1) (n : ℕ) :
    LEv (qInt (HahnSeries.single 1 1 : 𝕜⸨X⸩) n) Q (qInt Q n) (1 - ‖Q‖)⁻¹ := by
  set ρ := ‖Q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have h : ∀ n : ℕ, LEv (_root_.qInt (HahnSeries.single 1 1 : 𝕜⸨X⸩) n) Q (_root_.qInt Q n)
      (∑ i ∈ range n, ρ ^ i) := by
    intro n
    induction n with
    | zero => simpa using LEv.C (0 : 𝕜) Q
    | succ n ih =>
      rw [qInt_succ', qInt_succ', sum_range_succ]
      exact ih.add (LEv.X_pow Q n)
  refine (h n).mono ?_
  rw [← tsum_geometric_of_lt_one hρ0 hQ]
  exact (summable_geometric_of_lt_one hρ0 hQ).sum_le_tsum _ fun i _ ↦ pow_nonneg hρ0 i

/-- The terms `x^r x^{r²} αt₂ x r` evaluated at `Q`. -/
lemma LEv.rr_alpha_two {Q : 𝕜} (hQ : ‖Q‖ < 1) (r : ℕ) :
    LEv ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ r * (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ r ^ 2 *
        αt₂ (HahnSeries.single 1 1 : 𝕜⸨X⸩) r) Q
      (Q ^ r * Q ^ r ^ 2 * αt₂ Q r) ((1 - ‖Q‖)⁻¹ * ‖Q‖ ^ r) := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1
  set ρ := ‖Q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hc : 0 ≤ (1 - ρ)⁻¹ := inv_nonneg.2 (sub_nonneg.2 hQ.le)
  refine (((LEv.X_pow Q r).mul (LEv.X_pow Q (r ^ 2))).mul
    ((((LEv.one Q).neg.pow r).mul (LEv.X_pow Q (r ^ 2 + r + r.choose 2))).mul
      (LEv.qInt hQ (2 * r + 1)))).mono ?_
  have h1 : ρ ^ r ^ 2 ≤ 1 := pow_le_one₀ hρ0 hQ.le
  have h2 : ρ ^ (r ^ 2 + r + r.choose 2) ≤ 1 := pow_le_one₀ hρ0 hQ.le
  have h12 : ρ ^ r ^ 2 * ρ ^ (r ^ 2 + r + r.choose 2) ≤ 1 :=
    (mul_le_mul h1 h2 (pow_nonneg hρ0 _) zero_le_one).trans (mul_one (1 : ℝ)).le
  calc ρ ^ r * ρ ^ r ^ 2 * (1 ^ r * ρ ^ (r ^ 2 + r + r.choose 2) * (1 - ρ)⁻¹)
      = (1 - ρ)⁻¹ * ρ ^ r * (ρ ^ r ^ 2 * ρ ^ (r ^ 2 + r + r.choose 2)) := by ring
    _ ≤ (1 - ρ)⁻¹ * ρ ^ r * 1 :=
        mul_le_mul_of_nonneg_left h12 (mul_nonneg hc (pow_nonneg hρ0 r))
    _ = _ := mul_one _

/-- `Σ_n ρ^n/∏_{i<n}(1 − ρ^{i+1})` converges for `0 ≤ ρ < 1`. -/
lemma summable_prod_inv_mul_pow {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Summable fun n : ℕ ↦ (∏ i ∈ range n, (1 - ρ ^ (i + 1))⁻¹) * ρ ^ n := by
  have hreal := hasSum_inv_qPochhammerInf (𝕜 := ℝ) (q := ρ) (by rwa [Real.norm_of_nonneg hρ0])
    (y := ρ) (by rwa [Real.norm_of_nonneg hρ0])
  refine hreal.summable.congr fun n ↦ ?_
  rw [qPochhammer, div_eq_mul_inv, mul_comm, ← prod_inv_distrib]
  simp only [← pow_succ']

lemma prod_inv_one_sub_pow_nonneg {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) (n : ℕ) :
    0 ≤ ∏ i ∈ range n, (1 - ρ ^ (i + 1))⁻¹ :=
  prod_nonneg fun _ _ ↦ inv_nonneg.2 (sub_nonneg.2 (pow_le_one₀ hρ0 hρ.le))

/-- **The first Rogers–Ramanujan sum in Bailey form**:
`Σ_j Q^{j²}/(Q; Q)_j = (Q; Q)_∞⁻¹ Σ_r Q^{r²} αt₁ Q r`, with `|Σ_r Q^{r²} αt₁ Q r| ≤ 2/(1 − ‖Q‖)`. -/
theorem hasSum_rr_first_bailey {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    HasSum (fun j : ℕ ↦ Q ^ j ^ 2 / (Q; Q)_j)
      ((qPochhammerInf Q Q)⁻¹ * ∑' r : ℕ, Q ^ r ^ 2 * αt₁ Q r) ∧
    ‖∑' r : ℕ, Q ^ r ^ 2 * αt₁ Q r‖ ≤ 2 / (1 - ‖Q‖) := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1 with hxdef
  have hvx : Valued.v x ≤ exp (-1) := v_single_one_le
  have hx : IsTopologicallyNilpotent x := isTopologicallyNilpotent_of_valuation_le hvx
  obtain ⟨L, h₁, h₂⟩ := qBaileyLemma_limit'_hasSum 1 x (αt₁ x) (βt x)
    (isBaileyPair_αt₁_βt <| isUnit_qPochhammer hx (by simpa)) hx (by simpa)
    (by simpa using (hx.comp <| tendsto_pow_atTop <| by grind).mul (tendsto_αt₁_zero hx))
  simp_rw [one_pow, one_mul] at h₁ h₂
  set ρ := ‖Q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hneInf : (x; x)_∞ ≠ 0 := (isUnit_qPochhammerInf hx hx).ne_zero
  have hB1 : Summable fun r : ℕ ↦ 2 * ρ ^ r := (summable_geometric_of_lt_one hρ0 hQ).mul_left 2
  obtain ⟨hL, -, -⟩ := LEv.hasSum h₁ (fun r ↦ LEv.rr_alpha_one hQ.le r) hB1
  have hβ : ∀ j, LEv (x ^ j ^ 2 * βt x j) Q (Q ^ j ^ 2 / (Q; Q)_j)
      (ρ ^ j ^ 2 * ∏ i ∈ range j, (1 - ρ ^ (i + 1))⁻¹) := fun j ↦ by
    rw [βt, laurent_bInv_eq_inv (laurent_qPochhammer_ne_zero j), div_eq_mul_inv]
    exact (LEv.X_pow Q (j ^ 2)).mul (LEv.inv_qPochhammer hQ j)
  have hB2 : Summable fun j : ℕ ↦ ρ ^ j ^ 2 * ∏ i ∈ range j, (1 - ρ ^ (i + 1))⁻¹ := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (pow_nonneg hρ0 _)
      (prod_inv_one_sub_pow_nonneg hρ0 hQ j)) (fun j ↦ ?_) (summable_prod_inv_mul_pow hρ0 hQ)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hρ0 hQ.le (Nat.le_self_pow two_ne_zero j))
      (prod_inv_one_sub_pow_nonneg hρ0 hQ j)
  obtain ⟨hR, hRs, -⟩ := LEv.hasSum h₂ hβ hB2
  obtain ⟨B, hinv⟩ := LEv.inv_qPochhammerInf hQ
  rw [laurent_bInv_eq_inv hneInf] at hR
  have hval := hR.unique (hinv.mul hL)
  rw [hval] at hRs
  refine ⟨hRs, hL.norm_le.trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hQ, div_eq_mul_inv]

/-- **The second Rogers–Ramanujan sum in Bailey form**:
`Σ_j Q^{j²+j}/(Q; Q)_j = (1 − Q)(Q; Q)_∞⁻¹ Σ_r Q^r Q^{r²} αt₂ Q r`, with
`|Σ_r Q^r Q^{r²} αt₂ Q r| ≤ 1/(1 − ‖Q‖)²`. -/
theorem hasSum_rr_second_bailey {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    HasSum (fun j : ℕ ↦ Q ^ (j ^ 2 + j) / (Q; Q)_j)
      ((1 - Q) * (qPochhammerInf Q Q)⁻¹ * ∑' r : ℕ, Q ^ r * Q ^ r ^ 2 * αt₂ Q r) ∧
    ‖∑' r : ℕ, Q ^ r * Q ^ r ^ 2 * αt₂ Q r‖ ≤ (1 - ‖Q‖)⁻¹ * (1 - ‖Q‖)⁻¹ := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1 with hxdef
  have hvx : Valued.v x ≤ exp (-1) := v_single_one_le
  have hx : IsTopologicallyNilpotent x := isTopologicallyNilpotent_of_valuation_le hvx
  obtain ⟨L, h₁, h₂⟩ := qBaileyLemma_limit'_hasSum x x (αt₂ x) (βt x)
    (isBaileyPair_αt₂_βt <| isUnit_qPochhammer hx (by simpa)) hx (hx.mul hx) <| by
    have h₁ (n : ℕ) : n ≤ n + n ^ 2 := by grind
    simpa [pow_add] using (hx.comp <| tendsto_atTop_mono h₁ tendsto_id).mul (tendsto_αt₂_zero hx)
  set ρ := ‖Q‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hneInf : (x; x)_∞ ≠ 0 := (isUnit_qPochhammerInf hx hx).ne_zero
  have hsplit : (x; x)_∞ = (1 - x) * (x * x; x)_∞ :=
    qPochhammerInf_eq_one_sub_mul_qPochhammerInf hx
  have hne1 : (1 - x : 𝕜⸨X⸩) ≠ 0 := fun h ↦ hneInf (by rw [hsplit, h, zero_mul])
  have hne2 : (x * x; x)_∞ ≠ 0 := fun h ↦ hneInf (by rw [hsplit, h, mul_zero])
  have hinv2 : bInv (x * x; x)_∞ = (1 - x) * ((x; x)_∞)⁻¹ := by
    rw [laurent_bInv_eq_inv hne2, hsplit, mul_inv, ← mul_assoc, mul_inv_cancel₀ hne1, one_mul]
  have hB1 : Summable fun r : ℕ ↦ (1 - ρ)⁻¹ * ρ ^ r :=
    (summable_geometric_of_lt_one hρ0 hQ).mul_left _
  obtain ⟨hL, -, -⟩ := LEv.hasSum h₁ (fun r ↦ LEv.rr_alpha_two hQ r) hB1
  have hβ : ∀ j, LEv (x ^ j * x ^ j ^ 2 * βt x j) Q (Q ^ (j ^ 2 + j) / (Q; Q)_j)
      (ρ ^ j * ρ ^ j ^ 2 * ∏ i ∈ range j, (1 - ρ ^ (i + 1))⁻¹) := fun j ↦ by
    rw [βt, laurent_bInv_eq_inv (laurent_qPochhammer_ne_zero j),
      show Q ^ (j ^ 2 + j) / (Q; Q)_j = Q ^ j * Q ^ j ^ 2 * ((Q; Q)_j)⁻¹ by
        rw [pow_add, div_eq_mul_inv]; ring]
    exact ((LEv.X_pow Q j).mul (LEv.X_pow Q (j ^ 2))).mul (LEv.inv_qPochhammer hQ j)
  have hB2 : Summable fun j : ℕ ↦ ρ ^ j * ρ ^ j ^ 2 * ∏ i ∈ range j, (1 - ρ ^ (i + 1))⁻¹ := by
    refine Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (mul_nonneg (pow_nonneg hρ0 _)
      (pow_nonneg hρ0 _)) (prod_inv_one_sub_pow_nonneg hρ0 hQ j)) (fun j ↦ ?_)
      (summable_prod_inv_mul_pow hρ0 hQ)
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pow_nonneg hρ0 _) (pow_le_one₀ hρ0 hQ.le))
      (prod_inv_one_sub_pow_nonneg hρ0 hQ j)
  obtain ⟨hR, hRs, -⟩ := LEv.hasSum h₂ hβ hB2
  obtain ⟨B, hinv⟩ := LEv.inv_qPochhammerInf hQ
  rw [hinv2] at hR
  have h1x : LEv (1 - x) Q (1 - Q) (1 + ρ) :=
    (LEv.one Q).sub (by simpa only [pow_one] using LEv.X_pow Q 1)
  have hval := hR.unique ((h1x.mul hinv).mul hL)
  rw [hval] at hRs
  refine ⟨hRs, hL.norm_le.trans (le_of_eq ?_)⟩
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hQ]

/-- `|G(Q)| ≤ 2/((1 − ‖Q‖)|(Q; Q)_∞|)`. -/
theorem norm_rr_first_le {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    ‖∑' j : ℕ, Q ^ j ^ 2 / (Q; Q)_j‖ ≤ ‖qPochhammerInf Q Q‖⁻¹ * (2 / (1 - ‖Q‖)) := by
  obtain ⟨h1, h2⟩ := hasSum_rr_first_bailey hQ
  rw [h1.tsum_eq, norm_mul, norm_inv]
  exact mul_le_mul_of_nonneg_left h2 (inv_nonneg.2 (norm_nonneg _))

/-- `|H(Q)| ≤ 2/((1 − ‖Q‖)²|(Q; Q)_∞|)`. -/
theorem norm_rr_second_le {Q : 𝕜} (hQ : ‖Q‖ < 1) :
    ‖∑' j : ℕ, Q ^ (j ^ 2 + j) / (Q; Q)_j‖ ≤
      ‖qPochhammerInf Q Q‖⁻¹ * (2 * ((1 - ‖Q‖)⁻¹ * (1 - ‖Q‖)⁻¹)) := by
  obtain ⟨h1, h2⟩ := hasSum_rr_second_bailey hQ
  have h3 : ‖1 - Q‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_one]
    linarith
  rw [h1.tsum_eq, norm_mul, norm_mul, norm_inv, mul_comm ‖1 - Q‖, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 (norm_nonneg _))
  exact mul_le_mul h3 h2 (norm_nonneg _) (by norm_num)

end QSeries.Analytic
