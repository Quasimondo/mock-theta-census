module

public import QSeries.Analytic.EulerExpansion
import Mathlib.Tactic

/-!
# The partial fractions of `1/(w; q)_∞`

For `0 < ‖q‖ < 1` in a complete normed field and `w ∉ {q^{−j} : j ≥ 0}`:

`Σ_{j ≥ 0} (−1)ʲq^{j(j+1)/2}/((q; q)_j(1 − wqʲ)) = (q; q)_∞/(w; q)_∞`
(`hasSum_inv_qPochhammerInf_pf`).

The proof does not use analytic continuation from `‖w‖ < 1`: the left side `F(w)` satisfies
`(1 − w)F(w) = F(wq)` (`pfSum_mul_q`; the constant terms sum to `(1; q)_∞ = 0`), so
`(w; q)_n·F(w) = F(wqⁿ) → F(0) = (q; q)_∞` by Euler's expansion of `(a; q)_∞` at `a = q`.

A consequence in the form used for double series with two Lambert denominators
(`hasSum_pf_two`): for `y ≠ 1`,

`Σ_j (−1)ʲq^{j(j+1)/2}·uqʲ/((q; q)_j(1 − uqʲ)(1 − yuqʲ))
  = (q; q)_∞·[1/(u; q)_∞ − 1/(yu; q)_∞]/(1 − y)`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology Finset

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

/-- The term `(−1)ʲq^{j(j+1)/2}/((q; q)_j(1 − wqʲ))`. -/
noncomputable def pfTerm (q w : 𝕜) (j : ℕ) : 𝕜 := eulerCoeff q j * q ^ j / (1 - w * q ^ j)

/-- `F(w) = Σ_{j ≥ 0} (−1)ʲq^{j(j+1)/2}/((q; q)_j(1 − wqʲ))`. -/
noncomputable def pfSum (q w : 𝕜) : 𝕜 := ∑' j : ℕ, pfTerm q w j

omit [CompleteSpace 𝕜] in
/-- If `wqʲ ≠ 1` for all `j ≥ 0`, the numbers `1 − wqʲ` stay away from `0`. -/
theorem exists_le_norm_one_sub_mul_pow (hq : ‖q‖ < 1) {w : 𝕜} (hw : ∀ j : ℕ, w * q ^ j ≠ 1) :
    ∃ c : ℝ, 0 < c ∧ ∀ j : ℕ, c ≤ ‖1 - w * q ^ j‖ := by
  have hlim : Tendsto (fun j : ℕ ↦ ‖1 - w * q ^ j‖) atTop (𝓝 1) := by
    have := (((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul w).const_sub 1).norm
    simpa using this
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (hlim.eventually (lt_mem_nhds (show (2⁻¹ : ℝ) < 1 by norm_num)))
  obtain ⟨j0, -, hj0⟩ := (range (N + 1)).exists_min_image (fun j ↦ ‖1 - w * q ^ j‖)
    ⟨0, by simp⟩
  refine ⟨min 2⁻¹ ‖1 - w * q ^ j0‖,
    lt_min (by norm_num) (norm_pos_iff.mpr (sub_ne_zero.mpr (hw j0).symm)), fun j ↦ ?_⟩
  rcases le_or_gt N j with h | h
  · exact (min_le_left _ _).trans (hN j h).le
  · exact (min_le_right _ _).trans (hj0 j (by rw [mem_range]; omega))

omit [CompleteSpace 𝕜] in
/-- `Σ_j ‖(−1)ʲq^{j(j+1)/2}/(q; q)_j‖ < ∞`. -/
theorem summable_norm_eulerCoeff_mul_pow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (a : 𝕜) :
    Summable fun j : ℕ ↦ ‖eulerCoeff q j * a ^ j‖ :=
  ((summable_pow_choose_two_mul_pow (norm_pos_iff.mpr hq0) hq ‖a‖).div_const _).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun k ↦ norm_eulerCoeff_mul_le hq le_rfl k

omit [CompleteSpace 𝕜] in
/-- A bound for the terms. -/
theorem norm_pfTerm_le {w : 𝕜} {c : ℝ} (hc : 0 < c) {j : ℕ} (h : c ≤ ‖1 - w * q ^ j‖) :
    ‖pfTerm q w j‖ ≤ ‖eulerCoeff q j * q ^ j‖ / c := by
  rw [pfTerm, norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hc h

omit [CompleteSpace 𝕜] in
/-- The series of `F(w)` converges absolutely. -/
theorem summable_norm_pfTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : 𝕜}
    (hw : ∀ j : ℕ, w * q ^ j ≠ 1) : Summable fun j : ℕ ↦ ‖pfTerm q w j‖ := by
  obtain ⟨c, hc, h⟩ := exists_le_norm_one_sub_mul_pow hq hw
  exact ((summable_norm_eulerCoeff_mul_pow hq0 hq q).div_const c).of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) fun j ↦ norm_pfTerm_le hc (h j)

/-- The series of `F(w)` sums to `pfSum q w`. -/
theorem hasSum_pfTerm (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : 𝕜} (hw : ∀ j : ℕ, w * q ^ j ≠ 1) :
    HasSum (pfTerm q w) (pfSum q w) := (summable_norm_pfTerm hq0 hq hw).of_norm.hasSum

omit [CompleteSpace 𝕜] in
/-- `e_{j+1}·(q^{j+1} − 1) = e_j·qʲ` for the Euler coefficients. -/
theorem eulerCoeff_succ_mul (hq : ‖q‖ < 1) (j : ℕ) :
    eulerCoeff q (j + 1) * (q ^ (j + 1) - 1) = eulerCoeff q j * q ^ j := by
  have h0 := qPochhammer_self_ne_zero hq j
  have h1 := qPochhammer_self_ne_zero hq (j + 1)
  rw [eulerCoeff, eulerCoeff, choose_two_succ']
  rw [qPochhammer, prod_range_succ, ← qPochhammer] at h1 ⊢
  have h2 : 1 - q * q ^ j ≠ 0 := right_ne_zero_of_mul h1
  field_simp
  ring

/-- `(1 − w)·F(w) = F(wq)`. -/
theorem pfSum_mul_q (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : 𝕜} (hw : ∀ j : ℕ, w * q ^ j ≠ 1) :
    (1 - w) * pfSum q w = pfSum q (w * q) := by
  have hw' : ∀ j : ℕ, w * q * q ^ j ≠ 1 := fun j ↦ by
    have := hw (j + 1); rwa [pow_succ', ← mul_assoc] at this
  have h1 := (hasSum_pfTerm hq0 hq hw).mul_left (1 - w)
  have h2 : HasSum (fun j : ℕ ↦ eulerCoeff q j) 0 := by
    have := hasSum_qPochhammerInf_euler hq0 hq (1 : 𝕜)
    simpa [qPochhammerInf_one hq] using this
  have h3 := h1.sub h2
  rw [sub_zero, ← hasSum_nat_add_iff' 1] at h3
  have e0 : ∑ i ∈ range 1, ((1 - w) * pfTerm q w i - eulerCoeff q i) = 0 := by
    have hne : (1 : 𝕜) - w ≠ 0 := by
      have := hw 0; rw [pow_zero, mul_one] at this; exact sub_ne_zero.mpr this.symm
    simp only [range_one, sum_singleton, pfTerm, pow_zero, mul_one]
    field_simp
    ring
  rw [e0, sub_zero] at h3
  refine (h3.congr_fun fun j ↦ ?_).unique (hasSum_pfTerm hq0 hq hw')
  have hd1 : 1 - w * q ^ (j + 1) ≠ 0 := sub_ne_zero.mpr (hw (j + 1)).symm
  have hd2 : 1 - w * q * q ^ j ≠ 0 := sub_ne_zero.mpr (hw' j).symm
  have e := eulerCoeff_succ_mul hq j
  have e2 : w * q * q ^ j = w * q ^ (j + 1) := by ring
  have key : ∀ E X d : 𝕜, d ≠ 0 → d = 1 - w * X →
      E * (X - 1) / d = (1 - w) * (E * X / d) - E := by
    intro E X d hd h
    field_simp
    rw [h]; ring
  rw [pfTerm, pfTerm, e2, ← e]
  exact key _ _ _ hd1 rfl

/-- `(w; q)_n·F(w) = F(wqⁿ)`. -/
theorem qPochhammer_mul_pfSum (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : 𝕜}
    (hw : ∀ j : ℕ, w * q ^ j ≠ 1) (n : ℕ) :
    qPochhammer w q n * pfSum q w = pfSum q (w * q ^ n) := by
  induction n with
  | zero => simp [qPochhammer]
  | succ n ih =>
    have hw' : ∀ j : ℕ, w * q ^ n * q ^ j ≠ 1 := fun j ↦ by
      have := hw (n + j); rwa [pow_add, ← mul_assoc] at this
    have e : qPochhammer w q (n + 1) = (1 - w * q ^ n) * qPochhammer w q n := by
      simp only [qPochhammer, prod_range_succ]; ring
    rw [e, mul_assoc, ih, pfSum_mul_q hq0 hq hw', pow_succ, ← mul_assoc]

/-- `F(wqⁿ) → (q; q)_∞`. -/
theorem tendsto_pfSum_mul_pow (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (w : 𝕜) :
    Tendsto (fun n : ℕ ↦ pfSum q (w * q ^ n)) atTop (𝓝 (qPochhammerInf q q)) := by
  have hlim : Tendsto (fun n : ℕ ↦ w * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul w
  have hsum := (summable_norm_eulerCoeff_mul_pow hq0 hq q).mul_left 2
  have hev : ∀ᶠ n : ℕ in atTop, ‖w * q ^ n‖ ≤ 2⁻¹ :=
    (hlim.norm.eventually (ge_mem_nhds (show ‖(0 : 𝕜)‖ < 2⁻¹ by simp))).mono fun _ h ↦ h
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (n : ℕ) (j : ℕ) ↦ pfTerm q (w * q ^ n) j)
    (g := fun j : ℕ ↦ eulerCoeff q j * q ^ j) hsum (fun j ↦ ?_) ?_
  · rw [(hasSum_qPochhammerInf_euler hq0 hq q).tsum_eq] at h
    exact h
  · have h1 : Tendsto (fun n : ℕ ↦ 1 - w * q ^ n * q ^ j) atTop (𝓝 (1 - 0 * q ^ j)) :=
      (hlim.mul_const _).const_sub 1
    have h2 := (tendsto_const_nhds (x := eulerCoeff q j * q ^ j)).div h1
      (by rw [zero_mul, sub_zero]; exact one_ne_zero)
    rw [zero_mul, sub_zero, div_one] at h2
    exact h2
  · filter_upwards [hev] with n hn j
    have h1 : ‖w * q ^ n * q ^ j‖ ≤ 2⁻¹ := by
      rw [norm_mul]
      calc ‖w * q ^ n‖ * ‖q ^ j‖ ≤ 2⁻¹ * 1 := by
            gcongr
            rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) hq.le
        _ = 2⁻¹ := mul_one _
    have h2 : (2⁻¹ : ℝ) ≤ ‖1 - w * q ^ n * q ^ j‖ := by
      calc (2⁻¹ : ℝ) ≤ ‖(1 : 𝕜)‖ - ‖w * q ^ n * q ^ j‖ := by rw [norm_one]; linarith
        _ ≤ _ := norm_sub_norm_le _ _
    refine (norm_pfTerm_le (by norm_num) h2).trans (le_of_eq ?_)
    rw [div_eq_mul_inv, inv_inv, mul_comm]

/-- **Partial fractions of `1/(w; q)_∞`**: for `wqʲ ≠ 1` (`j ≥ 0`),
`Σ_{j ≥ 0} (−1)ʲq^{j(j+1)/2}/((q; q)_j(1 − wqʲ)) = (q; q)_∞/(w; q)_∞`. -/
theorem hasSum_inv_qPochhammerInf_pf (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {w : 𝕜}
    (hw : ∀ j : ℕ, w * q ^ j ≠ 1) :
    HasSum (pfTerm q w) (qPochhammerInf q q / qPochhammerInf w q) := by
  have hne := qPochhammerInf_ne_zero w hq hw
  have h1 := (tendsto_qPochhammer_qPochhammerInf w hq).mul_const (pfSum q w)
  simp_rw [qPochhammer_mul_pfSum hq0 hq hw] at h1
  have h2 := tendsto_nhds_unique h1 (tendsto_pfSum_mul_pow hq0 hq w)
  have h3 : pfSum q w = qPochhammerInf q q / qPochhammerInf w q := by
    rw [eq_div_iff hne, mul_comm]; exact h2
  rw [← h3]
  exact hasSum_pfTerm hq0 hq hw

/-- Two Lambert denominators: for `y ≠ 1`, `uqʲ ≠ 1`, `yuqʲ ≠ 1` (`j ≥ 0`),
`Σ_j (−1)ʲq^{j(j+1)/2}·uqʲ/((q; q)_j(1 − uqʲ)(1 − yuqʲ)) =
(q; q)_∞·[1/(u; q)_∞ − 1/(yu; q)_∞]/(1 − y)`. -/
theorem hasSum_pf_two (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {u y : 𝕜} (hy : y ≠ 1)
    (hu : ∀ j : ℕ, u * q ^ j ≠ 1) (hyu : ∀ j : ℕ, y * u * q ^ j ≠ 1) :
    HasSum (fun j : ℕ ↦ eulerCoeff q j * q ^ j * (u * q ^ j) /
        ((1 - u * q ^ j) * (1 - y * u * q ^ j)))
      (qPochhammerInf q q * ((qPochhammerInf u q)⁻¹ - (qPochhammerInf (y * u) q)⁻¹) /
        (1 - y)) := by
  have hy' : (1 : 𝕜) - y ≠ 0 := sub_ne_zero.mpr hy.symm
  have h := ((hasSum_inv_qPochhammerInf_pf hq0 hq hu).sub
    (hasSum_inv_qPochhammerInf_pf hq0 hq hyu)).div_const (1 - y)
  have key : ∀ E X d1 d2 : 𝕜, d1 ≠ 0 → d2 ≠ 0 → d1 = 1 - X → d2 = 1 - y * X →
      E * X / (d1 * d2) = (E / d1 - E / d2) / (1 - y) := by
    intro E X d1 d2 h1 h2 e1 e2
    field_simp
    rw [e1, e2]; ring
  have e : qPochhammerInf q q * ((qPochhammerInf u q)⁻¹ - (qPochhammerInf (y * u) q)⁻¹) /
      (1 - y) = (qPochhammerInf q q / qPochhammerInf u q -
        qPochhammerInf q q / qPochhammerInf (y * u) q) / (1 - y) := by ring
  rw [e]
  refine h.congr_fun fun j ↦ ?_
  have hd1 : 1 - u * q ^ j ≠ 0 := sub_ne_zero.mpr (hu j).symm
  have hd2 : 1 - y * u * q ^ j ≠ 0 := sub_ne_zero.mpr (hyu j).symm
  rw [pfTerm, pfTerm]
  exact key _ _ _ _ hd1 hd2 rfl (by ring)

end QSeries.Analytic
