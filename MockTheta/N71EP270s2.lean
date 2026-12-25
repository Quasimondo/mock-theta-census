module

public import MockTheta.N71EP270
public import MockTheta.N71A185
import Mathlib.Tactic

/-!
# v218, Lemma P270, step 2: the integrand of Lemma P184 above the line `Im u = t/2`

For `τ ∈ 𝒮_Λ` (`n71_Sec Λ`) with `t = Re τ ≤ 1` and `Im u ≥ t/2`: by Lemma P185 (b) of v189 in
the sector (Lemma P267 (a) of v217, `n71_a_P185b` of helper A),
`𝔦(u) = e^{iu/2}·e^{Φ_i(u)/τ}·(1 − z)^{−1/2}·e^{R(z,τ)}`, `z = i·e^{iu}`, `|R| ≤ (1 + Λ²)/3`, so

  `|𝔦(u)| ≤ 2e^{(1 + Λ²)/3}·t^{−1/2}·e^{−Im u/2}·|e^{Φ_i(u)/τ}|`

(`n71_e_FI_le`): the factor `t^{−C}·e^{−Im u/2}` of the bound (★★) of the proof of Lemma P270.
-/

@[expose] public section

open Complex Real Set Filter Topology

noncomputable section

namespace MockTheta.N71

open V211 (A1)

/-- `1 − e^{−x} ≥ x/2` for `0 ≤ x ≤ 1`. -/
lemma n71_e_one_sub_exp_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : x / 2 ≤ 1 - Real.exp (-x) := by
  have h1 := Real.add_one_le_exp x
  have hm : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have he := Real.exp_pos (-x)
  nlinarith

/-- The bound of step 2 of the proof of Lemma P270:
`|𝔦(u)| ≤ 2e^{(1 + Λ²)/3}·t^{−1/2}·e^{−Im u/2}·|e^{Φ_i(u)/τ}|` for `τ ∈ 𝒮_Λ`, `t = Re τ ≤ 1`,
`Im u ≥ t/2`. -/
theorem n71_e_FI_le {Λ : ℝ} {τ : ℂ} (hτ : τ ∈ n71_Sec Λ) (ht1 : τ.re ≤ 1) {u : ℂ}
    (hu : τ.re / 2 ≤ u.im) :
    ‖V211.FI τ u‖ ≤ 2 * Real.exp ((1 + Λ ^ 2) / 3) * (√τ.re)⁻¹ * Real.exp (-(u.im / 2)) *
      ‖cexp (V189.PhiIc u / τ)‖ := by
  have ht := hτ.1
  set z := I * cexp (I * u) with hzdef
  have hzn : ‖z‖ = Real.exp (-u.im) := by
    rw [hzdef, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
    simp
  have hz2 : ‖z‖ ≤ Real.exp (-(τ.re / 2)) := by rw [hzn]; exact Real.exp_le_exp.2 (by linarith)
  have hz1 : ‖z‖ < 1 :=
    hz2.trans_lt ((Real.exp_lt_exp.2 (by linarith)).trans_eq Real.exp_zero)
  have hz1' : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz1; exact lt_irrefl _ hz1
  obtain ⟨-, h2, h3, -⟩ := n71_a_P185b hτ
  obtain ⟨-, hprod⟩ := h2 z hz1.le hz1'
  have hR := h3 z hz2
  set X := V210.Li2 z / (2 * τ) - Complex.log (1 - z) / 2 + V189.Rrem z τ
  have hτ0 : τ ≠ 0 := fun h ↦ by rw [h, zero_re] at ht; exact lt_irrefl _ ht
  have hFI : V211.FI τ u = cexp (I * u / 2) * cexp (V189.PhiIc u / τ) *
      cexp (-(Complex.log (1 - z) / 2)) * cexp (V189.Rrem z τ) := by
    rw [V211.FI, hprod.tprod_eq, ← Complex.exp_neg, neg_neg, V189.PhiIc, ← hzdef,
      V189.Li2c_eq_Li2 hz1.le hz1']
    simp only [X, ← Complex.exp_add]
    congr 1; field_simp; ring
  rw [hFI, norm_mul, norm_mul, norm_mul]
  have e1 : ‖cexp (I * u / 2)‖ = Real.exp (-(u.im / 2)) := by
    rw [Complex.norm_exp]; congr 1
    simp only [Complex.div_ofNat_re, mul_re, I_re, I_im, zero_mul, one_mul, zero_sub]; ring
  have hzb : τ.re / 4 ≤ 1 - ‖z‖ := by
    have := n71_e_one_sub_exp_ge (x := τ.re / 2) (by linarith) (by linarith)
    linarith
  have hw : τ.re / 4 ≤ ‖1 - z‖ := by
    have := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at this; linarith
  have hw0 : 0 < ‖1 - z‖ := by linarith
  have e3 : ‖cexp (-(Complex.log (1 - z) / 2))‖ = (√‖1 - z‖)⁻¹ := by
    rw [Complex.norm_exp]
    have : (-(Complex.log (1 - z) / 2)).re = -(Real.log ‖1 - z‖ / 2) := by
      simp [Complex.log_re]
    rw [this, Real.sqrt_eq_rpow, ← Real.rpow_neg (norm_nonneg _), Real.rpow_def_of_pos hw0]
    congr 1; ring
  have h3' : (√‖1 - z‖)⁻¹ ≤ 2 * (√τ.re)⁻¹ := by
    have hs : √τ.re / 2 ≤ √‖1 - z‖ := by
      have h4 : √(τ.re / 4) ≤ √‖1 - z‖ := Real.sqrt_le_sqrt hw
      rwa [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4), show √(4 : ℝ) = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h4
    have hst : 0 < √τ.re := Real.sqrt_pos.2 ht
    rw [inv_le_comm₀ (Real.sqrt_pos.2 hw0) (by positivity), mul_inv, inv_inv]
    linarith
  have e4 : ‖cexp (V189.Rrem z τ)‖ ≤ Real.exp ((1 + Λ ^ 2) / 3) := by
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hR)
  rw [e1, e3]
  have hE := norm_nonneg (cexp (V189.PhiIc u / τ))
  calc Real.exp (-(u.im / 2)) * ‖cexp (V189.PhiIc u / τ)‖ * (√‖1 - z‖)⁻¹ *
        ‖cexp (V189.Rrem z τ)‖
      ≤ Real.exp (-(u.im / 2)) * ‖cexp (V189.PhiIc u / τ)‖ * (2 * (√τ.re)⁻¹) *
          Real.exp ((1 + Λ ^ 2) / 3) := by gcongr
    _ = _ := by ring

end MockTheta.N71
