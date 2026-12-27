module

public import MockTheta.N77AG3Lap
public import MockTheta.Corollary75
import Mathlib.Tactic

/-!
# v285 Theorem 328 (1), step 6: the coefficients are `(−1)^j α_j`

The phase and the amplitude on the bottom side have the Taylor series of the recipe (R) at
`w₀ = −φ` (`V190.tay_chi_eq`, `V190.tay_amp_eq`), so `c_j/a₁(0) = c_j^R(y₀)` with
`y₀ = w₀/(1 − w₀) = −1/φ` (`V190.lapCoef_eq_cR`). The duality of `v213` Corollary 76,
`c^R_j(−y/(1 + y)) = (−1)^j c^R_j(y)`, at `y = φ` (where `−φ/(1 + φ) = −1/φ`), with
`a_j = c^R_j(φ)` (`V190.aP_eq_cR`) and `a_j = α_j` (`V213.corollary75_a`) gives
`c_j/a₁(0) = (−1)^jα_j`. This replaces the Galois conjugation `√5 ↦ −√5` of the text: the same
recipe is evaluated at the conjugate point `−1/φ` of `φ` (the text's `w`-points `φ^{−1}` and `−φ`).
-/

@[expose] public section

open Complex Set Filter Topology Finset PowerSeries

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N66 MockTheta.N69 MockTheta.V190

/-- The coefficients `a_j = c_j/c₀` of the expansion of `G(−1; e^{−τ})` (`c_j` of Lemma P190). -/
def n77_ag3_aG (j : ℕ) : ℂ := lapCoef n77_ag3_Psi n77_ag3_beta n77_ag3_aB j / n77_ag3_a1 0

lemma n77_ag3_lapCoef_eq_cR (j : ℕ) :
    lapCoef n77_ag3_Psi n77_ag3_beta n77_ag3_aB j =
      n77_ag3_a1 0 * cR (n77_ag3_w0 / (1 - n77_ag3_w0)) j := by
  set w0 := n77_ag3_w0
  set g : ℂ → ℂ := fun x ↦ I * n77_ag3_zB x / 2 - Complex.log (1 - w0 * cexp (I * x)) / 2
  have hd : ∀ᶠ x in 𝓝 0, HasDerivAt n77_ag3_Psi (-(((-n77_ab2_L : ℝ) : ℂ) * I) - x -
      I / 2 * Complex.log (1 - w0 * cexp (I * x))) x := by
    filter_upwards [n77_ag3_ev] with x hx
    convert n77_ag3_slit_zB hx using 1
    rw [n77_ab2_Phi1, show 1 + cexp (I * n77_ag3_zB x) = 1 - w0 * cexp (I * x) by
      rw [← n77_ag3_wB]; ring, n77_ag3_zB]
    ring
  have hχ := tay_chi_eq n77_ag3_slit0 n77_ag3_analyticAt_Psi n77_ag3_Psi_zero
    n77_ag3_deriv_Psi_zero hd
  have haB : ∀ k, n77_ag3_aB k = fun x ↦ cexp (g x) * eRec (qf (w0 * cexp (I * x))) k :=
    fun k ↦ by funext x; simp only [n77_ag3_aB, n77_ag3_a1, g, w0]
  have hg : AnalyticAt ℂ g 0 := by
    have : AnalyticAt ℂ (fun x ↦ Complex.log (1 - w0 * cexp (I * x))) 0 :=
      (by fun_prop : AnalyticAt ℂ (fun x : ℂ ↦ 1 - w0 * cexp (I * x)) 0).clog
        (by simpa using n77_ag3_slit0)
    simp only [g, n77_ag3_zB]; fun_prop
  have hdg : ∀ᶠ x in 𝓝 0, HasDerivAt g (I / 2 * (1 + Lw w0 0 x)) x := by
    filter_upwards [eventually_slit n77_ag3_slit0] with x hx
    have h1 : HasDerivAt (fun x ↦ I * n77_ag3_zB x / 2) (I / 2) x := by
      have := (((hasDerivAt_id' x).add_const (((-n77_ab2_L : ℝ) : ℂ) * I)).const_mul I).div_const 2
      rw [mul_one] at this; exact this
    convert h1.sub ((hasDerivAt_logw hx).div_const 2) using 1; ring
  have ha : ∀ k, tay (n77_ag3_aB k) =
      C (n77_ag3_a1 0) * rescale I (ampR (w0 / (1 - w0)) k) := fun k ↦ by
    rw [haB, tay_amp_eq n77_ag3_w0_ne hg hdg]
    congr 2
  have hca : AnalyticAt ℂ (chi n77_ag3_Psi (-PhiPP (w0 / (1 - w0)))) 0 :=
    analyticAt_chi n77_ag3_analyticAt_Psi
  exact lapCoef_eq_cR hca n77_ag3_analyticAt_aB hχ ha j

lemma n77_ag3_a1_zero : n77_ag3_a1 0 = ((Real.exp (-(n77_ab2_L / 2)) : ℝ) : ℂ) := by
  have hφ := Real.goldenRatio_pos
  have h1 : 1 - n77_ag3_w0 * cexp (I * 0) = ((Real.goldenRatio ^ 2 : ℝ) : ℂ) := by
    rw [n77_ag3_w0, mul_zero, Complex.exp_zero, Real.goldenRatio_sq]; push_cast; ring
  have hl : Complex.log (1 - n77_ag3_w0 * cexp (I * 0)) = ((2 * n77_ab2_L : ℝ) : ℂ) := by
    rw [h1, ← Complex.ofReal_log (by positivity), Real.log_pow, n77_ab2_L]; push_cast; ring
  rw [n77_ag3_a1, hl, Complex.ofReal_exp, n77_ag3_zB_zero]
  congr 1
  push_cast; ring_nf; rw [I_sq]; ring

lemma n77_ag3_a1_zero_ne : n77_ag3_a1 0 ≠ 0 := by
  rw [n77_ag3_a1_zero]; exact ofReal_ne_zero.2 (Real.exp_pos _).ne'

/-- **The coefficients**: `c_j/a₁(0) = (−1)^jα_j`. -/
theorem n77_ag3_aG_eq (j : ℕ) : n77_ag3_aG j = (-1) ^ j * MockTheta.V213.alphaN j := by
  have hφ := Real.goldenRatio_pos
  rw [n77_ag3_aG, n77_ag3_lapCoef_eq_cR, mul_div_cancel_left₀ _ n77_ag3_a1_zero_ne]
  have hy : n77_ag3_w0 / (1 - n77_ag3_w0) =
      -(Real.goldenRatio : ℂ) / (1 + (Real.goldenRatio : ℂ)) := by
    rw [n77_ag3_w0, sub_neg_eq_add]
  have h0 : (Real.goldenRatio : ℂ) ≠ 0 := ofReal_ne_zero.2 hφ.ne'
  have h1 : (Real.goldenRatio : ℂ) ≠ -1 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [Real.sqrt_nonneg 5]
  have h2 : (Real.goldenRatio : ℂ) ≠ -2 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith [Real.sqrt_nonneg 5]
  rw [hy, (MockTheta.V213.corollary76 j).2 _ h0 h1 h2, ← aP_eq_cR,
    MockTheta.V213.corollary75_a.1]

end MockTheta.N77
