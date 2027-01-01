module

public import MockTheta.N77AB2P401b
public import MockTheta.N77AB2P402
public import QSeries.Analytic.QPochhammerHolo
import Mathlib.Tactic

/-!
# v285 Theorem 328 (1), step 1: the integrand on `ℝ + it/2`, its Gaussian bound and the tails

`F(z) = e^{iz/2}·e^{−z²/(2τ)}/(−e^{iz}; Q)_∞` (`n77_ag3_F`) is the integrand of Lemma P184 for
`c = −1` in the variable `ũ = u + iτ/2` (`V189.gc_eq_integral_line`). On the line `ℝ + it/2`
the bound (★) of `N71.n71_a2_integrand_le` holds pointwise: it uses the phase only at the point
`v`. With Lemma P401 (2) on the real tails, `|e^{π²/(20τ)}F(v + it/2)| ≤ C·t^{−1}·e^{−1/(16t)}·
e^{−v²/160}` for `|v| ≥ π/2`, `|σ| ≤ 1`, `0 < t ≤ 1/2`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory

noncomputable section

namespace MockTheta.N77

open scoped Real
open QSeries.Analytic MockTheta.V189 MockTheta.N71

/-- The product `(−e^{iz}; e^{−2τ})_∞`. -/
def n77_ag3_P (τ z : ℂ) : ℂ := ∏' k : ℕ, (1 - (-1) * cexp (I * z) * cexp (-2 * τ) ^ k)

/-- The integrand `F(z) = e^{iz/2}·e^{−z²/(2τ)}/(−e^{iz}; Q)_∞`. -/
def n77_ag3_F (τ z : ℂ) : ℂ := cexp (I * z / 2) * cexp (-z ^ 2 / (2 * τ)) * (n77_ag3_P τ z)⁻¹

lemma n77_ag3_P_eq {τ : ℂ} (hτ : 0 < τ.re) (z : ℂ) :
    n77_ag3_P τ z = qPochhammerInf (-cexp (I * z)) (cexp (-2 * τ)) := by
  rw [qPochhammerInf_eq_tprod _ (norm_Q_lt hτ), n77_ag3_P]
  congr 1; funext k; ring

lemma n77_ag3_P_diff {τ : ℂ} (hτ : 0 < τ.re) : Differentiable ℂ (n77_ag3_P τ) := by
  have h := differentiable_qPochhammerInf (norm_Q_lt hτ)
  have e : n77_ag3_P τ = fun z ↦ qPochhammerInf (-cexp (I * z)) (cexp (-2 * τ)) :=
    funext (n77_ag3_P_eq hτ)
  rw [e]
  exact h.comp (by fun_prop)

lemma n77_ag3_F_diffAt {τ z : ℂ} (hτ : 0 < τ.re) (hP : n77_ag3_P τ z ≠ 0) :
    DifferentiableAt ℂ (n77_ag3_F τ) z := by
  have h := (n77_ag3_P_diff hτ z).inv hP
  unfold n77_ag3_F
  exact ((by fun_prop : DifferentiableAt ℂ (fun z ↦ cexp (I * z / 2)) z).mul
    (by fun_prop : DifferentiableAt ℂ (fun z ↦ cexp (-z ^ 2 / (2 * τ))) z)).mul h

lemma n77_ag3_P_ne_upper {τ z : ℂ} (hτ : 0 < τ.re) (hz : 0 < z.im) : n77_ag3_P τ z ≠ 0 := by
  rw [n77_ag3_P_eq hτ]
  have hq := norm_Q_lt hτ
  refine qPochhammerInf_ne_zero _ hq fun i h ↦ ?_
  have h1 : ‖-cexp (I * z) * cexp (-2 * τ) ^ i‖ < 1 := by
    rw [norm_mul, norm_neg, norm_pow, Complex.norm_exp]
    have : (I * z).re = -z.im := by simp
    rw [this]
    have h2 : ‖cexp (-2 * τ)‖ ^ i ≤ 1 := pow_le_one₀ (norm_nonneg _) hq.le
    have h3 : Real.exp (-z.im) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    calc Real.exp (-z.im) * ‖cexp (-2 * τ)‖ ^ i ≤ Real.exp (-z.im) * 1 := by gcongr
      _ < 1 := by linarith
  rw [h, norm_one] at h1
  exact lt_irrefl _ h1

/-! ### The pointwise bound (★) on `ℝ + it/2` -/

/-- The bound (★) of `N71.n71_a2_integrand_le` with the phase at the point `v` only. -/
lemma n77_ag3_star_pt {Λ : ℝ} {c : ℂ} (hc : ‖c‖ = 1) {t σ X : ℝ} (ht : 0 < t)
    (ht2 : t ≤ 1 / 2) (hσ : |σ| ≤ Λ) (v : ℝ)
    (hΦ : ((-(v : ℂ) ^ 2 / 2 + V210.Li2 (c * cexp (I * v)) / 2) /
      (t * (1 + σ * I))).re ≤ X) :
    ‖cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I) / 2) *
        cexp (-(v + ((t / 2 : ℝ) : ℂ) * I) ^ 2 / (2 * (t * (1 + σ * I)))) *
        (∏' k : ℕ, (1 - c * cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I)) *
          cexp (-2 * (t * (1 + σ * I))) ^ k))⁻¹‖ ≤
      4 / t * Real.exp (1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3) * Real.exp (X + |v| / 2) := by
  set τ : ℂ := t * (1 + σ * I) with hτdef
  set L : ℝ := t / 2 with hLdef
  have hL : 0 < L := by positivity
  have hre : τ.re = t := by simp [τ]
  have him : τ.im = t * σ := by simp [τ]
  have hSec : τ ∈ n71_Sec Λ := ⟨by rw [hre]; exact ht, by
    rw [him, hre, abs_mul, abs_of_pos ht]; nlinarith⟩
  have hnτ : t ≤ ‖τ‖ := hre ▸ Complex.re_le_norm τ
  set u : ℂ := c * cexp (I * v)
  have hu : ‖u‖ = 1 := by rw [norm_mul, hc, one_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  set w : ℂ := c * cexp (I * (v + (L : ℂ) * I))
  have hwu : w = (Real.exp (-L) : ℂ) * u := by
    simp only [w, u]
    rw [Complex.ofReal_exp, mul_left_comm, ← Complex.exp_add]
    congr 2; ring_nf; rw [I_sq]; push_cast; ring
  have hwn : ‖w‖ = Real.exp (-L) := by
    rw [hwu, norm_mul, hu, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _)]
  have hw1 : ‖w‖ < 1 := by rw [hwn]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp := V210.hasProd_q hw1 (norm_Q_lt (hre ▸ ht : 0 < τ.re))
  have hprod : (∏' k : ℕ, (1 - w * cexp (-2 * τ) ^ k))⁻¹ = cexp (V210.logPoch w τ) := by
    rw [hp.tprod_eq, ← Complex.exp_neg, neg_neg]; rfl
  rw [hprod, n71_a_logPoch_formula hSec hw1, ← Complex.exp_add, ← Complex.exp_add,
    Complex.norm_exp]
  set Φv : ℂ := -(v : ℂ) ^ 2 / 2 + V210.Li2 u / 2
  set D : ℂ := (-((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2) / 2 + (V210.Li2 w - V210.Li2 u) / 2
  have hsplit : I * (v + (L : ℂ) * I) / 2 + -(v + (L : ℂ) * I) ^ 2 / (2 * τ) +
      (V210.Li2 w / (2 * τ) - Complex.log (1 - w) / 2 + Rrem w τ) =
      I * (v + (L : ℂ) * I) / 2 + Φv / τ + D / τ - Complex.log (1 - w) / 2 + Rrem w τ := by
    simp only [Φv, D]; field_simp; ring
  rw [hsplit]
  simp only [add_re, sub_re]
  have e1 : (I * (v + (L : ℂ) * I) / 2).re = -L / 2 := by simp
  have e2 : (Φv / τ).re ≤ X := hΦ
  have e3 : (D / τ).re ≤ |v| / 2 + t / 8 + (3 + Real.log (2 / t)) / 4 := by
    have hD : ‖D‖ ≤ |v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2 := by
      have hq : -((v : ℂ) + L * I) ^ 2 + (v : ℂ) ^ 2 = -(2 * v * L * I) + (L : ℂ) ^ 2 := by
        ring_nf; rw [I_sq]; ring
      have hq' : ‖-(2 * (v : ℂ) * L * I) + (L : ℂ) ^ 2‖ ≤ 2 * |v| * L + L ^ 2 := by
        refine (norm_add_le _ _).trans (le_of_eq ?_)
        rw [norm_neg, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
          Complex.norm_real, Complex.norm_real, norm_pow, Complex.norm_real]
        simp only [Real.norm_eq_abs, abs_of_pos hL]
      have hli := norm_Li2_sub_le hL (by linarith) hu
      rw [← hwu] at hli
      simp only [D]
      refine (norm_add_le _ _).trans ?_
      rw [norm_div, norm_div, Complex.norm_ofNat, hq]
      linarith
    have hLt : L * (3 + Real.log (1 / L)) / 2 / t = (3 + Real.log (2 / t)) / 4 := by
      simp only [hLdef]; rw [show 1 / (t / 2) = 2 / t by field_simp]; field_simp; ring
    calc (D / τ).re ≤ ‖D / τ‖ := Complex.re_le_norm _
      _ = ‖D‖ / ‖τ‖ := norm_div _ _
      _ ≤ ‖D‖ / t := div_le_div_of_nonneg_left (norm_nonneg _) ht hnτ
      _ ≤ (|v| * L + L ^ 2 / 2 + L * (3 + Real.log (1 / L)) / 2) / t := by gcongr
      _ = |v| / 2 + t / 8 + L * (3 + Real.log (1 / L)) / 2 / t := by
          simp only [hLdef]; field_simp; ring
      _ = _ := by rw [hLt]
  have e4 : (-(Complex.log (1 - w) / 2)).re ≤ Real.log (4 / t) / 2 := by
    have h1w : L / 2 ≤ ‖1 - w‖ := by
      have := norm_sub_norm_le (1 : ℂ) w
      rw [norm_one, hwn] at this
      linarith [one_sub_exp_neg_ge hL.le (by linarith : L ≤ 1)]
    have : (-(Complex.log (1 - w) / 2)).re = -Real.log ‖1 - w‖ / 2 := by
      simp [Complex.log_re]; ring
    rw [this]
    have hl := Real.log_le_log (by positivity) h1w
    have : Real.log (L / 2) = -Real.log (4 / t) := by
      rw [← Real.log_inv]; congr 1; simp only [hLdef]; field_simp; norm_num
    linarith
  have e5 : (Rrem w τ).re ≤ n71_a_M Λ ^ 2 / 3 :=
    (Complex.re_le_norm _).trans (n71_a_norm_Rrem_le_const hSec (by rw [hwn, hre]))
  have hlog : Real.log (2 / t) ≤ Real.log (4 / t) :=
    Real.log_le_log (by positivity) (by gcongr; norm_num)
  have hlog0 : 0 ≤ Real.log (2 / t) := Real.log_nonneg (by rw [le_div_iff₀ ht]; linarith)
  have htot : -L / 2 + (Φv / τ).re + (D / τ).re + (-(Complex.log (1 - w) / 2)).re +
      (Rrem w τ).re ≤ Real.log (4 / t) + ((1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3) +
        (X + |v| / 2)) := by
    linarith
  rw [show (-(Complex.log (1 - w) / 2)).re = -(Complex.log (1 - w) / 2).re by simp] at htot
  rw [e1]
  calc Real.exp _ ≤ Real.exp (Real.log (4 / t) + ((1 / 16 + 3 / 4 + n71_a_M Λ ^ 2 / 3) +
        (X + |v| / 2))) := Real.exp_le_exp.2 (by linarith)
    _ = _ := by
        rw [Real.exp_add, Real.exp_log (by positivity)]; simp only [Real.exp_add]; ring

/-! ### The line `ℝ + it/2` for `c = −1` -/

/-- The constant of the pointwise bound for `|σ| ≤ 1`. -/
def n77_ag3_K1 : ℝ := Real.exp (1 / 16 + 3 / 4 + n71_a_M 1 ^ 2 / 3)

lemma n77_ag3_K1_pos : 0 < n77_ag3_K1 := Real.exp_pos _

lemma n77_ag3_F_top (t σ v : ℝ) :
    n77_ag3_F ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I) =
    cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I) / 2) *
        cexp (-(v + ((t / 2 : ℝ) : ℂ) * I) ^ 2 / (2 * (t * (1 + σ * I)))) *
        (∏' k : ℕ, (1 - (-1) * cexp (I * (v + ((t / 2 : ℝ) : ℂ) * I)) *
          cexp (-2 * (t * (1 + σ * I))) ^ k))⁻¹ := rfl

/-- `Re Φ_{−1}(v) + σ·Im Φ_{−1}(v) ≤ π²/12 + V/2 − v²/2` for `|σ| ≤ 1`. -/
lemma n77_ag3_Phim_gauss {σ : ℝ} (hσ : |σ| ≤ 1) (v : ℝ) :
    (n77_ab1_Phim v).re + σ * (n77_ab1_Phim v).im ≤ π ^ 2 / 12 + V210.Vcl / 2 - v ^ 2 / 2 := by
  obtain ⟨hre, him⟩ := n77_ab1_Phim_re_im v
  have hCc := Cc2_le (v + π)
  have hCV := n77_ab1_abs_Cl2_le_V (v + π)
  have hm : |σ * (n77_ab1_Phim v).im| ≤ 1 * (V210.Vcl / 2) := by
    rw [abs_mul, him, abs_div, abs_two]
    exact mul_le_mul hσ (by linarith) (by positivity) zero_le_one
  have := (abs_le.1 hm).2
  nlinarith

/-- `Re Φ_{−1}(v) + σ·Im Φ_{−1}(v) ≤ −π²/20 − 1/8 − v²/80` for `|v| ≥ π/2`, `|σ| ≤ 1`. -/
lemma n77_ag3_Phim_tail {σ v : ℝ} (hσ : |σ| ≤ 1) (hv : π / 2 ≤ |v|) :
    (n77_ab1_Phim v).re + σ * (n77_ab1_Phim v).im ≤ -(π ^ 2 / 20) - 1 / 8 - v ^ 2 / 80 := by
  obtain ⟨h1, h2⟩ := n77_ab2_tails (u := v) hσ
  have hp2 := Real.pi_lt_d2
  have hp1 := Real.pi_gt_d2
  rcases le_total |v| π with hv1 | hv1
  · have h := h1 hv hv1
    have : v ^ 2 ≤ π ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (abs_nonneg _) hv1 2
    nlinarith
  · have h := h2 hv1
    have : π ^ 2 ≤ v ^ 2 := by
      rw [← sq_abs v]; exact pow_le_pow_left₀ (by positivity) hv1 2
    nlinarith

lemma n77_ag3_re_div {t σ : ℝ} (ht : 0 < t) (x : ℝ) :
    ((x : ℂ) / ((t : ℂ) * (1 + σ * I))).re = x / (t * (1 + σ ^ 2)) := by
  rw [re_div_sector _ ht]; simp

/-- The Gaussian bound of the integrand on `ℝ + it/2` (`|σ| ≤ 1`, `0 < t ≤ 1/2`). -/
lemma n77_ag3_top_le {t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hσ : |σ| ≤ 1) (v : ℝ) :
    ‖n77_ag3_F ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I)‖ ≤
      4 / t * n77_ag3_K1 * Real.exp ((π ^ 2 / 12 + V210.Vcl / 2) / t + 1 / 4) *
        Real.exp (-(1 / 4) * v ^ 2) := by
  rw [n77_ag3_F_top]
  refine (n77_ag3_star_pt (Λ := 1) (c := -1) (by simp) ht ht2 hσ v le_rfl).trans ?_
  have key : ((-(v : ℂ) ^ 2 / 2 + V210.Li2 ((-1) * cexp (I * v)) / 2) /
      (t * (1 + σ * I))).re + |v| / 2 ≤
      (π ^ 2 / 12 + V210.Vcl / 2) / t + 1 / 4 + -(1 / 4) * v ^ 2 := by
    change ((n77_ab1_Phim v) / _).re + |v| / 2 ≤ _
    rw [re_div_sector _ ht]
    have hg := n77_ag3_Phim_gauss hσ v
    have hd : (0 : ℝ) < 1 + σ ^ 2 := by positivity
    have hσ2 : σ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
    have hV := n71_c_V_bounds.1
    have hA : 0 ≤ π ^ 2 / 12 + V210.Vcl / 2 := by positivity
    set A := π ^ 2 / 12 + V210.Vcl / 2
    have h1 : ((n77_ab1_Phim v).re + σ * (n77_ab1_Phim v).im) / (t * (1 + σ ^ 2)) ≤
        A / t - v ^ 2 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have e : (A / t - v ^ 2 / 2) * (t * (1 + σ ^ 2)) = A * (1 + σ ^ 2) -
          v ^ 2 / 2 * (t * (1 + σ ^ 2)) := by field_simp
      rw [e]
      have : v ^ 2 / 2 * (t * (1 + σ ^ 2)) ≤ v ^ 2 / 2 := by
        have : t * (1 + σ ^ 2) ≤ 1 := by nlinarith
        nlinarith [sq_nonneg v]
      nlinarith [sq_nonneg σ]
    have h2 : |v| / 2 ≤ v ^ 2 / 4 + 1 / 4 := by
      nlinarith [sq_nonneg (|v| - 1), sq_abs v]
    linarith
  calc 4 / t * Real.exp (1 / 16 + 3 / 4 + n71_a_M 1 ^ 2 / 3) * Real.exp (_ + |v| / 2)
      ≤ 4 / t * n77_ag3_K1 * Real.exp ((π ^ 2 / 12 + V210.Vcl / 2) / t + 1 / 4 +
          -(1 / 4) * v ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key)
          (by positivity)
    _ = _ := by rw [Real.exp_add]; ring

lemma n77_ag3_top_cont {t σ : ℝ} (ht : 0 < t) :
    Continuous fun v : ℝ ↦ n77_ag3_F ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I) := by
  have hτ : 0 < ((t : ℂ) * (1 + σ * I)).re := by simp [ht]
  refine continuous_iff_continuousAt.2 fun v ↦ ?_
  have hP : n77_ag3_P ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I) ≠ 0 :=
    n77_ag3_P_ne_upper hτ (by simp; linarith)
  exact ContinuousAt.comp (g := n77_ag3_F _) (f := fun v : ℝ ↦ (v : ℂ) + ((t / 2 : ℝ) : ℂ) * I)
    (n77_ag3_F_diffAt hτ hP).continuousAt (by fun_prop)

lemma n77_ag3_top_int {t σ : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hσ : |σ| ≤ 1) :
    Integrable fun v : ℝ ↦ n77_ag3_F ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I) :=
  ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _).mono'
    (n77_ag3_top_cont ht).aestronglyMeasurable (ae_of_all _ fun v ↦ by
      exact n77_ag3_top_le ht ht2 hσ v)

/-- **The tails**: `|e^{π²/(20τ)}F(v + it/2)| ≤ 4K₁e^{10}·t^{−1}e^{−1/(16t)}e^{−v²/160}` for
`|v| ≥ π/2`. -/
lemma n77_ag3_tail_le {t σ v : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2) (hσ : |σ| ≤ 1)
    (hv : π / 2 ≤ |v|) :
    ‖cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I)))) *
        n77_ag3_F ((t : ℂ) * (1 + σ * I)) (v + ((t / 2 : ℝ) : ℂ) * I)‖ ≤
      4 / t * n77_ag3_K1 * Real.exp 10 * Real.exp (-(1 / (16 * t))) *
        Real.exp (-(1 / 160) * v ^ 2) := by
  rw [norm_mul, n77_ag3_F_top]
  have hs := n77_ag3_star_pt (Λ := 1) (c := -1) (by simp) ht ht2 hσ v le_rfl
  have he : ‖cexp (π ^ 2 / (20 * ((t : ℂ) * (1 + σ * I))))‖ =
      Real.exp ((π ^ 2 / 20) / (t * (1 + σ ^ 2))) := by
    rw [Complex.norm_exp]; congr 1
    rw [show (π : ℂ) ^ 2 / (20 * ((t : ℂ) * (1 + σ * I))) =
      ((π ^ 2 / 20 : ℝ) : ℂ) / ((t : ℂ) * (1 + σ * I)) by push_cast; field_simp,
      n77_ag3_re_div ht]
  rw [he]
  have key : π ^ 2 / 20 / (t * (1 + σ ^ 2)) + (((-(v : ℂ) ^ 2 / 2 +
      V210.Li2 ((-1) * cexp (I * v)) / 2) / (t * (1 + σ * I))).re + |v| / 2) ≤
      10 + -(1 / (16 * t)) + -(1 / 160) * v ^ 2 := by
    change π ^ 2 / 20 / (t * (1 + σ ^ 2)) + (((n77_ab1_Phim v) / _).re + |v| / 2) ≤ _
    rw [re_div_sector _ ht]
    have hT := n77_ag3_Phim_tail hσ hv
    have hd : (0 : ℝ) < 1 + σ ^ 2 := by positivity
    have hσ2 : σ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg σ]
    have h1 : π ^ 2 / 20 / (t * (1 + σ ^ 2)) +
        ((n77_ab1_Phim v).re + σ * (n77_ab1_Phim v).im) / (t * (1 + σ ^ 2)) ≤
        -(1 / (16 * t)) - v ^ 2 / (160 * t) := by
      rw [← add_div, div_le_iff₀ (by positivity)]
      have e : (-(1 / (16 * t)) - v ^ 2 / (160 * t)) * (t * (1 + σ ^ 2)) =
          -(1 + σ ^ 2) / 16 - v ^ 2 * (1 + σ ^ 2) / 160 := by field_simp
      rw [e]
      nlinarith [sq_nonneg v, sq_nonneg σ]
    have h2 : v ^ 2 / 80 ≤ v ^ 2 / (160 * t) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith [sq_nonneg v]
    have h3 : |v| / 2 ≤ v ^ 2 / 160 + 10 := by
      nlinarith [sq_nonneg (|v| - 40), sq_abs v]
    linarith
  have hK : 0 ≤ 4 / t * n77_ag3_K1 := by have := n77_ag3_K1_pos; positivity
  calc _ ≤ Real.exp ((π ^ 2 / 20) / (t * (1 + σ ^ 2))) * (4 / t * n77_ag3_K1 *
        Real.exp ((((-(v : ℂ) ^ 2 / 2 + V210.Li2 ((-1) * cexp (I * v)) / 2) /
          (t * (1 + σ * I))).re + |v| / 2))) := by gcongr; exact hs
    _ = 4 / t * n77_ag3_K1 * Real.exp (π ^ 2 / 20 / (t * (1 + σ ^ 2)) + (((-(v : ℂ) ^ 2 / 2 +
          V210.Li2 ((-1) * cexp (I * v)) / 2) / (t * (1 + σ * I))).re + |v| / 2)) := by
        rw [Real.exp_add (π ^ 2 / 20 / (t * (1 + σ ^ 2)))]; ring
    _ ≤ 4 / t * n77_ag3_K1 * Real.exp (10 + -(1 / (16 * t)) + -(1 / 160) * v ^ 2) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 key) hK
    _ = _ := by rw [Real.exp_add, Real.exp_add]; ring

end MockTheta.N77
