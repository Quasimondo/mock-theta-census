module

public import MockTheta.N49Prop1
public import QSeries.Analytic.MidpointSum
public import QSeries.Analytic.CoshSectorMu
public import QSeries.Analytic.QPochhammerInf
import Mathlib.Tactic

/-!
# v15 Lemma 1′ (Euler–Maclaurin, first order) and Lemma A (geometry of the paths)

Notation of `docs/addendum-v15.md` §2.2: `Re t₁ > 0`, `ζ(y) = ζ₀ − t₁·y` (`y ≥ 0`),
`F(y) = log(1 + e^{ζ(y)})` (principal), `Li₂ = V189.Li2c` the principal dilogarithm. Instead of
the text's hypothesis (distance `≥ η` from the points `iπ(2m + 1)` and `Re ζ ≤ η/2`) the path is
asked to stay in the cone `μ·|Im ζ| ≤ −Re ζ` (`μ > 0`), which is what Lemma A gives on the
contour; then `|1 + e^{ζ}| ≥ c_μ = min 1 (1 − e^{−μπ/2})`.

* `n66_lemma1`: `Σ_{n≥0} F(n + ½) = −Li₂(−e^{ζ₀})/t₁ + ρ₁` (limit of the partial sums) and
  `(−e^{ζ₀ − t₁/2}; e^{−t₁})_∞ = e^{−Li₂(−e^{ζ₀})/t₁ + ρ₁}` with
  `|ρ₁| ≤ |t₁|/(2c_μ(1 − e^{−Re t₁}))` (Lemma 1′ with `K = 1`, `a = ½`, where `B₁(½) = 0`);
* `n66_lemmaA`: on the half lines `ζ₀ = −ρe^{iα}`, `ρ ≥ 0`, `cos α > 0`, the path `ζ₀ − t₁y`
  stays in the cone with `μ = min(cos α, cos(arg t₁))`.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N66

open MockTheta.V189 MockTheta.N49

/-- The constant `c_μ = min 1 (1 − e^{−μπ/2})` (a lower bound for `|1 + e^{ζ}|` on the cone). -/
def n66_c (μ : ℝ) : ℝ := min 1 (1 - Real.exp (-(μ * (π / 2))))

lemma n66_c_pos {μ : ℝ} (hμ : 0 < μ) : 0 < n66_c μ := min_one_sub_exp_pos hμ

/-- The cone condition `μ·|Im(ζ₀ − t₁y)| ≤ −Re(ζ₀ − t₁y)` for all `y ≥ 0`. -/
def n66_cone (μ : ℝ) (t₁ ζ₀ : ℂ) : Prop :=
  ∀ y : ℝ, 0 ≤ y → μ * |(ζ₀ - t₁ * y).im| ≤ -(ζ₀ - t₁ * y).re

section Lemma1

variable {μ : ℝ} {t₁ ζ₀ : ℂ}

lemma n66_cone_alt (hμ : 0 < μ) {u : ℂ} (h : μ * |u.im| ≤ -u.re) : u = 0 ∨ u.re < 0 := by
  rcases lt_or_eq_of_le (show u.re ≤ 0 by nlinarith [abs_nonneg u.im]) with h1 | h1
  · exact Or.inr h1
  · left
    rw [h1, neg_zero] at h
    have : |u.im| = 0 := le_antisymm (by nlinarith [abs_nonneg u.im]) (abs_nonneg _)
    exact Complex.ext h1 (abs_eq_zero.1 this)

lemma n66_slit (hμ : 0 < μ) {u : ℂ} (h : μ * |u.im| ≤ -u.re) : 1 + cexp u ∈ slitPlane :=
  n49_mem_slit (n66_cone_alt hμ h)

lemma n66_norm_ge (hμ : 0 < μ) {u : ℂ} (h : μ * |u.im| ≤ -u.re) : n66_c μ ≤ ‖1 + cexp u‖ := by
  refine norm_one_add_exp_ge_of_sector hμ ?_
  rw [abs_of_nonpos (show u.re ≤ 0 by nlinarith [abs_nonneg u.im])]; exact h

lemma n66_hasDerivAt_zeta (y : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ζ₀ - t₁ * y) (-t₁) y := by
  have h : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 y := HasDerivAt.ofReal_comp (hasDerivAt_id y)
  simpa using (h.const_mul t₁).const_sub ζ₀

lemma n66_hasDerivAt_Phi (hμ : 0 < μ) (ht : t₁ ≠ 0) (hc : n66_cone μ t₁ ζ₀) {y : ℝ}
    (hy : 0 ≤ y) :
    HasDerivAt (fun y : ℝ ↦ Li2c (-cexp (ζ₀ - t₁ * y)) / t₁)
      (Complex.log (1 + cexp (ζ₀ - t₁ * y))) y := by
  set u := ζ₀ - t₁ * y
  have hcu := hc y hy
  have hU : -cexp u ∈ Uslit := n49_mem_Ud (n66_cone_alt hμ hcu)
  have h1 := (n66_hasDerivAt_zeta (ζ₀ := ζ₀) (t₁ := t₁) y).cexp.neg
  have h2 := ((hasDerivAt_Li2c hU).comp y h1).div_const t₁
  refine h2.congr_deriv ?_
  have hne : -cexp u ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  rw [fL_eq hne, sub_neg_eq_add]
  field_simp
  ring

lemma n66_hasDerivAt_F (hμ : 0 < μ) (hc : n66_cone μ t₁ ζ₀) {y : ℝ} (hy : 0 ≤ y) :
    HasDerivAt (fun y : ℝ ↦ Complex.log (1 + cexp (ζ₀ - t₁ * y)))
      (-t₁ * cexp (ζ₀ - t₁ * y) / (1 + cexp (ζ₀ - t₁ * y))) y := by
  have hs := n66_slit hμ (hc y hy)
  have h1 := ((n66_hasDerivAt_zeta (ζ₀ := ζ₀) (t₁ := t₁) y).cexp.const_add 1)
  have h2 := (Complex.hasDerivAt_log hs).comp y h1
  refine h2.congr_deriv ?_
  field_simp

lemma n66_norm_F1 (hμ : 0 < μ) (hc : n66_cone μ t₁ ζ₀) {y : ℝ} (hy : 0 ≤ y) :
    ‖-t₁ * cexp (ζ₀ - t₁ * y) / (1 + cexp (ζ₀ - t₁ * y))‖ ≤
      ‖t₁‖ / n66_c μ * Real.exp (-(t₁.re * y)) := by
  have hcu := hc y hy
  have hge := n66_norm_ge hμ hcu
  have hcp := n66_c_pos hμ
  have h0 : ζ₀.re ≤ 0 := by
    have := hc 0 le_rfl
    simp only [ofReal_zero, mul_zero, sub_zero] at this
    nlinarith [abs_nonneg ζ₀.im]
  have hre : (ζ₀ - t₁ * y).re = ζ₀.re - t₁.re * y := by simp
  rw [norm_div, norm_mul, norm_neg, Complex.norm_exp, hre, div_le_iff₀ (hcp.trans_le hge)]
  have he : Real.exp (ζ₀.re - t₁.re * y) ≤ Real.exp (-(t₁.re * y)) :=
    Real.exp_le_exp.2 (by linarith)
  calc ‖t₁‖ * Real.exp (ζ₀.re - t₁.re * y) ≤ ‖t₁‖ * Real.exp (-(t₁.re * y)) := by gcongr
    _ = ‖t₁‖ / n66_c μ * Real.exp (-(t₁.re * y)) * n66_c μ := by field_simp
    _ ≤ _ := by gcongr

lemma n66_tendsto_Phi (ht : 0 < t₁.re) :
    Tendsto (fun y : ℝ ↦ Li2c (-cexp (ζ₀ - t₁ * y)) / t₁) atTop (𝓝 0) := by
  have hL : ContinuousAt Li2c 0 := (hasDerivAt_Li2c zero_mem_Ud).continuousAt
  have h0 : Tendsto (fun y : ℝ ↦ -cexp (ζ₀ - t₁ * y)) atTop (𝓝 0) := by
    rw [← neg_zero]
    refine Tendsto.neg ?_
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [Complex.norm_exp, sub_re, re_mul_ofReal]
    refine Real.tendsto_exp_atBot.comp ?_
    exact tendsto_atBot_add_const_left _ _ (tendsto_neg_atTop_atBot.comp
      (Tendsto.atTop_mul_const ht tendsto_id) |>.congr fun y ↦ by simp [mul_comm])
  have := (hL.tendsto.comp h0).div_const t₁
  simpa [Li2c_zero] using this

/-- **v15 Lemma 1′ for `K = 1`, `a = ½`**: if the path `ζ₀ − t₁y` (`y ≥ 0`, `Re t₁ > 0`) stays
in the cone `μ|Im ζ| ≤ −Re ζ`, then there is `ρ₁` with `|ρ₁| ≤ |t₁|/(2c_μ(1 − e^{−Re t₁}))` such
that `Σ_{n<N} log(1 + e^{ζ₀ − t₁(n + ½)}) → −Li₂(−e^{ζ₀})/t₁ + ρ₁` and
`(−e^{ζ₀ − t₁/2}; e^{−t₁})_∞ = Π_{n≥0} (1 + e^{ζ₀ − t₁(n + ½)}) = e^{−Li₂(−e^{ζ₀})/t₁ + ρ₁}`.

Scope: the case `K = 1`, `a = ½` of the text (the term `B₁(½)·Li₁` vanishes), which is all
that Lemma 3′ uses. The hypothesis is the cone condition of `n66_lemmaA` instead of the distance
`η` from the points `iπ(2m + 1)`; the bound is explicit, `≤ (1 + Re t₁)/(2c_μ·cos(arg t₁))` in
the text's form. Not formalised: `K ≥ 2` and general `a ∈ (0, 1]` (Bernoulli terms).
[formalises: v15 Lemma 1′ (K = 1 and a = ½)] -/
theorem n66_lemma1 (hμ : 0 < μ) (ht : 0 < t₁.re) (hc : n66_cone μ t₁ ζ₀) :
    ∃ E : ℂ, ‖E‖ ≤ ‖t₁‖ / n66_c μ / (2 * (1 - Real.exp (-t₁.re))) ∧
      Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        Complex.log (1 + cexp (ζ₀ - t₁ * ((n : ℝ) + 1 / 2 : ℝ)))) atTop
        (𝓝 (-(Li2c (-cexp ζ₀) / t₁) + E)) ∧
      qPochhammerInf (-cexp (ζ₀ - t₁ / 2)) (cexp (-t₁)) = cexp (-(Li2c (-cexp ζ₀) / t₁) + E) := by
  have ht0 : t₁ ≠ 0 := fun h ↦ by rw [h, zero_re] at ht; exact lt_irrefl _ ht
  have hΦ := fun y (hy : 0 ≤ y) ↦ n66_hasDerivAt_Phi hμ ht0 hc hy
  have hF := fun y (hy : 0 ≤ y) ↦ n66_hasDerivAt_F hμ hc hy
  have hF₁ := fun y (hy : 0 ≤ y) ↦ n66_norm_F1 hμ hc hy
  have hL := n66_tendsto_Phi (ζ₀ := ζ₀) ht
  obtain ⟨E, hE, hT⟩ := tendsto_midpoint_sum ht hΦ hF hF₁ hL
  have hz : Li2c (-cexp (ζ₀ - t₁ * ((0 : ℝ) : ℂ))) / t₁ = Li2c (-cexp ζ₀) / t₁ := by simp
  rw [hz, zero_sub] at hT
  refine ⟨E, hE, ?_, ?_⟩
  · refine hT.congr fun N ↦ Finset.sum_congr rfl fun n _ ↦ ?_
    push_cast; ring_nf
  · have hq : ‖cexp (-t₁)‖ < 1 := by
      rw [Complex.norm_exp, neg_re]; exact Real.exp_lt_one_iff.2 (by linarith)
    have h1 := tendsto_qPochhammer_qPochhammerInf (-cexp (ζ₀ - t₁ / 2)) hq
    have h2 := (Complex.continuous_exp.tendsto _).comp hT
    refine tendsto_nhds_unique h1 (h2.congr fun N ↦ ?_)
    simp only [Function.comp_apply, Complex.exp_sum, qPochhammer]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    have hs := n66_slit hμ (hc ((n : ℝ) + 1 / 2) (by positivity))
    rw [Complex.exp_log (slitPlane_ne_zero hs), ← Complex.exp_nat_mul, neg_mul, sub_neg_eq_add,
      ← Complex.exp_add]
    congr 2
    push_cast; ring

end Lemma1

/-- **v15 Lemma A (in cone form)**: for `ρ ≥ 0`, `cos α > 0` and `Re t₁ > 0`, the path
`−ρe^{iα} − t₁y`, `y ≥ 0`, stays in the cone `μ|Im ζ| ≤ −Re ζ` with
`μ = min(cos α, Re t₁/|t₁|)`, `Re t₁/|t₁| = cos(arg t₁)`.

Scope: the left half of the contour is `w = −ρe^{iα}` and the right half is used through
`−w = −ρe^{iα}`, so this covers both paths of the text; the conclusion is the cone condition,
the hypothesis of `n66_lemma1`, in place of the distance `η = π·min(cos α, |cos θ|)` from the
points `iπ(2m + 1)`. Not formalised: the third clause (paths from `|w| ≤ η/4`, used only for the
window of Lemma 4′).
[formalises: v15 Lemma A (left and right halves, in cone form)] -/
theorem n66_lemmaA {ρ α : ℝ} (hρ : 0 ≤ ρ) (hα : 0 < Real.cos α) {t₁ : ℂ} (ht : 0 < t₁.re) :
    n66_cone (min (Real.cos α) (t₁.re / ‖t₁‖)) t₁ (-(ρ : ℂ) * cexp (α * I)) := by
  intro y hy
  have ht0 : 0 < ‖t₁‖ := lt_of_lt_of_le ht (re_le_norm _)
  set m := min (Real.cos α) (t₁.re / ‖t₁‖)
  have hm1 : m ≤ Real.cos α := min_le_left _ _
  have hm2 : m ≤ t₁.re / ‖t₁‖ := min_le_right _ _
  have hm0 : 0 ≤ m := le_min hα.le (div_nonneg ht.le ht0.le)
  have hre : (-(ρ : ℂ) * cexp (α * I) - t₁ * y).re = -(ρ * Real.cos α) - t₁.re * y := by
    rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  have him : (-(ρ : ℂ) * cexp (α * I) - t₁ * y).im = -(ρ * Real.sin α) - t₁.im * y := by
    rw [Complex.exp_mul_I]; simp [Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hre, him]
  have hs : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
  have hti : |t₁.im| ≤ ‖t₁‖ := abs_im_le_norm t₁
  have k1 : m * |-(ρ * Real.sin α) - t₁.im * y| ≤ m * (ρ + ‖t₁‖ * y) := by
    refine mul_le_mul_of_nonneg_left ?_ hm0
    calc |-(ρ * Real.sin α) - t₁.im * y| ≤ |ρ * Real.sin α| + |t₁.im * y| := by
          rw [show -(ρ * Real.sin α) - t₁.im * y = -(ρ * Real.sin α + t₁.im * y) by ring,
            abs_neg]
          exact abs_add_le _ _
      _ ≤ ρ + ‖t₁‖ * y := by
          rw [abs_mul, abs_mul, abs_of_nonneg hρ, abs_of_nonneg hy]
          gcongr
          · nlinarith
  have k2 : m * ‖t₁‖ ≤ t₁.re := by rwa [le_div_iff₀ ht0] at hm2
  nlinarith [mul_le_mul_of_nonneg_left hm1 hρ, mul_le_mul_of_nonneg_right k2 hy]

end MockTheta.N66
