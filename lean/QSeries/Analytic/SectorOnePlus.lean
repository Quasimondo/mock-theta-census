module

public import QSeries.Analytic.QPochhammerParam
import Mathlib.Tactic

/-!
# Functions `1 + O(|t|)` as `t → 0` in a sector

`OnePlusO f`: for every `κ > 0` there are `C` and `δ > 0` with `‖f t − 1‖ ≤ C‖t‖` whenever
`t ≠ 0`, `κ‖t‖ ≤ Re t` and `‖t‖ < δ` (the sector `|arg t| ≤ arccos κ`). Closed under products,
inverses and powers (`OnePlusO.mul`, `OnePlusO.inv`, `OnePlusO.pow`); contains `e^{at}`
(`OnePlusO.cexp_mul`), functions `1 + g` with `‖g t‖ ≤ e^{−A Re(1/t)}` (`OnePlusO.of_exp_small`)
and `(a; q)_∞` with `‖a‖ ≤ e^{−A Re(1/t)}`, `‖q‖ ≤ e^{−B Re(1/t)}` (`OnePlusO.poch`).
-/

@[expose] public section

open Complex Filter

noncomputable section

namespace QSeries.Analytic

/-- `f t = 1 + O(|t|)` as `t → 0` in every sector `κ‖t‖ ≤ Re t`, `κ > 0`. -/
def OnePlusO (f : ℂ → ℂ) : Prop :=
  ∀ κ : ℝ, 0 < κ → ∃ C δ : ℝ, 0 < δ ∧
    ∀ t : ℂ, t ≠ 0 → κ * ‖t‖ ≤ t.re → ‖t‖ < δ → ‖f t - 1‖ ≤ C * ‖t‖

namespace OnePlusO

theorem one : OnePlusO fun _ ↦ 1 :=
  fun _ _ ↦ ⟨0, 1, one_pos, fun t _ _ _ ↦ by simp⟩

theorem congr {f g : ℂ → ℂ} (hf : OnePlusO f) (h : ∀ t, 0 < t.re → f t = g t) : OnePlusO g := by
  intro κ hκ
  obtain ⟨C, δ, hδ, hb⟩ := hf κ hκ
  refine ⟨C, δ, hδ, fun t ht0 hs hδt ↦ ?_⟩
  have hre : 0 < t.re := lt_of_lt_of_le (mul_pos hκ (norm_pos_iff.2 ht0)) hs
  rw [← h t hre]; exact hb t ht0 hs hδt

theorem mul {f g : ℂ → ℂ} (hf : OnePlusO f) (hg : OnePlusO g) : OnePlusO fun t ↦ f t * g t := by
  intro κ hκ
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := hf κ hκ
  obtain ⟨C₂, δ₂, hδ₂, h₂⟩ := hg κ hκ
  set C₁' := max C₁ 0
  set C₂' := max C₂ 0
  refine ⟨C₁' + C₂' + C₁' * C₂', min (min δ₁ δ₂) 1, by positivity, fun t ht0 hs hδt ↦ ?_⟩
  have ht1 : ‖t‖ < 1 := lt_of_lt_of_le hδt (min_le_right _ _)
  have a1 := (h₁ t ht0 hs (lt_of_lt_of_le hδt ((min_le_left _ _).trans (min_le_left _ _)))).trans
    (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg t))
  have a2 := (h₂ t ht0 hs (lt_of_lt_of_le hδt ((min_le_left _ _).trans (min_le_right _ _)))).trans
    (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (norm_nonneg t))
  have e : f t * g t - 1 = (f t - 1) + (g t - 1) + (f t - 1) * (g t - 1) := by ring
  have hC₁ : 0 ≤ C₁' := le_max_right _ _
  have hC₂ : 0 ≤ C₂' := le_max_right _ _
  have htt : ‖t‖ * ‖t‖ ≤ ‖t‖ := by nlinarith [norm_nonneg t]
  calc ‖f t * g t - 1‖ ≤ ‖f t - 1‖ + ‖g t - 1‖ + ‖f t - 1‖ * ‖g t - 1‖ := by
        rw [e]; refine (norm_add_le _ _).trans ?_
        exact add_le_add (norm_add_le _ _) (norm_mul_le _ _)
    _ ≤ C₁' * ‖t‖ + C₂' * ‖t‖ + (C₁' * ‖t‖) * (C₂' * ‖t‖) := by
        gcongr
    _ ≤ (C₁' + C₂' + C₁' * C₂') * ‖t‖ := by
        have : (C₁' * ‖t‖) * (C₂' * ‖t‖) ≤ C₁' * C₂' * ‖t‖ := by
          rw [show (C₁' * ‖t‖) * (C₂' * ‖t‖) = C₁' * C₂' * (‖t‖ * ‖t‖) by ring]
          exact mul_le_mul_of_nonneg_left htt (mul_nonneg hC₁ hC₂)
        nlinarith

theorem inv {f : ℂ → ℂ} (hf : OnePlusO f) : OnePlusO fun t ↦ (f t)⁻¹ := by
  intro κ hκ
  obtain ⟨C, δ, hδ, h⟩ := hf κ hκ
  set C' := max C 1
  have hC' : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨2 * C', min δ (1 / (2 * C')), by positivity, fun t ht0 hs hδt ↦ ?_⟩
  have hb := (h t ht0 hs (lt_of_lt_of_le hδt (min_le_left _ _))).trans
    (mul_le_mul_of_nonneg_right (le_max_left C 1) (norm_nonneg t))
  have hsmall : C' * ‖t‖ ≤ 1 / 2 := by
    have := lt_of_lt_of_le hδt (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this; nlinarith
  have hf0 : 1 / 2 ≤ ‖f t‖ := by
    have := norm_sub_norm_le (1 : ℂ) (f t)
    rw [norm_one, norm_sub_rev] at this; linarith
  have hfne : f t ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hf0; norm_num at hf0
  rw [show (f t)⁻¹ - 1 = -(f t - 1) / f t by field_simp; ring, norm_div, norm_neg,
    div_le_iff₀ (by linarith)]
  have hb' : ‖f t - 1‖ ≤ C' * ‖t‖ := hb
  nlinarith [mul_le_mul_of_nonneg_left hf0 (by positivity : (0:ℝ) ≤ 2 * C' * ‖t‖)]

theorem pow {f : ℂ → ℂ} (hf : OnePlusO f) (n : ℕ) : OnePlusO fun t ↦ f t ^ n := by
  induction n with
  | zero => simpa using one
  | succ n ih => simpa [pow_succ] using ih.mul hf

theorem div {f g : ℂ → ℂ} (hf : OnePlusO f) (hg : OnePlusO g) : OnePlusO fun t ↦ f t / g t := by
  simpa [div_eq_mul_inv] using hf.mul hg.inv

theorem finset_prod {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} (hf : ∀ i ∈ s, OnePlusO (f i)) :
    OnePlusO fun t ↦ ∏ i ∈ s, f i t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using one
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

theorem half_add {f g : ℂ → ℂ} (hf : OnePlusO f) (hg : OnePlusO g) :
    OnePlusO fun t ↦ (f t + g t) / 2 := by
  intro κ hκ
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := hf κ hκ
  obtain ⟨C₂, δ₂, hδ₂, h₂⟩ := hg κ hκ
  refine ⟨(C₁ + C₂) / 2, min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht0 hs hδt ↦ ?_⟩
  have a1 := h₁ t ht0 hs (lt_of_lt_of_le hδt (min_le_left _ _))
  have a2 := h₂ t ht0 hs (lt_of_lt_of_le hδt (min_le_right _ _))
  rw [show (f t + g t) / 2 - 1 = ((f t - 1) + (g t - 1)) / 2 by ring, norm_div,
    Complex.norm_ofNat]
  have := norm_add_le (f t - 1) (g t - 1)
  linarith

/-- `‖e^z − 1‖ ≤ 2‖z‖` for `‖z‖ ≤ 1`. -/
theorem cexp_mul (a : ℂ) : OnePlusO fun t ↦ cexp (a * t) := by
  intro κ _
  refine ⟨2 * ‖a‖, 1 / (‖a‖ + 1), by positivity, fun t _ _ hδt ↦ ?_⟩
  have h1 : ‖a * t‖ ≤ 1 := by
    rw [norm_mul]
    rw [lt_div_iff₀ (by positivity)] at hδt
    nlinarith [norm_nonneg a, norm_nonneg t]
  calc ‖cexp (a * t) - 1‖ ≤ 2 * ‖a * t‖ := Complex.norm_exp_sub_one_le h1
    _ = 2 * ‖a‖ * ‖t‖ := by rw [norm_mul]; ring

/-- In the sector `κ‖t‖ ≤ Re t`: `Re(1/t) ≥ κ/‖t‖`. -/
lemma re_inv_ge {κ : ℝ} {t : ℂ} (ht0 : t ≠ 0) (hs : κ * ‖t‖ ≤ t.re) : κ / ‖t‖ ≤ (1 / t).re := by
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  rw [one_div, inv_re, Complex.normSq_eq_norm_sq, div_le_div_iff₀ hn (by positivity)]
  nlinarith

/-- `e^{−A Re(1/t)} ≤ ‖t‖/(Aκ)` in the sector `κ‖t‖ ≤ Re t` (`A, κ > 0`). -/
lemma exp_neg_re_inv_le {A κ : ℝ} (hA : 0 < A) (hκ : 0 < κ) {t : ℂ} (ht0 : t ≠ 0)
    (hs : κ * ‖t‖ ≤ t.re) : Real.exp (-(A * (1 / t).re)) ≤ ‖t‖ / (A * κ) := by
  have hn : 0 < ‖t‖ := norm_pos_iff.2 ht0
  have hx : A * κ / ‖t‖ ≤ A * (1 / t).re := by
    have := re_inv_ge ht0 hs
    rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left this hA.le
  have hpos : 0 < A * κ / ‖t‖ := by positivity
  calc Real.exp (-(A * (1 / t).re)) ≤ Real.exp (-(A * κ / ‖t‖)) := Real.exp_le_exp.2 (by linarith)
    _ ≤ 1 / (A * κ / ‖t‖) := by
        rw [Real.exp_neg, ← one_div]
        exact one_div_le_one_div_of_le hpos (by linarith [Real.add_one_le_exp (A * κ / ‖t‖)])
    _ = ‖t‖ / (A * κ) := by field_simp

/-- `1 + g` with `‖g t‖ ≤ e^{−A Re(1/t)}` (for `Re t > 0`) is `1 + O(|t|)`. -/
theorem of_exp_small {g : ℂ → ℂ} {A : ℝ} (hA : 0 < A)
    (hg : ∀ t : ℂ, 0 < t.re → ‖g t - 1‖ ≤ Real.exp (-(A * (1 / t).re))) : OnePlusO g := by
  intro κ hκ
  refine ⟨1 / (A * κ), 1, one_pos, fun t ht0 hs _ ↦ ?_⟩
  have hre : 0 < t.re := lt_of_lt_of_le (mul_pos hκ (norm_pos_iff.2 ht0)) hs
  refine (hg t hre).trans ((exp_neg_re_inv_le hA hκ ht0 hs).trans (le_of_eq ?_))
  ring

/-- `(a; q)_∞` with `‖a t‖ ≤ e^{−A Re(1/t)}`, `‖q t‖ ≤ e^{−B Re(1/t)}` is `1 + O(|t|)`. -/
theorem poch {a q : ℂ → ℂ} {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (ha : ∀ t : ℂ, 0 < t.re → ‖a t‖ ≤ Real.exp (-(A * (1 / t).re)))
    (hq : ∀ t : ℂ, 0 < t.re → ‖q t‖ ≤ Real.exp (-(B * (1 / t).re))) :
    OnePlusO fun t ↦ qPochhammerInf (a t) (q t) := by
  intro κ hκ
  refine ⟨2 * Real.exp 2 / (A * κ), B * κ / 2, by positivity, fun t ht0 hs hδt ↦ ?_⟩
  have hre : 0 < t.re := lt_of_lt_of_le (mul_pos hκ (norm_pos_iff.2 ht0)) hs
  have hpos : 0 < (1 / t).re := by
    rw [one_div, inv_re]; exact div_pos hre (normSq_pos.2 ht0)
  have ha1 : ‖a t‖ ≤ 1 := (ha t hre).trans (by
    rw [Real.exp_le_one_iff]; nlinarith)
  have hq2 : ‖q t‖ ≤ 1 / 2 := by
    refine (hq t hre).trans ((exp_neg_re_inv_le hB hκ ht0 hs).trans ?_)
    rw [div_le_iff₀ (by positivity)]; nlinarith
  calc ‖qPochhammerInf (a t) (q t) - 1‖ ≤ 2 * Real.exp 2 * ‖a t‖ :=
        norm_qPochhammerInf_sub_one_le_mul ha1 hq2
    _ ≤ 2 * Real.exp 2 * (‖t‖ / (A * κ)) := by
        gcongr; exact (ha t hre).trans (exp_neg_re_inv_le hA hκ ht0 hs)
    _ = 2 * Real.exp 2 / (A * κ) * ‖t‖ := by ring

/-- `g + c·e^{−A/t}·G` is `1 + O(|t|)` if `g` and `G` are (`A > 0`). -/
theorem add_exp_small {g G : ℂ → ℂ} (hg : OnePlusO g) (hG : OnePlusO G) (c : ℂ) {A : ℝ}
    (hA : 0 < A) : OnePlusO fun t ↦ g t + c * cexp (-(A / t)) * G t := by
  intro κ hκ
  obtain ⟨C₁, δ₁, hδ₁, h₁⟩ := hg κ hκ
  obtain ⟨C₂, δ₂, hδ₂, h₂⟩ := hG κ hκ
  set C₂' := max C₂ 1
  have hC₂' : 0 < C₂' := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨C₁ + 2 * ‖c‖ / (A * κ), min (min δ₁ δ₂) (1 / C₂'), by positivity,
    fun t ht0 hs hδt ↦ ?_⟩
  have a1 := h₁ t ht0 hs (lt_of_lt_of_le hδt ((min_le_left _ _).trans (min_le_left _ _)))
  have a2 := (h₂ t ht0 hs (lt_of_lt_of_le hδt ((min_le_left _ _).trans (min_le_right _ _)))).trans
    (mul_le_mul_of_nonneg_right (le_max_left C₂ 1) (norm_nonneg t))
  have ht1 : C₂' * ‖t‖ ≤ 1 := by
    have := lt_of_lt_of_le hδt (min_le_right _ _)
    rw [lt_div_iff₀ hC₂'] at this; linarith
  have hG2 : ‖G t‖ ≤ 2 := by
    have := norm_le_norm_add_norm_sub' (G t) 1
    rw [norm_one] at this; linarith
  have he : ‖cexp (-(A / t))‖ ≤ ‖t‖ / (A * κ) := by
    rw [Complex.norm_exp, neg_re, div_eq_mul_one_div, Complex.re_ofReal_mul]
    exact exp_neg_re_inv_le hA hκ ht0 hs
  rw [show g t + c * cexp (-(A / t)) * G t - 1 = (g t - 1) + c * cexp (-(A / t)) * G t by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  calc ‖g t - 1‖ + ‖c‖ * ‖cexp (-(A / t))‖ * ‖G t‖ ≤
      C₁ * ‖t‖ + ‖c‖ * (‖t‖ / (A * κ)) * 2 := by gcongr
    _ = (C₁ + 2 * ‖c‖ / (A * κ)) * ‖t‖ := by field_simp

/-- `‖e^{c/t}‖ = e^{Re c·Re(1/t)}` for real `c`; the norm bound used with `of_exp_small`. -/
lemma norm_cexp_div (c : ℝ) (t : ℂ) : ‖cexp (c / t)‖ = Real.exp (c * (1 / t).re) := by
  rw [Complex.norm_exp, div_eq_mul_one_div, Complex.re_ofReal_mul]

end OnePlusO

end QSeries.Analytic
