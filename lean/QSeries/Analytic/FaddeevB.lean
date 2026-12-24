module

public import QSeries.Analytic.FaddeevProduct
public import QSeries.Analytic.SinhFourier
public import QSeries.Analytic.StripShift
import Mathlib.Tactic

/-!
# Faddeev's integral in the symmetric form `sinh(πbσ)·sinh(πσ/b)`, `Re b > 0`

For `Re b > 0`, `0 < c < min(Re b, Re(1/b))` and `|Im u| < π(Re b + Re(1/b))`,
`F_b(u) = ∫_{Im σ = c} e^{−iuσ}/(4σ·sinh(πbσ)·sinh(πσ/b)) dσ` (`fadB b u c`). In Faddeev's
variable `z` (`u = 2πz`, `ξ = πσ`) this is `log Φ_b(z)` of v16 §1. Unlike `fadInt` (the form
`sinh(πσ)·sinh(πxσ)`, which needs `Re x > 0`), it is defined for every `b` with `Re b > 0`.

* `fadBD_ne_zero`: the denominator does not vanish for `0 < Im σ < min(Re b, Re(1/b))`.
* `fadBD_lower`: a lower bound `κe^{l|t|}`, uniform for `b` near `b₀` and heights in a compact
  interval, for every `l < π(Re b₀ + Re(1/b₀))`.
* `integrable_fadB`, `differentiableOn_fadB`: integrability, holomorphy in `(b, u)`.
* `fadB_height`: independence of the height `c` (`integral_horizontal_eq`).
* `fadB_inv`: `F_{1/b} = F_b`; `fadB_real`: `F_β(u) = fadInt β² (βu) (c/β)` for real `β > 0`.
* `fadB_exp_shift`, `fadB_exp_shift_inv`: the two functional equations
  `e^{F(u − πib^{±1})} = (1 + e^{ub^{±1}})·e^{F(u + πib^{±1})}` (`exp_neg_sinhG_half`).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

/-- The denominator `4σ·sinh(πbσ)·sinh(πσ/b)`. -/
noncomputable def fadBD (b σ : ℂ) : ℂ :=
  4 * σ * Complex.sinh (π * b * σ) * Complex.sinh (π * b⁻¹ * σ)

/-- The integrand `e^{−iuσ}/(4σ·sinh(πbσ)·sinh(πσ/b))`. -/
noncomputable def fadBF (b u σ : ℂ) : ℂ := cexp (-(I * u * σ)) / fadBD b σ

/-- **Faddeev's integral in the symmetric form**:
`∫_{Im σ = c} e^{−iuσ}/(4σ·sinh(πbσ)·sinh(πσ/b)) dσ`. -/
noncomputable def fadB (b u : ℂ) (c : ℝ) : ℂ := ∫ t : ℝ, fadBF b u (t + c * I)

variable {b u : ℂ} {c : ℝ}

lemma fadBD_inv (b σ : ℂ) : fadBD b⁻¹ σ = fadBD b σ := by
  rw [fadBD, fadBD, inv_inv]; ring

lemma fadBF_inv (b u σ : ℂ) : fadBF b⁻¹ u σ = fadBF b u σ := by
  rw [fadBF, fadBF, fadBD_inv]

/-- `F_{1/b} = F_b`. -/
theorem fadB_inv (b u : ℂ) (c : ℝ) : fadB b⁻¹ u c = fadB b u c := by
  simp only [fadB, fadBF_inv]

lemma fadBD_ne_zero {σ : ℂ} (hs : 0 < σ.im) (hb : σ.im < b.re) (hb' : σ.im < (b⁻¹).re) :
    fadBD b σ ≠ 0 := by
  have e : σ = (σ.re : ℂ) + (σ.im : ℂ) * I := (re_add_im σ).symm
  have h1 := sinh_line_ne_zero (a := b) hs hb' σ.re
  have h2 := sinh_line_ne_zero (a := b⁻¹) hs (by rwa [inv_inv]) σ.re
  rw [← e] at h1 h2
  have hσ : σ ≠ 0 := fun h ↦ by rw [h] at hs; simp at hs
  unfold fadBD
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ) h1) h2

lemma continuousAt_fadBD {b₀ : ℂ} (hb₀ : b₀ ≠ 0) (σ₀ : ℂ) :
    ContinuousAt (fun p : ℂ × ℂ ↦ fadBD p.1 p.2) (b₀, σ₀) := by
  unfold fadBD
  have : ContinuousAt (fun p : ℂ × ℂ ↦ p.1⁻¹) (b₀, σ₀) :=
    (continuousAt_inv₀ hb₀).comp continuous_fst.continuousAt
  fun_prop (disch := assumption)

/-- `‖sinh(πaσ)‖ ≥ e^{π(|Re σ|·Re a − Im σ·|Im a|)}/4` when the exponent is `≥ 1/2`, `Im σ ≥ 0`. -/
lemma norm_sinh_line_ge {a σ : ℂ} (ha : 0 ≤ a.re) (hs : 0 ≤ σ.im)
    (h : 1 / 2 ≤ π * (|σ.re| * a.re - σ.im * |a.im|)) :
    Real.exp (π * (|σ.re| * a.re - σ.im * |a.im|)) / 4 ≤ ‖Complex.sinh (π * a * σ)‖ := by
  set X := π * (|σ.re| * a.re - σ.im * |a.im|)
  have hre : X ≤ |(π * a * σ).re| := by
    rw [re_ofReal_pi_mul_mul, abs_mul, abs_of_pos Real.pi_pos]
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have h1 : |a.im * σ.im| = σ.im * |a.im| := by rw [abs_mul, abs_of_nonneg hs, mul_comm]
    have h2 : |a.re * σ.re| = |σ.re| * a.re := by rw [abs_mul, abs_of_nonneg ha, mul_comm]
    have h3 := abs_sub_abs_le_abs_sub (a.re * σ.re) (a.im * σ.im)
    linarith
  have hs1 := norm_sinh_ge (π * a * σ)
  have he1 : Real.exp X ≤ Real.exp |(π * a * σ).re| := Real.exp_le_exp.2 hre
  have he2 := exp_sub_exp_neg_ge (y := |(π * a * σ).re|) (h.trans hre)
  linarith

/-- **A locally uniform lower bound for the denominator**: near `b₀` and for heights
`s ∈ [c₁, c₂]` with `0 < c₁ ≤ c₂ < min(Re b₀, Re(1/b₀))`,
`‖4σ·sinh(πbσ)·sinh(πσ/b)‖ ≥ κe^{l|t|}`, `σ = t + is`, for every `l < π(Re b₀ + Re(1/b₀))`. -/
theorem fadBD_lower {b₀ : ℂ} {c₁ c₂ l : ℝ} (hc₁ : 0 < c₁) (hc₁₂ : c₁ ≤ c₂)
    (hc₂ : c₂ < b₀.re) (hc₂' : c₂ < (b₀⁻¹).re) (hl : l < π * (b₀.re + (b₀⁻¹).re)) :
    ∃ r > 0, ∃ κ > 0, ∀ b ∈ closedBall b₀ r, c₂ < b.re ∧ c₂ < (b⁻¹).re ∧
      ∀ s ∈ Icc c₁ c₂, ∀ t : ℝ, κ * Real.exp (l * |t|) ≤ ‖fadBD b (t + s * I)‖ := by
  have hpi := Real.pi_pos
  have hb₀ : b₀ ≠ 0 := by rintro rfl; simp at hc₂; linarith
  set μ := (l / π + (b₀.re + (b₀⁻¹).re)) / 2 with hμ
  have hlμ : l ≤ π * μ := by
    rw [hμ]; have : l / π < b₀.re + (b₀⁻¹).re := by rwa [div_lt_iff₀' hpi]
    rw [mul_div_assoc', le_div_iff₀ (by norm_num : (0 : ℝ) < 2)]
    have : π * (l / π) = l := by field_simp
    nlinarith
  have hμ0 : μ < b₀.re + (b₀⁻¹).re := by
    rw [hμ]; have : l / π < b₀.re + (b₀⁻¹).re := by rwa [div_lt_iff₀' hpi]
    linarith
  set B := |b₀.im| + |(b₀⁻¹).im| + 1
  have hcI : ContinuousAt (fun b : ℂ ↦ b⁻¹) b₀ := continuousAt_inv₀ hb₀
  have ev1 : ∀ᶠ b in 𝓝 b₀, c₂ < b.re ∧ c₂ < (b⁻¹).re :=
    (continuousAt_const.eventually_lt continuous_re.continuousAt hc₂).and
      (continuousAt_const.eventually_lt (continuous_re.continuousAt.comp hcI) hc₂')
  have ev2 : ∀ᶠ b in 𝓝 b₀, μ < b.re + (b⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.add
      (continuous_re.continuousAt.comp hcI)) hμ0
  have ev3 : ∀ᶠ b in 𝓝 b₀, |b.im| ≤ B ∧ |(b⁻¹).im| ≤ B := by
    have h1 : ∀ᶠ b in 𝓝 b₀, |b.im| < |b₀.im| + 1 :=
      (continuous_abs.continuousAt.comp continuous_im.continuousAt).eventually_lt
        continuousAt_const (by show |b₀.im| < |b₀.im| + 1; linarith)
    have h2 : ∀ᶠ b in 𝓝 b₀, |(b⁻¹).im| < |(b₀⁻¹).im| + 1 :=
      ((continuous_abs.continuousAt.comp continuous_im.continuousAt).comp hcI).eventually_lt
        continuousAt_const (by simp)
    filter_upwards [h1, h2] with b h1 h2
    exact ⟨by linarith [abs_nonneg (b₀⁻¹).im], by linarith [abs_nonneg b₀.im]⟩
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (ev1.and (ev2.and ev3))
  set r := ρ / 2
  have hr : 0 < r := by positivity
  have hcb : ∀ b ∈ closedBall b₀ r, dist b b₀ < ρ := fun b hb ↦
    (mem_closedBall.1 hb).trans_lt (by simp only [r]; linarith)
  have hm₀ : 0 < c₂ := hc₁.trans_le hc₁₂
  set T := max 1 ((1 / 2 + π * c₂ * B) / (π * c₂))
  have hT1 : 1 ≤ T := le_max_left _ _
  -- the tail `|t| ≥ T`
  have htail : ∀ b ∈ closedBall b₀ r, ∀ s ∈ Icc c₁ c₂, ∀ t : ℝ, T ≤ |t| →
      Real.exp (-(2 * π * c₂ * B)) / 4 * Real.exp (l * |t|) ≤ ‖fadBD b (t + s * I)‖ := by
    intro b hb s hs t ht
    obtain ⟨⟨h1, h1'⟩, h2, h3, h3'⟩ := hball (hcb b hb)
    have hs0 : 0 ≤ s := hc₁.le.trans hs.1
    have hT2 : (1 / 2 + π * c₂ * B) / (π * c₂) ≤ |t| := (le_max_right _ _).trans ht
    have hT3 : 1 / 2 + π * c₂ * B ≤ π * c₂ * |t| := by rwa [div_le_iff₀' (by positivity)] at hT2
    have hsB : s * |b.im| ≤ c₂ * B := mul_le_mul hs.2 h3 (abs_nonneg _) hm₀.le
    have hsB' : s * |(b⁻¹).im| ≤ c₂ * B := mul_le_mul hs.2 h3' (abs_nonneg _) hm₀.le
    have hre : ((t : ℂ) + s * I).re = t := by simp
    have him : ((t : ℂ) + s * I).im = s := by simp
    have hA : 1 / 2 ≤ π * (|((t : ℂ) + s * I).re| * b.re - ((t : ℂ) + s * I).im * |b.im|) := by
      rw [hre, him]
      have : c₂ * |t| ≤ b.re * |t| := mul_le_mul_of_nonneg_right h1.le (abs_nonneg t)
      nlinarith
    have hA' : 1 / 2 ≤ π * (|((t : ℂ) + s * I).re| * (b⁻¹).re -
        ((t : ℂ) + s * I).im * |(b⁻¹).im|) := by
      rw [hre, him]
      have : c₂ * |t| ≤ (b⁻¹).re * |t| := mul_le_mul_of_nonneg_right h1'.le (abs_nonneg t)
      nlinarith
    have hbre : 0 ≤ b.re := hm₀.le.trans h1.le
    have hbre' : 0 ≤ (b⁻¹).re := hm₀.le.trans h1'.le
    have hs1 := norm_sinh_line_ge hbre (by rw [him]; exact hs0) hA
    have hs2 := norm_sinh_line_ge hbre' (by rw [him]; exact hs0) hA'
    rw [hre, him] at hs1 hs2
    have hσ : 4 ≤ ‖(4 : ℂ) * (t + s * I)‖ := by
      rw [norm_mul, Complex.norm_ofNat]
      have : |t| ≤ ‖(t : ℂ) + s * I‖ := by
        have := abs_re_le_norm ((t : ℂ) + s * I); simpa using this
      linarith
    have hexp : Real.exp (-(2 * π * c₂ * B)) * Real.exp (l * |t|) ≤
        Real.exp (π * (|t| * b.re - s * |b.im|)) *
          Real.exp (π * (|t| * (b⁻¹).re - s * |(b⁻¹).im|)) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : l * |t| ≤ π * μ * |t| := mul_le_mul_of_nonneg_right hlμ (abs_nonneg t)
      have : π * μ * |t| ≤ π * (b.re + (b⁻¹).re) * |t| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2.le hpi.le) (abs_nonneg t)
      nlinarith
    rw [fadBD, norm_mul, norm_mul]
    calc Real.exp (-(2 * π * c₂ * B)) / 4 * Real.exp (l * |t|)
        ≤ 4 * (Real.exp (π * (|t| * b.re - s * |b.im|)) / 4) *
          (Real.exp (π * (|t| * (b⁻¹).re - s * |(b⁻¹).im|)) / 4) := by nlinarith
      _ ≤ _ := by gcongr
  -- the compact part
  set K := closedBall b₀ r ×ˢ (Icc c₁ c₂ ×ˢ Icc (-T) T)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod (isCompact_Icc.prod isCompact_Icc)
  have hne : K.Nonempty := ⟨(b₀, c₁, 0), mem_closedBall_self hr.le, ⟨le_rfl, hc₁₂⟩,
    by constructor <;> linarith⟩
  have hcont : ContinuousOn (fun p : ℂ × ℝ × ℝ ↦ ‖fadBD p.1 (p.2.2 + p.2.1 * I)‖) K := by
    intro p hp
    have hp0 : p.1 ≠ 0 := by
      intro h; have := (hball (hcb p.1 hp.1)).1.1; rw [h] at this; simp at this; linarith
    refine ContinuousAt.continuousWithinAt ?_
    refine continuous_norm.continuousAt.comp ?_
    exact (continuousAt_fadBD hp0 _).comp (f := fun p : ℂ × ℝ × ℝ ↦ (p.1, (p.2.2 : ℂ) +
      p.2.1 * I)) (by fun_prop)
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne hcont
  have hm : 0 < ‖fadBD p.1 (p.2.2 + p.2.1 * I)‖ := by
    obtain ⟨⟨h1, h1'⟩, -⟩ := hball (hcb p.1 hp.1)
    refine norm_pos_iff.2 (fadBD_ne_zero ?_ ?_ ?_) <;> simp only [add_im, ofReal_im,
      mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one, zero_add, sub_zero, add_zero]
    · exact hc₁.trans_le hp.2.1.1
    · exact hp.2.1.2.trans_lt h1
    · exact hp.2.1.2.trans_lt h1'
  set m := ‖fadBD p.1 (p.2.2 + p.2.1 * I)‖
  refine ⟨r, hr, min (Real.exp (-(2 * π * c₂ * B)) / 4) (m * Real.exp (-(|l| * T))),
    lt_min (by positivity) (by positivity), fun b hb ↦ ⟨(hball (hcb b hb)).1.1,
      (hball (hcb b hb)).1.2, fun s hs t ↦ ?_⟩⟩
  rcases le_or_gt T |t| with ht | ht
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
      (htail b hb s hs t ht)
  · have hmem : (b, s, t) ∈ K :=
      ⟨hb, hs, by constructor <;> linarith [neg_abs_le t, le_abs_self t]⟩
    have h1 : m ≤ ‖fadBD b (t + s * I)‖ := hmin hmem
    have h2 : Real.exp (-(|l| * T)) * Real.exp (l * |t|) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have : l * |t| ≤ |l| * T := by
        calc l * |t| ≤ |l| * |t| := mul_le_mul_of_nonneg_right (le_abs_self l) (abs_nonneg t)
          _ ≤ |l| * T := mul_le_mul_of_nonneg_left ht.le (abs_nonneg l)
      linarith
    calc min (Real.exp (-(2 * π * c₂ * B)) / 4) (m * Real.exp (-(|l| * T))) * Real.exp (l * |t|)
        ≤ m * Real.exp (-(|l| * T)) * Real.exp (l * |t|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = m * (Real.exp (-(|l| * T)) * Real.exp (l * |t|)) := by ring
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left h2 hm.le
      _ ≤ _ := by rw [mul_one]; exact h1

/-- The pointwise bound of the integrand from a lower bound of the denominator. -/
lemma norm_fadBF_le {b u : ℂ} {s κ l ρ : ℝ} (hκ : 0 < κ) (hs : 0 ≤ s) (hρ : |u.re| ≤ ρ)
    {t : ℝ} (hden : κ * Real.exp (l * |t|) ≤ ‖fadBD b (t + s * I)‖) :
    ‖fadBF b u (t + s * I)‖ ≤ Real.exp (s * ρ) / κ * Real.exp (-((l - |u.im|) * |t|)) := by
  have hd0 : 0 < ‖fadBD b (t + s * I)‖ := lt_of_lt_of_le (by positivity) hden
  rw [fadBF, norm_div, norm_cexp_neg_I_mul, div_le_iff₀ hd0]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_zero,
    add_zero, add_im, mul_im, zero_add]
  have h1 : u.im * t ≤ |u.im| * |t| := by rw [← abs_mul]; exact le_abs_self _
  have h2 : u.re * s ≤ s * ρ := by
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hρ) hs
  calc Real.exp (u.im * t + u.re * s)
      ≤ Real.exp (s * ρ) / κ * Real.exp (-((l - |u.im|) * |t|)) * (κ * Real.exp (l * |t|)) := by
        rw [show Real.exp (s * ρ) / κ * Real.exp (-((l - |u.im|) * |t|)) *
            (κ * Real.exp (l * |t|)) = Real.exp (s * ρ + -((l - |u.im|) * |t|) + l * |t|) by
          rw [Real.exp_add, Real.exp_add]; field_simp]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left hden (by positivity)

lemma continuous_fadBF_line (hc : 0 < c) (hcb : c < b.re) (hcb' : c < (b⁻¹).re) (u : ℂ) :
    Continuous fun t : ℝ ↦ fadBF b u (t + c * I) := by
  have hb : b ≠ 0 := by rintro rfl; simp at hcb; linarith
  refine continuous_iff_continuousAt.2 fun t ↦ ?_
  unfold fadBF
  refine ContinuousAt.div (by fun_prop) ?_ (fadBD_ne_zero (by simpa using hc) (by simpa using hcb)
    (by simpa using hcb'))
  exact (continuousAt_fadBD hb _).comp (f := fun t : ℝ ↦ (b, (t : ℂ) + c * I)) (by fun_prop)

/-- The integrand is integrable. -/
theorem integrable_fadB (hc : 0 < c) (hcb : c < b.re) (hcb' : c < (b⁻¹).re)
    (hu : |u.im| < π * (b.re + (b⁻¹).re)) : Integrable fun t : ℝ ↦ fadBF b u (t + c * I) := by
  set l := (|u.im| + π * (b.re + (b⁻¹).re)) / 2
  obtain ⟨r, hr, κ, hκ, hb⟩ := fadBD_lower (b₀ := b) (l := l) hc le_rfl hcb hcb'
    (by simp only [l]; linarith)
  have hl : 0 < l - |u.im| := by simp only [l]; linarith
  refine ((integrable_exp_neg_mul_abs hl).const_mul (Real.exp (c * |u.re|) / κ)).mono'
    (continuous_fadBF_line hc hcb hcb' u).aestronglyMeasurable (Eventually.of_forall fun t ↦ ?_)
  exact norm_fadBF_le hκ hc.le le_rfl ((hb b (mem_closedBall_self hr.le)).2.2 c ⟨le_rfl, le_rfl⟩ t)

/-- The domain `c < min(Re b, Re(1/b))`, `|Im u| < π(Re b + Re(1/b))` of `fadB · · c`. -/
def fadBDom (c : ℝ) : Set (ℂ × ℂ) :=
  {p | c < p.1.re ∧ c < (p.1⁻¹).re ∧ |p.2.im| < π * (p.1.re + (p.1⁻¹).re)}

lemma isOpen_fadBDom {c : ℝ} (hc : 0 < c) : IsOpen (fadBDom c) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨b, u⟩ ⟨h1, h2, h3⟩
  have hb : b ≠ 0 := by rintro rfl; simp at h1; linarith
  have hcI : ContinuousAt (fun p : ℂ × ℂ ↦ p.1⁻¹) (b, u) :=
    (continuousAt_inv₀ hb).comp continuous_fst.continuousAt
  have e1 : ∀ᶠ p : ℂ × ℂ in 𝓝 (b, u), c < p.1.re :=
    continuousAt_const.eventually_lt (continuous_re.comp continuous_fst).continuousAt h1
  have e2 : ∀ᶠ p : ℂ × ℂ in 𝓝 (b, u), c < (p.1⁻¹).re :=
    continuousAt_const.eventually_lt (continuous_re.continuousAt.comp hcI) h2
  have e3 : ∀ᶠ p : ℂ × ℂ in 𝓝 (b, u), |p.2.im| < π * (p.1.re + (p.1⁻¹).re) :=
    (continuous_abs.comp (continuous_im.comp continuous_snd)).continuousAt.eventually_lt
      (continuousAt_const.mul ((continuous_re.comp continuous_fst).continuousAt.add
        (continuous_re.continuousAt.comp hcI))) h3
  filter_upwards [e1, e2, e3] with p q1 q2 q3 using ⟨q1, q2, q3⟩

/-- **`fadB` is holomorphic in `(b, u)`** on its domain. -/
theorem differentiableOn_fadB (hc : 0 < c) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ fadB p.1 p.2 c) (fadBDom c) := by
  refine differentiableOn_integral_of_locally_bounded
    (F := fun (p : ℂ × ℂ) (t : ℝ) ↦ fadBF p.1 p.2 (t + c * I)) (isOpen_fadBDom hc)
    (fun p hp ↦ (continuous_fadBF_line hc hp.1 hp.2.1 p.2).aestronglyMeasurable)
    (fun t ↦ ?_) ?_
  · intro p hp
    have hb : p.1 ≠ 0 := by intro h; have := hp.1; rw [h] at this; simp at this; linarith
    have hne := fadBD_ne_zero (b := p.1) (σ := t + c * I) (by simpa using hc)
      (by simpa using hp.1) (by simpa using hp.2.1)
    refine DifferentiableAt.differentiableWithinAt ?_
    have hI : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ q.1⁻¹) p :=
      (differentiableAt_inv hb).comp p differentiableAt_fst
    have hs2 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦
        Complex.sinh (π * q.1⁻¹ * ((t : ℂ) + c * I))) p :=
      Complex.differentiable_sinh.differentiableAt.comp p
        (((differentiableAt_const _).mul hI).mul (differentiableAt_const _))
    have hs1 : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦
        4 * ((t : ℂ) + c * I) * Complex.sinh (π * q.1 * ((t : ℂ) + c * I))) p := by fun_prop
    have hnum : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ cexp (-(I * q.2 * ((t : ℂ) + c * I)))) p := by
      fun_prop
    show DifferentiableAt ℂ (fun q : ℂ × ℂ ↦ cexp (-(I * q.2 * ((t : ℂ) + c * I))) *
      (4 * ((t : ℂ) + c * I) * Complex.sinh (π * q.1 * ((t : ℂ) + c * I)) *
        Complex.sinh (π * q.1⁻¹ * ((t : ℂ) + c * I)))⁻¹) p
    have hden : DifferentiableAt ℂ (fun q : ℂ × ℂ ↦
        4 * ((t : ℂ) + c * I) * Complex.sinh (π * q.1 * ((t : ℂ) + c * I)) *
          Complex.sinh (π * q.1⁻¹ * ((t : ℂ) + c * I))) p := hs1.mul hs2
    refine hnum.mul (hden.inv ?_)
    simpa [fadBD] using hne
  · rintro ⟨b₀, u₀⟩ ⟨h1, h2, h3⟩
    simp only at h1 h2 h3
    set l := (|u₀.im| + π * (b₀.re + (b₀⁻¹).re)) / 2 with hl
    obtain ⟨r, hr, κ, hκ, hb⟩ := fadBD_lower (b₀ := b₀) (l := l) hc le_rfl h1 h2
      (by rw [hl]; linarith)
    set ρ := min r (min ((l - |u₀.im|) / 2) 1) with hρ
    have hρ0 : 0 < ρ := lt_min hr (lt_min (by rw [hl]; linarith) one_pos)
    refine ⟨ρ, hρ0, fun t ↦ Real.exp (c * (|u₀.re| + 1)) / κ *
      Real.exp (-((l - |u₀.im|) / 2 * |t|)), ?_, ?_⟩
    · exact (integrable_exp_neg_mul_abs (by rw [hl]; linarith)).const_mul _
    · rintro ⟨b, u⟩ hy t
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hy
      simp only at hy ⊢
      have hbm : b ∈ closedBall b₀ r :=
        mem_closedBall.2 (by rw [dist_eq_norm]; exact hy.1.le.trans (min_le_left _ _))
      have hρ1 : ρ ≤ (l - |u₀.im|) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have him : |u.im| ≤ |u₀.im| + ρ := by
        have := abs_im_le_norm (u - u₀); rw [sub_im] at this
        linarith [abs_sub_abs_le_abs_sub u.im u₀.im, hy.2]
      have hre : |u.re| ≤ |u₀.re| + 1 := by
        have := abs_re_le_norm (u - u₀); rw [sub_re] at this
        linarith [abs_sub_abs_le_abs_sub u.re u₀.re, hy.2]
      refine (norm_fadBF_le hκ hc.le hre ((hb b hbm).2.2 c ⟨le_rfl, le_rfl⟩ t)).trans ?_
      gcongr
      linarith

/-- **Independence of the height**: for `0 < c₁, c₂ < min(Re b, Re(1/b))`,
`F_b(u)` is the same on the lines `Im σ = c₁` and `Im σ = c₂`. -/
theorem fadB_height {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hb₁ : c₁ < b.re)
    (hb₁' : c₁ < (b⁻¹).re) (hb₂ : c₂ < b.re) (hb₂' : c₂ < (b⁻¹).re)
    (hu : |u.im| < π * (b.re + (b⁻¹).re)) : fadB b u c₁ = fadB b u c₂ := by
  wlog h12 : c₁ ≤ c₂ generalizing c₁ c₂
  · exact (this hc₂ hc₁ hb₂ hb₂' hb₁ hb₁' (le_of_not_ge h12)).symm
  have hb : b ≠ 0 := by rintro rfl; simp at hb₁; linarith
  set l := (|u.im| + π * (b.re + (b⁻¹).re)) / 2
  obtain ⟨r, hr, κ, hκ, hbd⟩ := fadBD_lower (b₀ := b) (l := l) hc₁ h12 hb₂ hb₂'
    (by simp only [l]; linarith)
  have hl : 0 < l - |u.im| := by simp only [l]; linarith
  have hbb := (hbd b (mem_closedBall_self hr.le)).2.2
  refine integral_horizontal_eq (C := Real.exp (c₂ * |u.re|) / κ) (κ := l - |u.im|) ?_ hl ?_
  · intro z hz
    rw [uIcc_of_le h12] at hz
    have hne : fadBD b z ≠ 0 := fadBD_ne_zero (hc₁.trans_le hz.1) (hz.2.trans_lt hb₂)
      (hz.2.trans_lt hb₂')
    unfold fadBF
    refine DifferentiableAt.div (by fun_prop) ?_ hne
    unfold fadBD; fun_prop
  · intro t s hs
    rw [uIcc_of_le h12] at hs
    refine (norm_fadBF_le hκ (hc₁.le.trans hs.1) le_rfl (hbb s hs t)).trans ?_
    gcongr
    exact hs.2

/-- **The real case**: for real `β > 0`, `F_β(u) = fadInt β² (βu) (c/β)` (substitution
`t = βs`). -/
theorem fadB_real {β : ℝ} (hβ : 0 < β) (u : ℂ) (c : ℝ) :
    fadB β u c = fadInt ((β : ℂ) ^ 2) (β * u) (c / β) := by
  have hβ0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have h := Measure.integral_comp_mul_left (fun t : ℝ ↦ fadBF β u (t + c * I)) β
  rw [abs_of_pos (inv_pos.2 hβ)] at h
  rw [fadB, fadInt, show (∫ t : ℝ, fadBF β u (t + c * I)) =
      β • ∫ s : ℝ, fadBF β u ((β * s : ℝ) + c * I) by
    rw [h, smul_smul, mul_inv_cancel₀ hβ.ne', one_smul] ]
  rw [← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [real_smul]
  have e : ((β * s : ℝ) : ℂ) + c * I = β * ((s : ℂ) + ((c / β : ℝ) : ℂ) * I) := by
    push_cast; field_simp
  rw [e, fadBF, fadBD, fadDen]
  push_cast
  have e2 : (π : ℂ) * β * (β * (s + c / β * I)) = π * β ^ 2 * (s + c / β * I) := by ring
  have e3 : (π : ℂ) * (β : ℂ)⁻¹ * (β * (s + c / β * I)) = π * (s + c / β * I) := by
    field_simp
  rw [e2, e3, show -(I * u * (β * (s + c / β * I))) = -(I * (β * u) * (s + c / β * I)) by ring]
  field_simp

/-- **The functional equation in the direction `ib`**: for `|Im u| < π Re(1/b)`,
`e^{F(u − πib)} = (1 + e^{ub})·e^{F(u + πib)}`. -/
theorem fadB_exp_shift (hc : 0 < c) (hcb : c < b.re) (hcb' : c < (b⁻¹).re)
    (hu : |u.im| < π * (b⁻¹).re) :
    cexp (fadB b (u - π * I * b) c) = (1 + cexp (u * b)) * cexp (fadB b (u + π * I * b) c) := by
  have hpi := Real.pi_pos
  have hb : b ≠ 0 := by rintro rfl; simp at hcb; linarith
  have hbr : 0 < b.re := hc.trans hcb
  have e1 : (u - π * I * b).im = u.im - π * b.re := by simp [mul_im]
  have e2 : (u + π * I * b).im = u.im + π * b.re := by simp [mul_im]
  have hb1 := abs_add_sub_lt (by positivity : (0 : ℝ) ≤ π * b.re) hu
  have i1 := integrable_fadB (u := u - π * I * b) hc hcb hcb' (by rw [e1]; nlinarith [hb1.1])
  have i2 := integrable_fadB (u := u + π * I * b) hc hcb hcb' (by rw [e2]; nlinarith [hb1.2])
  have hd : fadB b (u - π * I * b) c - fadB b (u + π * I * b) c = -(sinhG b⁻¹ u c / 2) := by
    rw [fadB, fadB, ← integral_sub i1 i2, sinhG, ← integral_div, ← integral_neg]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    simp only
    have hne := fadBD_ne_zero (b := b) (σ := t + c * I) (by simpa using hc) (by simpa using hcb)
      (by simpa using hcb')
    rw [fadBF, fadBF]
    unfold fadBD at hne ⊢
    set σ : ℂ := t + c * I
    have hS1 : Complex.sinh (π * b * σ) ≠ 0 := fun h ↦ hne (by rw [h]; ring)
    have hS2 : Complex.sinh (π * b⁻¹ * σ) ≠ 0 := fun h ↦ hne (by rw [h]; ring)
    have hσ : σ ≠ 0 := fun h ↦ hne (by rw [h]; ring)
    have ea : cexp (-(I * (u - π * I * b) * σ)) = cexp (-(I * u * σ)) * cexp (-(π * b * σ)) := by
      rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
    have eb : cexp (-(I * (u + π * I * b) * σ)) = cexp (-(I * u * σ)) * cexp (π * b * σ) := by
      rw [← Complex.exp_add]; congr 1; ring_nf; rw [I_sq]; ring
    have es : cexp (-(π * b * σ)) - cexp (π * b * σ) = -(2 * Complex.sinh (π * b * σ)) := by
      rw [Complex.two_sinh]; ring
    rw [ea, eb, ← sub_div, ← mul_sub, es]
    generalize Complex.sinh (π * b * σ) = S1 at hS1 ⊢
    generalize Complex.sinh (π * b⁻¹ * σ) = S2 at hS2 ⊢
    generalize cexp (-(I * u * σ)) = E
    field_simp
    ring
  have hG := exp_neg_sinhG_half (a := b⁻¹) (w := u) (c := c) (by
    rw [inv_re]; exact div_pos hbr (normSq_pos.2 hb)) hc (by rwa [inv_inv]) hu
  rw [div_inv_eq_mul] at hG
  rw [show fadB b (u - π * I * b) c = fadB b (u + π * I * b) c + -(sinhG b⁻¹ u c / 2) by
    linear_combination hd, Complex.exp_add, hG]
  ring

/-- **The functional equation in the direction `i/b`**: for `|Im u| < π Re b`,
`e^{F(u − πi/b)} = (1 + e^{u/b})·e^{F(u + πi/b)}`. -/
theorem fadB_exp_shift_inv (hc : 0 < c) (hcb : c < b.re) (hcb' : c < (b⁻¹).re)
    (hu : |u.im| < π * b.re) :
    cexp (fadB b (u - π * I * b⁻¹) c) =
      (1 + cexp (u * b⁻¹)) * cexp (fadB b (u + π * I * b⁻¹) c) := by
  have h := fadB_exp_shift (b := b⁻¹) (u := u) hc hcb' (by rwa [inv_inv]) (by rwa [inv_inv])
  rwa [fadB_inv, fadB_inv] at h

end QSeries.Analytic
