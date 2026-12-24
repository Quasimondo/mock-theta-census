module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import QSeries.Analytic.QPochhammerParam
public import QSeries.Analytic.ParamHolo
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic

/-!
# Faddeev's integral for the quantum dilogarithm
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

/-- The denominator `4σ·sinh(πσ)·sinh(πxσ)` of Faddeev's integrand, `σ = t + ic`. -/
noncomputable def fadDen (x : ℂ) (c t : ℝ) : ℂ :=
  4 * (t + c * I) * Complex.sinh (π * (t + c * I)) * Complex.sinh (π * x * (t + c * I))

/-- **Faddeev's integral** `∫_{Im σ = c} e^{−iwσ}/(4σ·sinh(πσ)·sinh(πxσ)) dσ`. -/
noncomputable def fadInt (x w : ℂ) (c : ℝ) : ℂ :=
  ∫ t : ℝ, cexp (-(I * w * (t + c * I))) / fadDen x c t

lemma norm_cexp_fad (w : ℂ) (c t : ℝ) :
    ‖cexp (-(I * w * (t + c * I)))‖ = Real.exp (w.im * t + c * w.re) := by
  rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]; ring

lemma norm_sinh_ge (z : ℂ) :
    (Real.exp |z.re| - Real.exp (-|z.re|)) / 2 ≤ ‖Complex.sinh z‖ := by
  have h := abs_norm_sub_norm_le (cexp z) (cexp (-z))
  rw [Complex.norm_exp, Complex.norm_exp, neg_re] at h
  have e : Complex.sinh z = (cexp z - cexp (-z)) / 2 := by
    rw [← Complex.two_sinh]; ring
  rw [e, norm_div, Complex.norm_two]
  refine div_le_div_of_nonneg_right (le_trans ?_ h) (by norm_num)
  rcases abs_cases z.re with ⟨h1, _⟩ | ⟨h1, _⟩
  · rw [h1]; exact le_abs_self _
  · rw [h1, neg_neg, abs_sub_comm]; exact le_abs_self _

lemma sinh_ne_zero_of {z : ℂ} (h : ∀ k : ℤ, z ≠ -(k * π * I)) : Complex.sinh z ≠ 0 := by
  intro h0
  have h1 : Complex.sin (z * I) = 0 := by rw [Complex.sin_mul_I, h0, zero_mul]
  obtain ⟨k, hk⟩ := Complex.sin_eq_zero_iff.1 h1
  refine h k ?_
  have : z = z * I * (-I) := by rw [mul_assoc, show I * -I = 1 by rw [mul_neg, I_mul_I]; ring,
    mul_one]
  rw [this, hk]; ring

lemma fadDen_ne_zero {x : ℂ} {c : ℝ} (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re) (t : ℝ) :
    fadDen x c t ≠ 0 := by
  have hx : x ≠ 0 := by rintro rfl; simp at hcx; linarith
  have hσ : (t : ℂ) + c * I ≠ 0 := fun h ↦ by
    have := congrArg Complex.im h; simp at this; linarith
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hσ) ?_) ?_
  · refine sinh_ne_zero_of fun k hk ↦ ?_
    have h2 : (t : ℂ) + c * I = -(k * I) := by
      have hp : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      apply mul_left_cancel₀ hp; rw [hk]; ring
    have h3 := congrArg Complex.im h2
    simp at h3
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      linarith
    · rw [hk0] at h3; simp at h3; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      linarith
  · refine sinh_ne_zero_of fun k hk ↦ ?_
    have h2 : (t : ℂ) + c * I = -(k * I) * x⁻¹ := by
      have hp : (π : ℂ) * x ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) hx
      apply mul_left_cancel₀ hp; rw [hk]; field_simp
    have h3 := congrArg Complex.im h2
    simp [mul_im] at h3
    rw [inv_re] at hcx
    have hr : 0 < x.re / normSq x := hc.trans hcx
    rcases lt_trichotomy k 0 with hk0 | hk0 | hk0
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
      nlinarith
    · rw [hk0] at h3; simp at h3; linarith
    · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
      nlinarith

lemma continuous_fadDen (c : ℝ) : Continuous fun p : ℂ × ℝ ↦ fadDen p.1 c p.2 := by
  unfold fadDen; fun_prop

lemma exp_sub_exp_neg_ge {y : ℝ} (hy : 1 / 2 ≤ y) :
    Real.exp y / 2 ≤ Real.exp y - Real.exp (-y) := by
  have h1 : Real.exp (-y) * Real.exp y = 1 := by rw [← Real.exp_add]; simp
  have h2 : 2 ≤ Real.exp y * Real.exp y := by
    rw [← Real.exp_add]
    have := Real.add_one_le_exp (y + y)
    linarith
  nlinarith [Real.exp_pos y, Real.exp_pos (-y)]

/-- A locally uniform lower bound `‖4σ·sinh(πσ)·sinh(πxσ)‖ ≥ κ·e^{λ|t|}` for every
`λ < π(1 + Re x₀)`. -/
theorem fadDen_lower {x₀ : ℂ} {c l : ℝ} (hx₀ : 0 < x₀.re) (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x₀⁻¹).re) (hl : l < π * (1 + x₀.re)) :
    ∃ r > 0, ∃ κ > 0, ∀ x ∈ closedBall x₀ r, 0 < x.re ∧ c < (x⁻¹).re ∧
      ∀ t : ℝ, κ * Real.exp (l * |t|) ≤ ‖fadDen x c t‖ := by
  have hpi := Real.pi_pos
  have hopen : IsOpen {x : ℂ | 0 < x.re ∧ c < (x⁻¹).re} := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have h1 : {x : ℂ | 0 < x.re} ∈ 𝓝 x :=
      (isOpen_lt continuous_const continuous_re).mem_nhds hx.1
    have h2 : {x : ℂ | c < (x⁻¹).re} ∈ 𝓝 x :=
      (continuous_re.continuousAt.comp (continuousAt_inv₀ hx0)).preimage_mem_nhds
        (isOpen_Ioi.mem_nhds hx.2)
    filter_upwards [h1, h2] with y hy1 hy2 using ⟨hy1, hy2⟩
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 (hopen.inter (isOpen_lt continuous_const
    continuous_re)) x₀ ⟨⟨hx₀, hcx⟩, hx₀⟩
  set r := min (r₁ / 2) (min ((π * (1 + x₀.re) - l) / (2 * π)) (x₀.re / 2)) with hr
  have hr0 : 0 < r := by
    refine lt_min (by positivity) (lt_min ?_ (by positivity))
    exact div_pos (by linarith) (by positivity)
  have hrr₁ : r < r₁ := by
    have := min_le_left (r₁ / 2) (min ((π * (1 + x₀.re) - l) / (2 * π)) (x₀.re / 2))
    linarith
  have hr2 : r ≤ (π * (1 + x₀.re) - l) / (2 * π) := (min_le_right _ _).trans (min_le_left _ _)
  have hr3 : r ≤ x₀.re / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ x ∈ closedBall x₀ r, 0 < x.re ∧ c < (x⁻¹).re := fun x hx ↦
    (hb₁ (lt_of_le_of_lt (mem_closedBall.1 hx) hrr₁)).1
  have hre : ∀ x ∈ closedBall x₀ r, x₀.re - r ≤ x.re ∧ |x.im| ≤ |x₀.im| + r := fun x hx ↦ by
    have h := mem_closedBall.1 hx
    rw [dist_eq_norm] at h
    have h1 := abs_re_le_norm (x - x₀)
    have h2 := abs_im_le_norm (x - x₀)
    simp only [sub_re, sub_im] at h1 h2
    constructor
    · linarith [neg_abs_le (x.re - x₀.re)]
    · have := abs_sub_abs_le_abs_sub x.im x₀.im
      linarith
  set B := |x₀.im| + r with hB
  have hl2 : l ≤ π * (1 + (x₀.re - r)) := by
    have : 2 * π * r ≤ π * (1 + x₀.re) - l := by
      have := mul_le_mul_of_nonneg_left hr2 (by positivity : (0 : ℝ) ≤ 2 * π)
      rwa [mul_div_cancel₀ _ (by positivity)] at this
    nlinarith
  have hd0 : 0 < x₀.re - r := by linarith
  set T := max 1 ((1 / 2 + c * B) / (x₀.re - r)) with hT
  -- the tail
  have htail : ∀ x ∈ closedBall x₀ r, ∀ t : ℝ, T ≤ |t| →
      Real.exp (-(π * c * B)) / 4 * Real.exp (l * |t|) ≤ ‖fadDen x c t‖ := by
    intro x hx t ht
    obtain ⟨h1, h2⟩ := hre x hx
    have ht1 : 1 ≤ |t| := (le_max_left _ _).trans ht
    have ht2 : (1 / 2 + c * B) / (x₀.re - r) ≤ |t| := (le_max_right _ _).trans ht
    have ht3 : 1 / 2 + c * B ≤ |t| * (x₀.re - r) := by rwa [div_le_iff₀ hd0] at ht2
    set ρ := t * x.re - c * x.im
    have hρ : |t| * (x₀.re - r) - c * B ≤ |ρ| := by
      have e1 : |t| * x.re ≤ |t * x.re| := by rw [abs_mul, abs_of_pos (hball x hx).1]
      have e2 : |c * x.im| ≤ c * B := by
        rw [abs_mul, abs_of_pos hc]; exact mul_le_mul_of_nonneg_left h2 hc.le
      have e3 := abs_sub_abs_le_abs_sub (t * x.re) (c * x.im)
      have e4 : |t| * (x₀.re - r) ≤ |t| * x.re := mul_le_mul_of_nonneg_left h1 (abs_nonneg t)
      linarith
    have hρ2 : 1 / 2 ≤ π * |ρ| := by nlinarith [Real.two_le_pi]
    have hs1 : Real.exp (π * |t|) / 4 ≤ ‖Complex.sinh (π * (t + c * I))‖ := by
      have := norm_sinh_ge (π * (t + c * I))
      have e : (↑π * (↑t + ↑c * I)).re = π * t := by simp
      rw [e, abs_mul, abs_of_pos hpi] at this
      have := exp_sub_exp_neg_ge (y := π * |t|) (by nlinarith [Real.two_le_pi])
      linarith
    have hs2 : Real.exp (π * |ρ|) / 4 ≤ ‖Complex.sinh (π * x * (t + c * I))‖ := by
      have := norm_sinh_ge (π * x * (t + c * I))
      have e : (↑π * x * (↑t + ↑c * I)).re = π * ρ := by simp [ρ, mul_re, mul_im]; ring
      rw [e, abs_mul, abs_of_pos hpi] at this
      have := exp_sub_exp_neg_ge hρ2
      linarith
    have hs0 : 4 ≤ ‖(4 : ℂ) * (t + c * I)‖ := by
      rw [norm_mul, Complex.norm_ofNat]
      have : |t| ≤ ‖(t : ℂ) + c * I‖ := by
        have := abs_re_le_norm ((t : ℂ) + c * I); simpa using this
      linarith
    have hexp : Real.exp (-(π * c * B)) * Real.exp (l * |t|) ≤
        Real.exp (π * |t|) * Real.exp (π * |ρ|) := by
      rw [← Real.exp_add, ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have : l * |t| ≤ π * (1 + (x₀.re - r)) * |t| :=
        mul_le_mul_of_nonneg_right hl2 (abs_nonneg t)
      nlinarith
    rw [fadDen, norm_mul, norm_mul]
    calc Real.exp (-(π * c * B)) / 4 * Real.exp (l * |t|)
        ≤ 4 * (Real.exp (π * |t|) / 4) * (Real.exp (π * |ρ|) / 4) := by nlinarith
      _ ≤ _ := by gcongr
  -- the compact part
  have hK : IsCompact (closedBall x₀ r ×ˢ Icc (-T) T) :=
    (isCompact_closedBall x₀ r).prod isCompact_Icc
  have hne : (closedBall x₀ r ×ˢ Icc (-T) T).Nonempty :=
    ⟨(x₀, 0), mem_closedBall_self hr0.le, by
      have : (0 : ℝ) < T := lt_of_lt_of_le one_pos (le_max_left _ _)
      constructor <;> linarith⟩
  obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hne
    ((continuous_fadDen c).norm.continuousOn)
  set m := ‖fadDen p.1 c p.2‖
  have hm : 0 < m := norm_pos_iff.2 (fadDen_ne_zero hc hc1 (hball p.1 hp.1).2 _)
  refine ⟨r, hr0, min (Real.exp (-(π * c * B)) / 4) (m * Real.exp (-(|l| * T))),
    lt_min (by positivity) (by positivity), fun x hx ↦ ⟨(hball x hx).1, (hball x hx).2,
      fun t ↦ ?_⟩⟩
  rcases le_or_gt T |t| with ht | ht
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_pos _).le).trans
      (htail x hx t ht)
  · have hmem : (x, t) ∈ closedBall x₀ r ×ˢ Icc (-T) T :=
      ⟨hx, by constructor <;> linarith [neg_abs_le t, le_abs_self t]⟩
    have h1 : m ≤ ‖fadDen x c t‖ := hmin hmem
    have h2 : Real.exp (-(|l| * T)) * Real.exp (l * |t|) ≤ 1 := by
      rw [← Real.exp_add, Real.exp_le_one_iff]
      have : l * |t| ≤ |l| * T := by
        calc l * |t| ≤ |l| * |t| := mul_le_mul_of_nonneg_right (le_abs_self l) (abs_nonneg t)
          _ ≤ |l| * T := mul_le_mul_of_nonneg_left ht.le (abs_nonneg l)
      linarith
    calc min (Real.exp (-(π * c * B)) / 4) (m * Real.exp (-(|l| * T))) * Real.exp (l * |t|)
        ≤ m * Real.exp (-(|l| * T)) * Real.exp (l * |t|) :=
          mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_pos _).le
      _ = m * (Real.exp (-(|l| * T)) * Real.exp (l * |t|)) := by ring
      _ ≤ m * 1 := mul_le_mul_of_nonneg_left h2 hm.le
      _ ≤ _ := by rw [mul_one]; exact h1

lemma integrable_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable fun t : ℝ ↦ Real.exp (-(a * |t|)) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · exact (integrableOn_exp_mul_Iic ha 0).congr_fun (fun t ht ↦ by
      rw [abs_of_nonpos (mem_Iic.1 ht)]; ring_nf) measurableSet_Iic
  · exact (exp_neg_integrableOn_Ioi 0 ha).congr_fun (fun t ht ↦ by
      rw [abs_of_pos (mem_Ioi.1 ht)]; ring_nf) measurableSet_Ioi

lemma integral_exp_neg_mul_abs {a : ℝ} (ha : 0 < a) :
    ∫ t : ℝ, Real.exp (-(a * |t|)) = 2 / a := by
  have h := integral_comp_abs (f := fun t : ℝ ↦ Real.exp (-a * t))
  simp only [neg_mul] at h
  rw [h]
  have h2 := integral_exp_mul_Ioi (a := -a) (by linarith) 0
  simp only [neg_mul] at h2
  rw [h2]; simp; field_simp

lemma continuous_fad_integrand {x : ℂ} {c : ℝ} (hc : 0 < c) (hc1 : c < 1)
    (hcx : c < (x⁻¹).re) (w : ℂ) :
    Continuous fun t : ℝ ↦ cexp (-(I * w * (t + c * I))) / fadDen x c t := by
  refine Continuous.div (by fun_prop) ?_ (fadDen_ne_zero hc hc1 hcx)
  exact (continuous_fadDen c).comp (by fun_prop : Continuous fun t : ℝ ↦ (x, t))

lemma norm_fad_integrand_le {x w : ℂ} {c κ l : ℝ} (hκ : 0 < κ)
    (hden : ∀ t : ℝ, κ * Real.exp (l * |t|) ≤ ‖fadDen x c t‖) (t : ℝ) :
    ‖cexp (-(I * w * (t + c * I))) / fadDen x c t‖ ≤
      Real.exp (c * w.re) / κ * Real.exp (-((l - |w.im|) * |t|)) := by
  have hd := hden t
  have hd0 : 0 < ‖fadDen x c t‖ := lt_of_lt_of_le (by positivity) hd
  rw [norm_div, norm_cexp_fad, div_le_iff₀ hd0]
  have h1 : w.im * t ≤ |w.im| * |t| := by rw [← abs_mul]; exact le_abs_self _
  calc Real.exp (w.im * t + c * w.re)
      ≤ Real.exp (c * w.re) / κ * Real.exp (-((l - |w.im|) * |t|)) *
          (κ * Real.exp (l * |t|)) := by
        rw [show Real.exp (c * w.re) / κ * Real.exp (-((l - |w.im|) * |t|)) *
            (κ * Real.exp (l * |t|)) = Real.exp (c * w.re + -((l - |w.im|) * |t|) + l * |t|) by
          rw [Real.exp_add, Real.exp_add]; field_simp]
        exact Real.exp_le_exp.2 (by nlinarith)
    _ ≤ _ := mul_le_mul_of_nonneg_left hd (by positivity)

/-- Faddeev's integrand is integrable, and `‖fadInt x w c‖ ≤ e^{c·Re w}·2/(κ(λ − |Im w|))`,
given `‖4σ·sinh(πσ)·sinh(πxσ)‖ ≥ κe^{λ|t|}` and `|Im w| < λ`. -/
theorem fadInt_bound {x w : ℂ} {c κ l : ℝ} (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re)
    (hκ : 0 < κ) (hden : ∀ t : ℝ, κ * Real.exp (l * |t|) ≤ ‖fadDen x c t‖) (hw : |w.im| < l) :
    Integrable (fun t : ℝ ↦ cexp (-(I * w * (t + c * I))) / fadDen x c t) ∧
      ‖fadInt x w c‖ ≤ Real.exp (c * w.re) * (2 / (κ * (l - |w.im|))) := by
  have ha : 0 < l - |w.im| := by linarith
  have hg := (integrable_exp_neg_mul_abs ha).const_mul (Real.exp (c * w.re) / κ)
  have hi : Integrable (fun t : ℝ ↦ cexp (-(I * w * (t + c * I))) / fadDen x c t) :=
    hg.mono' (continuous_fad_integrand hc hc1 hcx w).aestronglyMeasurable
      (Eventually.of_forall (norm_fad_integrand_le hκ hden))
  refine ⟨hi, ?_⟩
  calc ‖fadInt x w c‖ ≤ ∫ t : ℝ, Real.exp (c * w.re) / κ * Real.exp (-((l - |w.im|) * |t|)) :=
        norm_integral_le_of_norm_le hg (Eventually.of_forall (norm_fad_integrand_le hκ hden))
    _ = _ := by
      rw [integral_const_mul, integral_exp_neg_mul_abs ha]; field_simp

/-- The domain `Re x > 0`, `c < Re(1/x)`, `|Im w| < π(1 + Re x)` of Faddeev's integral. -/
def fadDom (c : ℝ) : Set (ℂ × ℂ) :=
  {p | 0 < p.1.re ∧ c < (p.1⁻¹).re ∧ |p.2.im| < π * (1 + p.1.re)}

lemma isOpen_fadDom (c : ℝ) : IsOpen (fadDom c) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨x, w⟩ ⟨h1, h2, h3⟩
  have hx0 : x ≠ 0 := by rintro rfl; simp at h1
  have e1 : {p : ℂ × ℂ | 0 < p.1.re} ∈ 𝓝 (x, w) :=
    (isOpen_lt continuous_const (continuous_re.comp continuous_fst)).mem_nhds h1
  have e2 : {p : ℂ × ℂ | c < (p.1⁻¹).re} ∈ 𝓝 (x, w) :=
    (continuous_re.continuousAt.comp ((continuousAt_inv₀ hx0).comp
      continuous_fst.continuousAt)).preimage_mem_nhds (isOpen_Ioi.mem_nhds h2)
  have e3 : {p : ℂ × ℂ | |p.2.im| < π * (1 + p.1.re)} ∈ 𝓝 (x, w) :=
    (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds h3
  filter_upwards [e1, e2, e3] with p q1 q2 q3 using ⟨q1, q2, q3⟩

/-- Faddeev's integral is holomorphic in `(x, w)` on its domain. -/
theorem differentiableOn_fadInt {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ fadInt p.1 p.2 c) (fadDom c) := by
  refine differentiableOn_integral_of_locally_bounded
    (F := fun (p : ℂ × ℂ) (t : ℝ) ↦ cexp (-(I * p.2 * (t + c * I))) / fadDen p.1 c t)
    (isOpen_fadDom c)
    (fun p hp ↦ (continuous_fad_integrand hc hc1 hp.2.1 p.2).aestronglyMeasurable)
    (fun t ↦ ?_) ?_
  · have h1 : Differentiable ℂ fun p : ℂ × ℂ ↦ cexp (-(I * p.2 * (t + c * I))) := by fun_prop
    have h2 : Differentiable ℂ fun p : ℂ × ℂ ↦ fadDen p.1 c t := by
      unfold fadDen
      fun_prop
    intro p hp
    simp only [div_eq_mul_inv]
    exact ((h1 p).mul ((h2 p).inv (fadDen_ne_zero hc hc1 hp.2.1 t))).differentiableWithinAt
  · rintro ⟨x₀, w₀⟩ ⟨h1, h2, h3⟩
    set l := (|w₀.im| + π * (1 + x₀.re)) / 2 with hl
    obtain ⟨r, hr, κ, hκ, hb⟩ := fadDen_lower (l := l) h1 hc hc1 h2 (by rw [hl]; linarith)
    set ρ := min r (min ((l - |w₀.im|) / 2) 1) with hρ
    have hρ0 : 0 < ρ := lt_min hr (lt_min (by rw [hl]; linarith) one_pos)
    refine ⟨ρ, hρ0, fun t ↦ Real.exp (c * (w₀.re + 1)) / κ *
      Real.exp (-((l - |w₀.im|) / 2 * |t|)), ?_, ?_⟩
    · exact (integrable_exp_neg_mul_abs (by rw [hl]; linarith)).const_mul _
    · rintro ⟨x, w⟩ hy t
      rw [mem_ball, Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hy
      simp only at hy h1 h2 h3 hb ⊢
      have hx : x ∈ closedBall x₀ r :=
        mem_closedBall.2 (by rw [dist_eq_norm]; exact hy.1.le.trans (min_le_left _ _))
      have hwρ : ‖w - w₀‖ < ρ := hy.2
      have hρ1 : ρ ≤ (l - |w₀.im|) / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have hρ2 : ρ ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
      have him : |w.im| ≤ |w₀.im| + ρ := by
        have := abs_im_le_norm (w - w₀); rw [sub_im] at this
        linarith [abs_sub_abs_le_abs_sub w.im w₀.im]
      have hre : w.re ≤ w₀.re + 1 := by
        have := abs_re_le_norm (w - w₀); rw [sub_re] at this
        linarith [le_abs_self (w.re - w₀.re)]
      refine (norm_fad_integrand_le hκ (hb x hx).2.2 t).trans ?_
      gcongr
      linarith

end QSeries.Analytic
