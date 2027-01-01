module

public import MockTheta.N74FC122
public import MockTheta.N77L9Phi
public import MockTheta.N77L9L1
import Mathlib.Tactic

/-!
# v118 Theorem 122 on the sector `0 < arg x ≤ arctan(4/5)`

The proof of `MockTheta.N74FC122` (Lemma P99 (ii) on the contour of `MockTheta.N74FC122a`, Lemma L
with an amplitude) for `tan(arg x) ≤ 4/5` instead of `tan(arg x) ≤ ½`; in the notation of v116
(`α = π/2 − arg x`) this covers the rays `α ≥ π/2 − arctan(4/5) = 0.896`, among them `α = 0.9`.
The changes: (L1) with the constant `1/160` (`MockTheta.N77L9L1`), and Step 4 (b) for
`cos(arg x) ≥ 0.78` (`MockTheta.N77L9Phi`).

* `n77_l9_sector`: the facts used about `x` with `0 < arg x ≤ arctan(4/5)`;
* `n77_l9_thm122P`, `n77_l9_thm122`: `M_c = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|))` uniformly for
  `0 < arg x ≤ arctan(4/5)`, for every real `c`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C MockTheta.N51 MockTheta.N74

variable {x : ℂ}

/-- **Theorem 122 of v118 on `0 < arg x ≤ arctan(4/5)`**: for every real `c`, uniformly for
`0 < arg x ≤ arctan(4/5)`, `M_c = κ·e^{−iπc/3}·exp(i·Cl₂/t)·(1 + O(|t|))`. -/
def n77_l9_thm122P : Prop :=
  ∀ c : ℝ, ∃ C r₀ : ℝ, 0 < r₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x → arg x ≤ Real.arctan (4 / 5) →
    ‖x‖ ≤ r₀ → ‖cM x c - n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ ≤
      C * ‖n74_d_t x‖ * ‖n74_d_eC x‖

/-- The facts used about `x` with `0 < arg x ≤ arctan(4/5)`. -/
lemma n77_l9_sector (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ Real.arctan (4 / 5)) :
    0 < x.im ∧ 0 < x.re ∧ 0.78 ≤ x.re / ‖x‖ ∧ 0 < x.im / ‖x‖ ∧
      x.im / ‖x‖ ≤ 4 * (x.re / ‖x‖) / 5 ∧ (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1 ∧
      |arg x| ≤ π / 3 ∧ 0.78 * ‖x‖ ≤ x.re ∧ ‖x‖ ≤ 2 * x.re := by
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hpi := Real.pi_pos
  have hat := Real.arctan_lt_pi_div_two (4 / 5)
  have hcos := Complex.cos_arg hx0
  have hsin := Complex.sin_arg x
  have hc1 : 5 / √41 ≤ Real.cos (arg x) := by
    have hca : Real.cos (Real.arctan (4 / 5)) = 5 / √41 := by
      rw [Real.cos_arctan, show (1 : ℝ) + (4 / 5) ^ 2 = 41 / 25 by norm_num, Real.sqrt_div' _
        (by norm_num : (0:ℝ) ≤ 25), show (25 : ℝ) = 5 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
      field_simp
    rw [← hca]
    exact Real.cos_le_cos_of_nonneg_of_le_pi h0.le (by linarith) h1
  have h5 : √41 ≤ 6.4032 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5' : 0 < √41 := by positivity
  have hc2 : 0.78 ≤ Real.cos (arg x) := by
    refine le_trans ?_ hc1
    rw [le_div_iff₀ h5']; nlinarith
  have hs0 : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
  have hcpos : 0 < Real.cos (arg x) := by linarith
  have htan : Real.tan (arg x) ≤ 4 / 5 := by
    rw [← Real.tan_arctan (4 / 5)]
    exact Real.strictMonoOn_tan.monotoneOn ⟨by linarith, by linarith⟩
      ⟨by linarith [Real.arctan_pos.2 (show (0 : ℝ) < 4 / 5 by norm_num)], hat⟩ h1
  rw [Real.tan_eq_sin_div_cos, div_le_iff₀ hcpos] at htan
  rw [hcos] at hc2 hcpos htan
  rw [hsin] at hs0 htan
  have hre : 0 < x.re := by
    have := mul_pos hcpos hxn; rwa [div_mul_cancel₀ _ hxn.ne'] at this
  have him : 0 < x.im := by
    have := mul_pos hs0 hxn; rwa [div_mul_cancel₀ _ hxn.ne'] at this
  have hsq : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1 := by
    rw [← hcos, ← hsin]; exact Real.cos_sq_add_sin_sq _
  have harg : |arg x| ≤ π / 3 := by
    rw [abs_of_pos h0]
    by_contra h
    push Not at h
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by linarith) (Complex.arg_le_pi x) h
    rw [Real.cos_pi_div_three, hcos] at this
    linarith
  have h89 : 0.78 * ‖x‖ ≤ x.re := by
    have := mul_le_mul_of_nonneg_right hc2 hxn.le
    rwa [div_mul_cancel₀ _ hxn.ne'] at this
  exact ⟨him, hre, hc2, hs0, by linarith, hsq, harg, h89, by linarith⟩

/-- On the ray: `|e^{−cw*}F̂(s)| ≤ e^{21π+4}e^{(1+|c|)s}|e^{V₊/t}|` (Step 4 (b)). -/
lemma n77_l9_fc_ray (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (h78 : 0.78 * ‖x‖ ≤ x.re)
    (harg : |arg x| ≤ π / 3) (c : ℝ) {s : ℝ} (hs : 2 < s) :
    ‖n74_f_fc x c s‖ ≤ Real.exp (21 * π + 4) * Real.exp ((1 + |c|) * s) *
      ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
  have hx0 := z9_ne_zero hxi
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr : 0 < x.re := by nlinarith
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hs' : ¬ s ≤ 2 := not_le.2 hs
  have hm : max s 2 = s := max_eq_left hs.le
  simp only [n74_f_fc, n74_f_Vc, n74_f_Fhat, hs', false_and, ↓reduceIte, hm]
  obtain ⟨hre, him⟩ := n74_f_e_re_im hx0
  have ha1 : x.re / ‖x‖ ≤ 1 := (div_le_one hxn).2 ((le_abs_self _).trans (abs_re_le_norm x))
  have hb1 : x.im / ‖x‖ ≤ 1 := (div_le_one hxn).2 ((le_abs_self _).trans (abs_im_le_norm x))
  have ha0 : 0 ≤ x.re / ‖x‖ := by positivity
  have hb0 : 0 ≤ x.im / ‖x‖ := by positivity
  set e := n74_f_e x with he_def
  set w := n74_f_ws + 2 + ((s - 2 : ℝ) : ℂ) * e with hw
  have he : ‖e‖ = 1 := by
    rw [he_def, n74_f_e, norm_div, Complex.norm_real, Real.norm_of_nonneg hxn.le,
      div_self hxn.ne']
  have hwre : w.re = 2 + (s - 2) * (x.re / ‖x‖) := by
    simp [hw, n74_f_ws_re, hre]
  have hwim : w.im = 2 * π / 3 + (s - 2) * (x.im / ‖x‖) := by
    simp [hw, n74_f_ws_im, him]
  have hP := n77_l9_P_ray_le hxi hx4 h78 harg (w := w) (by rw [hwre]; nlinarith)
    (by rw [hwim]; nlinarith)
  rw [n74_f_F_eq hxi]
  have hcomb : ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ *
      ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ =
      ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
    have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
    rw [← norm_mul, ← Complex.exp_add, n74_f_Vp]
    congr 2
    field_simp
    ring
  have hE2 : ‖cexp (-(c * n74_f_ws))‖ * ‖cexp (c * w)‖ ≤ Real.exp (|c| * s) := by
    rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-(c * n74_f_ws) + c * w).re = c * (2 + (s - 2) * (x.re / ‖x‖)) := by
      rw [← hwre]; simp [n74_f_ws_re]
    rw [this]
    have hX0 : 0 ≤ 2 + (s - 2) * (x.re / ‖x‖) := by nlinarith
    have hXs : 2 + (s - 2) * (x.re / ‖x‖) ≤ s := by nlinarith
    calc c * (2 + (s - 2) * (x.re / ‖x‖)) ≤ |c| * (2 + (s - 2) * (x.re / ‖x‖)) :=
          mul_le_mul_of_nonneg_right (le_abs_self c) hX0
      _ ≤ |c| * s := mul_le_mul_of_nonneg_left hXs (abs_nonneg c)
  have hwim3 : w.im ≤ 3 + s := by rw [hwim]; nlinarith
  calc ‖cexp (-(c * n74_f_ws)) * (n74_f_P x w * cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) *
        cexp (c * w) * e)‖
      = ‖n74_f_P x w‖ * ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ *
          (‖cexp (-(c * n74_f_ws))‖ * ‖cexp (c * w)‖) := by
        simp only [norm_mul, he]; ring
    _ ≤ (Real.exp (21 * π + 1) * Real.exp w.im *
          ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖) *
          ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ * Real.exp (|c| * s) := by
        gcongr
    _ = Real.exp (21 * π + 1 + w.im + |c| * s) * ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
        rw [mul_assoc (Real.exp (21 * π + 1) * Real.exp w.im), hcomb]
        simp only [Real.exp_add]
        ring
    _ ≤ Real.exp (21 * π + 4 + (1 + |c|) * s) * ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        have : (1 + |c|) * s = s + |c| * s := by ring
        linarith
    _ = _ := by rw [Real.exp_add]

/-- (L1) along the whole contour, with constant `1/160`. -/
lemma n77_l9_L1 (hx0 : x ≠ 0) (ha : 0.78 ≤ x.re / ‖x‖) (hb : 0 ≤ x.im / ‖x‖)
    (hba : x.im / ‖x‖ ≤ 4 * (x.re / ‖x‖) / 5)
    (hab : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1) (s : ℝ) :
    ((n74_f_Vc x s - n74_f_V n74_f_ws) *
      (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤ -(1 / 160 * min (s ^ 2) |s|) := by
  rw [n74_f_t_ratio hx0]
  by_cases hs : s ≤ 2
  · have h := n77_l9_L1_line ha (by nlinarith) hb hba hs
    simp only [n74_f_phiL] at h
    simp only [n74_f_Vc, hs, ↓reduceIte]
    linarith
  · have hs2 : 2 < s := not_le.1 hs
    have h := n77_l9_L1_ray ha hb hba hab (u := s - 2) (by linarith)
    simp only [n74_f_phiR] at h
    simp only [n74_f_Vc, hs, ↓reduceIte, max_eq_left hs2.le, n74_f_e_eq hx0]
    have hm := min_le_right (s ^ 2) |s|
    rw [abs_of_pos (by linarith)] at hm
    have : -((2 + (s - 2)) / 160) ≤ -(1 / 160 * min (s ^ 2) |s|) := by
      rw [abs_of_pos (by linarith : (0 : ℝ) < s)]; linarith
    linarith

/-- **v118 Theorem 122 on `0 < arg x ≤ arctan(4/5)`**: for every real `c`, uniformly for
`0 < arg x ≤ arctan(4/5)`, `M_c = κ·e^{−iπc/3}·exp(i·Cl₂(π/3)/t)·(1 + O(|t|))`. -/
theorem n77_l9_thm122 : n77_l9_thm122P := by
  intro c
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨r₁, hr₁, C₄, hC₄, A3, hTay⟩ := n74_f_taylor (w₀ := n74_f_ws) (d := 1)
    (by rw [n74_f_ws_im, abs_of_pos (by positivity)]; linarith) (by simp) n74_f_V1_ws
  obtain ⟨CS, hCS0, hCS⟩ := n74_f_fad_line
  set r := min r₁ (1 / (|c| + 1)) with hr
  have hr0 : 0 < r := lt_min hr₁ (by positivity)
  have hrc : |c| * r ≤ 1 := by
    have : r ≤ 1 / (|c| + 1) := min_le_right _ _
    calc |c| * r ≤ |c| * (1 / (|c| + 1)) := by gcongr
      _ ≤ 1 := by rw [mul_one_div, div_le_one (by positivity)]; linarith
  have hr1 : r ≤ 1 := (min_le_right _ _).trans
    (by rw [div_le_one (by positivity)]; linarith [abs_nonneg c])
  set C : ℝ := 3 * Real.exp (21 * π + 4) + |c| + 1 + 6 * (CS + 1) with hC
  have hexp4 : 1 ≤ Real.exp (21 * π + 4) := Real.one_le_exp (by positivity)
  have hC0 : 0 ≤ C := by positivity
  have hc0 := abs_nonneg c
  have hC3 : 3 ≤ C := by linarith
  have hCc : 1 + |c| ≤ C := by linarith
  have hCe : Real.exp (21 * π + 4) ≤ C := by linarith
  have hCS6 : 6 * CS ≤ C := by linarith
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp_rel (c := 1 / 160) (r := r) (C₄ := C₄) (Φ3 := ‖A3‖)
    (C := C) (G0 := 1) (G1 := |c|) (L := c ^ 2) (A := √3 / 2) (γ := 1) (by norm_num) hr0 hC₄
    (norm_nonneg _) hC0 zero_le_one (abs_nonneg _) (sq_nonneg _) (by positivity) one_pos
  set Qb : ℝ := 1 / 48 + |c| / 2 with hQb
  have hQb0 : 0 ≤ Qb := by positivity
  set ρ : ℝ := min (min T₀ (1 / (CS + 1))) (min (π / 2) (1 / (Qb + 1))) with hρ
  have hρ0 : 0 < ρ := lt_min (lt_min hT₀ (by positivity)) (lt_min (by positivity) (by positivity))
  refine ⟨3 * |K| * n74_d_κ + 2 * n74_d_κ * Qb, ρ / (2 * π), by positivity,
    fun x hx0 h0 h1 hxρ ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h78, hcone⟩ := n77_l9_sector hx0 h0 h1
  have htn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  have htρ : ‖-2 * π * I * x‖ ≤ ρ := by
    rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have htT : ‖-2 * π * I * x‖ ≤ T₀ := htρ.trans ((min_le_left _ _).trans (min_le_left _ _))
  have htCS : ‖-2 * π * I * x‖ ≤ 1 / (CS + 1) :=
    htρ.trans ((min_le_left _ _).trans (min_le_right _ _))
  have htpi : ‖-2 * π * I * x‖ ≤ π / 2 := htρ.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htQ : ‖-2 * π * I * x‖ ≤ 1 / (Qb + 1) :=
    htρ.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hx4 : ‖x‖ ≤ 1 / 4 := by rw [htn] at htpi; nlinarith
  have htC : CS * ‖-2 * π * I * x‖ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htCS; nlinarith [norm_nonneg (-2 * π * I * x)]
  have htq : Qb * ‖-2 * π * I * x‖ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htQ; nlinarith [norm_nonneg (-2 * π * I * x)]
  have ht0 : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hCSx := hCS x hx0 hx4 harg
  have h3 : (0 : ℝ) < √3 := by positivity
  -- the hypotheses of Laplace's method
  have hfae : AEStronglyMeasurable (n74_f_fc x c) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold n74_f_fc
    refine Measurable.ite ?_ ?_ ?_
    · refine measurableSet_Iic.inter (isClosed_eq ?_ continuous_const).measurableSet
      rw [show (fun s : ℝ ↦ fadD x (n74_f_ws + s)) = fun s : ℝ ↦ n74_f_D x (n74_f_ws + s) by
        funext s; rw [n74_f_D_eq hxi]]
      unfold n74_f_D
      exact (z9_differentiable_D hxi).continuous.comp (by fun_prop)
    · refine Measurable.mul ?_ (by fun_prop)
      refine Measurable.cexp (Measurable.div_const ?_ _)
      have := n74_f_measurable_Vc hxr.le
      refine (Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_))
      have h := (n74_f_hasDerivAt_V (n74_f_strip_line (s : ℂ) (ofReal_im s))).continuousAt
      exact ContinuousAt.comp (g := n74_f_V) (f := fun s : ℝ ↦ n74_f_ws + (s : ℂ)) h
        (by fun_prop)
    · exact (n74_f_measurable_Fhat hxi _).const_mul _
  have hTay' : ∀ s : ℝ, |s| ≤ r → ‖n74_f_Vc x s - n74_f_V n74_f_ws -
      I * ((√3 / 2 : ℝ) : ℂ) / 2 * s ^ 2 - A3 * s ^ 3‖ ≤ C₄ * s ^ 4 := by
    intro s hs
    have hs2 : s ≤ 2 := by linarith [le_abs_self s]
    have h := hTay s (hs.trans (min_le_left _ _))
    simp only [mul_one, one_pow, n74_f_V2_ws] at h
    simpa only [n74_f_Vc, hs2, ↓reduceIte] using h
  have hgT : ∀ s : ℝ, |s| ≤ r → ‖cexp (c * s) - 1 - c * s‖ ≤ c ^ 2 * s ^ 2 := by
    intro s hs
    have hn : ‖(c : ℂ) * s‖ = |c| * |s| := by simp
    have h := Complex.norm_exp_sub_one_sub_id_le (x := (c : ℂ) * s)
      (by rw [hn]; exact (mul_le_mul_of_nonneg_left hs (abs_nonneg c)).trans hrc)
    rw [hn, mul_pow, sq_abs, sq_abs] at h
    exact h
  have hgb : ∀ s : ℝ, ‖cexp (c * s)‖ ≤ C * Real.exp (C * |s|) := by
    intro s
    refine (n74_f_norm_exp_real_mul c s).trans ?_
    calc Real.exp (|c| * |s|) ≤ Real.exp (C * |s|) := by
          gcongr; linarith
      _ ≤ C * Real.exp (C * |s|) := le_mul_of_one_le_left (Real.exp_pos _).le (by linarith)
  have hfb : ∀ s : ℝ, ‖n74_f_fc x c s‖ ≤
      C * Real.exp (C * |s|) * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
    intro s
    have hE := norm_nonneg (cexp (n74_f_Vc x s / (-2 * π * I * x)))
    rcases le_or_gt s 2 with hs | hs
    · refine (n74_f_fc_line_bound hxi hx4 hcone hCSx htC c hs).1.trans ?_
      gcongr
      linarith
    · refine (n77_l9_fc_ray hxi hx4 h78 harg c hs).trans ?_
      gcongr
      rw [abs_of_pos (by linarith)]
  have hfl : ∀ s : ℝ, |s| ≤ r → ‖n74_f_fc x c s -
      cexp (n74_f_Vc x s / (-2 * π * I * x)) * cexp (c * s)‖ ≤
      C * ‖-2 * π * I * x‖ * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
    intro s hs
    have hs2 : s ≤ 2 := by linarith [le_abs_self s]
    refine (n74_f_fc_line_bound hxi hx4 hcone hCSx htC c hs2).2.trans ?_
    have hE := norm_nonneg (cexp (n74_f_Vc x s / (-2 * π * I * x)))
    have htn0 := norm_nonneg (-2 * π * I * x)
    have hex : Real.exp (|c| * |s|) ≤ 3 := by
      calc Real.exp (|c| * |s|) ≤ Real.exp 1 := by
            gcongr; exact (mul_le_mul_of_nonneg_left hs (abs_nonneg c)).trans hrc
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hex0 := Real.exp_pos (|c| * |s|)
    calc 2 * CS * ‖-2 * π * I * x‖ * Real.exp (|c| * |s|) *
          ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖
        ≤ 2 * CS * ‖-2 * π * I * x‖ * 3 * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hex
            (mul_nonneg (mul_nonneg two_pos.le hCS0) htn0)) hE
      _ ≤ C * ‖-2 * π * I * x‖ * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
          have : 2 * CS * 3 ≤ C := by linarith
          have := mul_le_mul_of_nonneg_right this (mul_nonneg htn0 hE)
          linarith
  obtain ⟨hfi, hbd⟩ := hK (-2 * π * I * x) ht0 htT (n74_f_V n74_f_ws) (I * ((√3 / 2 : ℝ) : ℂ))
    A3 1 c (n74_f_Vc x) (n74_f_fc x c) (fun s ↦ cexp (c * s))
    (by simp [h3.ne']) (by simp [abs_of_pos h3]) (by simp) le_rfl (by simp) (by simp)
    (n74_f_measurable_Vc hxr.le) (by fun_prop) hfae hTay' (n77_l9_L1 hx0 ha hb.le hba hab)
    hgT hgb hfb hfl
  -- the final estimate
  rw [n74_f_root hxi, mul_one] at hbd
  have hcM := n74_f_cM_eq hxi hxr c hfi
  have hmain := n74_f_main_term hxi c
  set Q := cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
    (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) with hQ
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V n74_f_ws / (-2 * π * I * x))
  set q : ℂ := 1 / 48 + c / 2 with hq
  set E := n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x
  have hqn : ‖q‖ ≤ Qb := by
    refine (norm_add_le _ _).trans ?_
    simp [hQb]
  have htn0 := norm_nonneg (-2 * π * I * x)
  have htq' : ‖-2 * π * I * x * q‖ ≤ Qb * ‖-2 * π * I * x‖ := by
    rw [norm_mul, mul_comm Qb]; exact mul_le_mul_of_nonneg_left hqn htn0
  have htqn : ‖-2 * π * I * x * q‖ ≤ 1 := htq'.trans htq
  have hE1 : ‖cexp (-2 * π * I * x * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 htqn).trans (by linarith [Real.exp_one_lt_d9]))
  have hE2 : ‖cexp (-2 * π * I * x * q) - 1‖ ≤ 2 * (Qb * ‖-2 * π * I * x‖) := by
    refine (Complex.norm_exp_sub_one_le htqn).trans ?_
    linarith
  have hEn : ‖E‖ = n74_d_κ * ‖n74_d_eC x‖ := by
    have : ‖cexp (-(π * I * c / 3))‖ = 1 := by rw [Complex.norm_exp]; simp
    rw [norm_mul, norm_mul, this, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
  have hsplit : cM x c - E = Q * ((∫ s, n74_f_fc x c s) - Mm) +
      E * (cexp (-2 * π * I * x * q) - 1) := by
    rw [hcM, mul_sub, hmain]; ring
  have hQM : ‖Q‖ * ‖Mm‖ ≤ 3 * (n74_d_κ * ‖n74_d_eC x‖) := by
    rw [← norm_mul, hmain, norm_mul, hEn]
    have := mul_le_mul_of_nonneg_left hE1
      (mul_nonneg hκ.le (norm_nonneg (n74_d_eC x)))
    linarith
  have heC := norm_nonneg (n74_d_eC x)
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul Q, norm_mul E, hEn]
  have hK' : K * ‖-2 * π * I * x‖ * ‖Mm‖ ≤ |K| * ‖-2 * π * I * x‖ * ‖Mm‖ := by
    gcongr; exact le_abs_self K
  calc ‖Q‖ * ‖(∫ s, n74_f_fc x c s) - Mm‖ + n74_d_κ * ‖n74_d_eC x‖ *
        ‖cexp (-2 * π * I * x * q) - 1‖
      ≤ ‖Q‖ * (|K| * ‖-2 * π * I * x‖ * ‖Mm‖) + n74_d_κ * ‖n74_d_eC x‖ *
          (2 * (Qb * ‖-2 * π * I * x‖)) := by
        gcongr
        exact hbd.trans hK'
    _ = |K| * ‖-2 * π * I * x‖ * (‖Q‖ * ‖Mm‖) + n74_d_κ * ‖n74_d_eC x‖ *
          (2 * (Qb * ‖-2 * π * I * x‖)) := by ring
    _ ≤ |K| * ‖-2 * π * I * x‖ * (3 * (n74_d_κ * ‖n74_d_eC x‖)) + n74_d_κ * ‖n74_d_eC x‖ *
          (2 * (Qb * ‖-2 * π * I * x‖)) := by gcongr
    _ = (3 * |K| * n74_d_κ + 2 * n74_d_κ * Qb) * ‖n74_d_t x‖ * ‖n74_d_eC x‖ := by
        rw [n74_d_t]; ring

end MockTheta.N77
