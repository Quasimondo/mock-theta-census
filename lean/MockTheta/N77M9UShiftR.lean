module

public import MockTheta.N62SShift
public import MockTheta.N77M9UDefs
import Mathlib.Tactic

/-!
# Copy of `MockTheta.N62SShift` for contours with `|α| < 90°`

The lemmas of `MockTheta.N62SShift` with the admissibility condition `|α| ≤ 70°` dropped
(`n77_m9_uRadm`), for v276 Lemma P375 (1) on the patches of Lemma P377 (3).
Names: `n62_s_X ↦ n77_m9_RX`, `n67_a_X ↦ n77_m9_IX`, `n69_a_X ↦ n77_m9_JX`.

This is the copy of the real-`x` part of `MockTheta.N77M9V…` (names `n77_m9_uX` for
`n77_m9_vX`) for every real `x > 0`: `Ψ` is `n77_m9_uPsi` (`MockTheta.N77M9UDefs`) with
`c = min(½, Re(1/x)/2)`, so the conditions `½ < Re(1/x)` and `Re x < 1` are dropped.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 QSeries.Analytic

/-- The admissible contours for real `x > 0` with `|α| < 90°` (the two `True` slots keep the
layout of `n62_s_adm`; the last clause is automatic). -/
def n77_m9_uRadm (x : ℂ) (δ : ℝ) : Prop :=
  0 < x.re ∧ True ∧ True ∧ 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
    |arg x / 2 - δ| < π / 2



variable {x : ℂ} {δ : ℝ}

/-! ### Geometry -/

lemma n77_m9_uRx_ne (h : n77_m9_uRadm x δ) : x ≠ 0 := n29_ne_zero_of_re h.1

lemma n77_m9_uRb_ne (h : n77_m9_uRadm x δ) : z9_b x ≠ 0 := n29_b_ne h.1

lemma n77_m9_uRarg_b (h : n77_m9_uRadm x δ) : arg (z9_b x) = arg x / 2 := by
  rw [z9_b, _root_.sqrt_eq_exp (n77_m9_uRx_ne h), arg_exp]
  have h1 := neg_pi_lt_arg x
  have h2 := arg_le_pi x
  have hpi := Real.pi_pos
  have e : (Complex.log x / 2).im = arg x / 2 := by
    rw [div_ofNat_im, log_im]
  rw [e, toIocMod_eq_self]
  constructor <;> linarith

lemma n77_m9_uRnorm_b_sq (h : n77_m9_uRadm x δ) : ‖z9_b x‖ ^ 2 = ‖x‖ := by
  rw [← norm_pow, n29_b_sq h.1]

lemma n77_m9_uRb_eq (h : n77_m9_uRadm x δ) :
    z9_b x = ‖z9_b x‖ * cexp (((arg x / 2 : ℝ) : ℂ) * I) := by
  rw [← n77_m9_uRarg_b h, norm_mul_exp_arg_mul_I]

lemma n77_m9_uRarg_abs (h : n77_m9_uRadm x δ) : |arg x| < π / 2 := by
  rw [abs_lt]
  exact ⟨by have := Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl h.1); linarith,
    (Complex.arg_lt_pi_div_two_iff.2 (Or.inl h.1))⟩

/-- `Re(b·e^{iδ}) = |b|·cos γ`. -/
lemma n77_m9_uRre_b_mul (h : n77_m9_uRadm x δ) :
    (z9_b x * cexp (δ * I)).re = ‖z9_b x‖ * Real.cos (arg x / 2 + δ) := by
  conv_lhs => rw [n77_m9_uRb_eq h]
  rw [mul_assoc, ← Complex.exp_add, show ((arg x / 2 : ℝ) : ℂ) * I + δ * I =
    ((arg x / 2 + δ : ℝ) : ℂ) * I by push_cast; ring, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- `Re(e^{iδ}/b) = cos α/|b|`. -/
lemma n77_m9_uRre_div_b (h : n77_m9_uRadm x δ) :
    (cexp (δ * I) / z9_b x).re = Real.cos (arg x / 2 - δ) / ‖z9_b x‖ := by
  have hb := n77_m9_uRb_ne h
  have hn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have e : cexp (δ * I) / z9_b x =
      ((1 / ‖z9_b x‖ : ℝ) : ℂ) * cexp (((-(arg x / 2 - δ)) : ℝ) * I) := by
    conv_lhs => rw [n77_m9_uRb_eq h]
    rw [div_eq_iff (mul_ne_zero hn (Complex.exp_ne_zero _))]
    push_cast
    rw [show (1 / (‖z9_b x‖ : ℂ)) * cexp (-((arg x / 2 : ℂ) - δ) * I) *
      ((‖z9_b x‖ : ℂ) * cexp ((arg x / 2 : ℂ) * I)) =
      ((1 / (‖z9_b x‖ : ℂ)) * ‖z9_b x‖) *
        (cexp (-((arg x / 2 : ℂ) - δ) * I) * cexp ((arg x / 2 : ℂ) * I)) by ring,
      ← Complex.exp_add, one_div_mul_cancel hn, one_mul]
    congr 1; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

lemma n77_m9_uRcos_gam_pos (h : n77_m9_uRadm x δ) : 0 < Real.cos (arg x / 2 + δ) := by
  obtain ⟨-, -, -, hδ, hδ', -⟩ := h
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have := neg_abs_le (arg x / 2); linarith
  · have := le_abs_self (arg x / 2); linarith

lemma n77_m9_uRcos_alpha (h : n77_m9_uRadm x δ) : 0 < Real.cos (arg x / 2 - δ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_lt.1 h.2.2.2.2.2).1], (abs_lt.1 h.2.2.2.2.2).2⟩

lemma n77_m9_uRslit (h : n77_m9_uRadm x δ) : x ∈ slitPlane := Or.inl h.1

lemma n77_m9_uRdadm (h : n77_m9_uRadm x δ) : δ < π / 2 - |arg (z9_b x)| := by
  rw [n77_m9_uRarg_b h]; exact h.2.2.2.2.1

lemma n77_m9_uRim_pt_mul (l r : ℝ) :
    (n62_s_pt x δ l r * cexp (δ * I)).im = -(l * (z9_b x * cexp (δ * I)).re) := by
  have e : n62_s_pt x δ l r * cexp (δ * I) = -(I * (l * (z9_b x * cexp (δ * I)))) + r := by
    rw [n62_s_pt, add_mul, mul_assoc (r : ℂ), ← Complex.exp_add,
      show -((δ : ℂ) * I) + δ * I = 0 by ring, Complex.exp_zero]; ring
  rw [e]; simp [mul_re]

/-- `|t| = 2π|x|`. -/
lemma n77_m9_uRnorm_t (x : ℂ) : ‖n62_s_t x‖ = 2 * π * ‖x‖ := by
  rw [n62_s_t, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring

/-- **No zero of `Φ_b` on the strip** between `L_0` and `L_N` when `N|t| ≤ 1`. -/
theorem n77_m9_uRgood_strip (h : n77_m9_uRadm x δ)
    (hca : 26 / 25 ≤ π * Real.cos (arg x / 2 - δ)) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) {l : ℝ}
    (hlN : l ≤ N) (r : ℝ) : n29_good x (n62_s_pt x δ l r) := by
  intro m n hmn
  have hb := n77_m9_uRb_ne h
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im := by rw [hmn]
  rw [n77_m9_uRim_pt_mul] at h1
  have e : (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im =
      -((m + 1 / 2) * (cexp (δ * I) / z9_b x).re + (n + 1 / 2) * (z9_b x * cexp (δ * I)).re) := by
    have : -(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I) =
        -(I * (((m : ℝ) + 1 / 2 : ℝ) * (cexp (δ * I) / z9_b x) +
          ((n : ℝ) + 1 / 2 : ℝ) * (z9_b x * cexp (δ * I)))) := by push_cast; ring
    rw [this]; simp [mul_re]
  rw [e, n77_m9_uRre_b_mul h, n77_m9_uRre_div_b h] at h1
  have hcg := n77_m9_uRcos_gam_pos h
  have hcg1 := Real.cos_le_one (arg x / 2 + δ)
  have hnx := n77_m9_uRnorm_b_sq h
  rw [n77_m9_uRnorm_t] at hN
  -- `(l − n − ½)|b|²cos γ = (m + ½)cos α`
  have key : (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ)) * ‖z9_b x‖ =
      (m + 1 / 2) * Real.cos (arg x / 2 - δ) := by
    field_simp at h1 ⊢; linarith
  have hm : (1 / 2 : ℝ) ≤ m + 1 / 2 := by have := (Nat.cast_nonneg m : (0 : ℝ) ≤ m); linarith
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hlhs : (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ)) * ‖z9_b x‖ ≤
      N * ‖x‖ := by
    rw [← hnx]
    have hcgb : ‖z9_b x‖ * Real.cos (arg x / 2 + δ) * ‖z9_b x‖ ≤ ‖z9_b x‖ ^ 2 := by nlinarith
    rcases le_or_gt (l - n - 1 / 2) 0 with hneg | hpos
    · have : (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ)) * ‖z9_b x‖ ≤ 0 := by
        have := mul_nonneg (mul_nonneg hbn.le hcg.le) hbn.le
        nlinarith
      have : (0 : ℝ) ≤ N * ‖z9_b x‖ ^ 2 := by positivity
      linarith
    · calc _ = (l - n - 1 / 2) * (‖z9_b x‖ * Real.cos (arg x / 2 + δ) * ‖z9_b x‖) := by ring
        _ ≤ (l - n - 1 / 2) * ‖z9_b x‖ ^ 2 := mul_le_mul_of_nonneg_left hcgb hpos.le
        _ ≤ N * ‖z9_b x‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_right _ (by positivity); linarith
  have hNx : (N : ℝ) * ‖x‖ ≤ 1 / (2 * π) := by
    rw [le_div_iff₀ (by positivity)]; linarith
  have hrhs : 13 / (25 * π) ≤ (m + 1 / 2) * Real.cos (arg x / 2 - δ) := by
    have hca' : 26 / (25 * π) ≤ Real.cos (arg x / 2 - δ) := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have hc0 : 0 ≤ Real.cos (arg x / 2 - δ) := le_trans (by positivity) hca'
    nlinarith
  have : 13 / (25 * π) ≤ 1 / (2 * π) := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)] at this
  nlinarith

/-! ### The kernel poles -/

lemma n77_m9_uRker_zero (h : n77_m9_uRadm x δ) {y : ℂ} (hy : 1 + cexp (2 * π * y / z9_b x) = 0) :
    ∃ k : ℤ, y = I * z9_b x * (k + 1 / 2) := by
  have hb := n77_m9_uRb_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : cexp (2 * π * y / z9_b x - π * I) = 1 := by
    rw [Complex.exp_sub, eq_neg_of_add_eq_zero_right hy, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨k, ?_⟩
  have : 2 * π * y / z9_b x = π * I * (2 * k + 1) := by linear_combination hk
  field_simp at this
  linear_combination this / 2

/-- On the strip the only kernel poles are the points `−i(n + ½)b`, `r = 0`. -/
lemma n77_m9_uRker_strip (h : n77_m9_uRadm x δ) {l r : ℝ}
    (hy : 1 + cexp (2 * π * n62_s_pt x δ l r / z9_b x) = 0) :
    r = 0 ∧ ∃ k : ℤ, l = -(k + 1 / 2) := by
  obtain ⟨k, hk⟩ := n77_m9_uRker_zero h hy
  have hpos : 0 < (z9_b x * cexp (δ * I)).re := by
    rw [n77_m9_uRre_b_mul h]
    exact mul_pos (norm_pos_iff.2 (n77_m9_uRb_ne h)) (n77_m9_uRcos_gam_pos h)
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      ((I * z9_b x * (k + 1 / 2)) * cexp (δ * I)).im := by rw [hk]
  rw [n77_m9_uRim_pt_mul] at h1
  have e : ((I * z9_b x * (k + 1 / 2)) * cexp (δ * I)).im =
      ((k : ℝ) + 1 / 2) * (z9_b x * cexp (δ * I)).re := by
    rw [show (I * z9_b x * (k + 1 / 2)) * cexp (δ * I) =
      I * (((k : ℝ) + 1 / 2 : ℝ) * (z9_b x * cexp (δ * I))) by push_cast; ring]
    simp [mul_re]
  rw [e] at h1
  have hl : l = -(k + 1 / 2) := by
    have := mul_right_cancel₀ hpos.ne' (show l * _ = -((k : ℝ) + 1 / 2) * _ by linarith)
    linarith
  refine ⟨?_, k, hl⟩
  have h2 : (r : ℂ) * cexp (-(δ * I)) = 0 := by
    have := hk; rw [n62_s_pt, hl] at this; push_cast at this; linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact_mod_cast h3
  · exact absurd h3 (Complex.exp_ne_zero _)

/-- `f_u` is holomorphic at every `y` that is neither a pole of `Ψ` nor a kernel pole. -/
lemma n77_m9_uRf_diff (h : n77_m9_uRadm x δ) (u : ℂ) {y : ℂ} (hg : n29_good x y)
    (hk : 1 + cexp (2 * π * y / z9_b x) ≠ 0) : DifferentiableAt ℂ (n77_m9_uf x u) y := by
  have hc := n29_c_valid (n34_e_inv_re_pos h.1)
  have hP : DifferentiableAt ℂ (fun v ↦ n77_m9_uPsi x v) y :=
    (n29_differentiableAt_Psi h.1 (n77_m9_cc_pos h.1)
      (n77_m9_cc_lt_one x) (n77_m9_cc_lt h.1) hg).comp
      (f := fun v : ℂ ↦ (x, v)) (x := y) (by fun_prop)
  unfold n77_m9_uf
  exact ((by fun_prop : DifferentiableAt ℂ (fun v ↦ cexp (-(π * I * v ^ 2) + 2 * π * u * v)) y).mul
    hP).div (by fun_prop) hk

/-! ### The kernel integral as a line integral of `f_u` -/

lemma n77_m9_uRgI_eq (u : ℂ) (r : ℝ) :
    n29_gI x (n77_m9_cc x) δ u r * n29_ker x δ r =
      n77_m9_uf x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  unfold n29_gI n29_ker n77_m9_uf n77_m9_uPsi
  rw [div_eq_mul_inv]; ring

/-- `J(u) = ∫ f_u(r·e^{−iδ})·e^{−iδ} dr`, for `Im x > 0` (products at `x`), `Im x < 0` (products
at `1/x`) and real `x` (Faddeev's integral). -/
theorem n77_m9_uRFJ_eq (h : n77_m9_uRadm x δ) (u : ℂ) :
    n29_FJ δ x u = ∫ r : ℝ, n77_m9_uf x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  have hx := h.1
  have hcx := h.2.1
  simp_rw [← n77_m9_uRgI_eq]
  unfold n29_FJ
  rcases lt_trichotomy x.im 0 with hxi | hxi | hxi
  · have h0 : ¬ 0 < x.im := by linarith
    simp only [h0, hxi, ↓reduceIte]
    exact n29_glue_J_lower hxi hx (n77_m9_cc_pos hx)
      (n77_m9_cc_lt_one x) (n77_m9_cc_lt hx) u
  · have h0 : ¬ 0 < x.im := by linarith
    have h1 : ¬ x.im < 0 := by linarith
    simp only [h0, h1, ↓reduceIte]
    obtain ⟨k1, k2, k3⟩ := n29_c_valid (n34_e_inv_re_pos hx)
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    unfold n29_gI
    rw [n34_e_Psi_indep hx k1 k2 k3 (n77_m9_cc_pos hx)
      (n77_m9_cc_lt_one x) (n77_m9_cc_lt hx)
      (n29_good_line hx h.2.2.2.1 (n77_m9_uRdadm h) r)]
  · simp only [hxi, ↓reduceIte]
    exact n29_glue_J_upper hxi hx (n77_m9_cc_pos hx)
      (n77_m9_cc_lt_one x) (n77_m9_cc_lt hx) u

/-! ### Lemma E: a Gaussian bound for `f_u` on the strip -/

/-- `Re(e^{−iδ}/b) = cos γ/|b|`. -/
lemma n77_m9_uRre_e_div_b (h : n77_m9_uRadm x δ) :
    (cexp (-(δ * I)) / z9_b x).re = Real.cos (arg x / 2 + δ) / ‖z9_b x‖ := by
  have hb := n77_m9_uRb_ne h
  have hn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have e : cexp (-(δ * I)) / z9_b x =
      ((1 / ‖z9_b x‖ : ℝ) : ℂ) * cexp (((-(arg x / 2 + δ)) : ℝ) * I) := by
    conv_lhs => rw [n77_m9_uRb_eq h]
    rw [div_eq_iff (mul_ne_zero hn (Complex.exp_ne_zero _))]
    push_cast
    rw [show (1 / (‖z9_b x‖ : ℂ)) * cexp (-((arg x / 2 : ℂ) + δ) * I) *
      ((‖z9_b x‖ : ℂ) * cexp ((arg x / 2 : ℂ) * I)) =
      ((1 / (‖z9_b x‖ : ℂ)) * ‖z9_b x‖) *
        (cexp (-((arg x / 2 : ℂ) + δ) * I) * cexp ((arg x / 2 : ℂ) * I)) by ring,
      ← Complex.exp_add, one_div_mul_cancel hn, one_mul]
    congr 1; ring
  rw [e, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  ring

lemma n77_m9_uRim_sq_le {y₀ : ℂ} {R : ℝ} (hy : ‖y₀‖ ≤ R) (r : ℝ) :
    ((y₀ + r * cexp (-(δ * I))) ^ 2).im ≤ R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2 := by
  set e := cexp (-(δ * I))
  have he : ‖e‖ = 1 := n29_norm_e δ
  have e2 : (e ^ 2).im = -Real.sin (2 * δ) := by
    rw [← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) * -(δ * I) = ((-(2 * δ)) : ℝ) * I by
      push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  have hexp : (y₀ + r * e) ^ 2 = y₀ ^ 2 + 2 * r * (y₀ * e) + (r : ℂ) ^ 2 * e ^ 2 := by ring
  have i1 : (y₀ ^ 2).im ≤ R ^ 2 := by
    have := Complex.im_le_norm (y₀ ^ 2)
    rw [norm_pow] at this
    nlinarith [norm_nonneg y₀]
  have i2 : (2 * (r : ℂ) * (y₀ * e)).im ≤ 2 * R * |r| := by
    rw [show (2 * (r : ℂ) * (y₀ * e)) = ((2 * r : ℝ) : ℂ) * (y₀ * e) by push_cast; ring,
      Complex.im_ofReal_mul]
    have h1 := Complex.abs_im_le_norm (y₀ * e)
    rw [norm_mul, he, mul_one] at h1
    have h2 : 2 * r * (y₀ * e).im ≤ |2 * r * (y₀ * e).im| := le_abs_self _
    rw [abs_mul, abs_mul] at h2
    have : |(2 : ℝ)| = 2 := abs_two
    rw [this] at h2
    nlinarith [abs_nonneg r, abs_nonneg (y₀ * e).im]
  have i3 : ((r : ℂ) ^ 2 * e ^ 2).im = -(Real.sin (2 * δ) * r ^ 2) := by
    rw [show (r : ℂ) ^ 2 = ((r ^ 2 : ℝ) : ℂ) by push_cast; ring, Complex.im_ofReal_mul, e2]
    ring
  rw [hexp, add_im, add_im, i3]
  linarith

/-! ### The residues at the kernel poles -/


lemma n77_m9_uRexp_pole (h : n77_m9_uRadm x δ) (n : ℕ) :
    cexp (2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x) = -1 := by
  have hb := n77_m9_uRb_ne h
  have e : 2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x = π * I + (-(n + 1) : ℤ) * (2 * π * I) := by
    rw [n62_s_pt]; push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

theorem n77_m9_uRtendsto_res (h : n77_m9_uRadm x δ) (u : ℂ) (n : ℕ)
    (hg : n29_good x (n62_s_pt x δ (n + 1 / 2) 0)) :
    Tendsto (fun y ↦ (y - n62_s_pt x δ (n + 1 / 2) 0) * n77_m9_uf x u y)
      (𝓝[≠] (n62_s_pt x δ (n + 1 / 2) 0)) (𝓝 (n77_m9_ures x δ u n)) := by
  set a := n62_s_pt x δ (n + 1 / 2) 0
  have hb := n77_m9_uRb_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set k : ℂ → ℂ := fun y ↦ 1 + cexp (2 * π * y / z9_b x)
  have hd : HasDerivAt k (cexp (2 * π * a / z9_b x) * (2 * π / z9_b x)) a := by
    have : HasDerivAt (fun y : ℂ ↦ 2 * π * y / z9_b x) (2 * π / z9_b x) a := by
      simpa using ((hasDerivAt_id a).const_mul (2 * π : ℂ)).div_const (z9_b x)
    exact this.cexp.const_add 1
  rw [n77_m9_uRexp_pole h] at hd
  have hka : k a = 0 := by simp only [k]; rw [n77_m9_uRexp_pole h]; ring
  have hsl := hasDerivAt_iff_tendsto_slope.1 hd
  have hne : (-1 * (2 * π / z9_b x)) ≠ 0 := by simp [hb, hpi]
  have hinv := hsl.inv₀ hne
  have hA : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n77_m9_uPsi x y) a :=
    (by fun_prop : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y)) a).mul
      ((n29_continuousAt_Psi h.1 (n77_m9_cc_pos h.1)
      (n77_m9_cc_lt_one x) (n77_m9_cc_lt h.1) hg).comp
        (f := fun v : ℂ ↦ (x, v)) (x := a) (by fun_prop))
  have hlim := (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hinv
  have hval : cexp (-(π * I * a ^ 2) + 2 * π * u * a) * n77_m9_uPsi x a *
      (-1 * (2 * π / z9_b x))⁻¹ = n77_m9_ures x δ u n := by
    unfold n77_m9_ures; congr 1; field_simp
  rw [hval] at hlim
  refine hlim.congr' (Eventually.of_forall fun y ↦ ?_)
  simp only [slope_def_field, hka, sub_zero, n77_m9_uf, k]
  rw [div_eq_mul_inv _ (1 + _), inv_div]; ring

end MockTheta.N77
