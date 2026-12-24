module

public import MockTheta.N62SPsi
public import MockTheta.N34ELemma
public import QSeries.Analytic.LineStrip
import Mathlib.Tactic

/-!
# v17 Proposition 2: moving the line of the kernel integral across the kernel poles

Notation of `MockTheta.N62SDefs`, in the variable `y = b·s` of the kernel integral of v12:
`b = z9_b x`, `e = e^{−iδ}`, the lines `L_λ = −iλb + eℝ` (`n62_s_pt x δ λ r = −iλb + r·e`),
`Ψ = n29_Psi x (1/2)` and

  `f_u(y) = e^{−πiy² + 2πuy}·Ψ(y)/(1 + e^{2πy/b})`  (`n62_s_f x u y`),

the integrand of `J(u) = n29_FJ δ x u` (`n62_s_FJ_eq`). The kernel poles on the strip between
`L_0` and `L_N` are `y_n = −i(n + ½)b`, `n < N`; the zeros of `Φ_b` do not meet the strip when
`N|t| ≤ 1` and `|α| ≤ 70°` (`n62_s_good_strip`).

* `n62_s_adm x δ`: the standing hypotheses (`Re x > 0`, `Re(1/x) > ½`, `|x| ≤ ¼`, `δ` admissible,
  `|α| ≤ 70°` for `α = arg x/2 − δ`);
* `n62_s_FJ_eq`: `J(u) = ∫ f_u(r·e)·e dr` (all three cases `Im x > 0`, `< 0`, `= 0`);
* `n62_s_shift_y`: `∫_{L_0} f_u = ∫_{L_N} f_u − 2πi·Σ_{n<N} Res_{y_n} f_u` (Lemma E of v17 is the
  Gaussian bound `n62_s_f_bound` on the strip, from `N34.n34_e_far_local`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N62

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N43 QSeries.Analytic

/-- The standing hypotheses of Proposition 2. -/
def n62_s_adm (x : ℂ) (δ : ℝ) : Prop :=
  0 < x.re ∧ (1 / 2 : ℝ) < (x⁻¹).re ∧ ‖x‖ ≤ 1 / 4 ∧ 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
    |arg x / 2 - δ| ≤ 7 * π / 18

/-- The point `−iλb + r·e^{−iδ}` of the line `L_λ`. -/
def n62_s_pt (x : ℂ) (δ l r : ℝ) : ℂ := -(I * l * z9_b x) + r * cexp (-(δ * I))

/-- `f_u(y) = e^{−πiy² + 2πuy}·Ψ(y)/(1 + e^{2πy/b})`. -/
def n62_s_f (x u y : ℂ) : ℂ :=
  cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n62_s_Psi x y / (1 + cexp (2 * π * y / z9_b x))

variable {x : ℂ} {δ : ℝ}

/-! ### Geometry -/

lemma n62_s_x_ne (h : n62_s_adm x δ) : x ≠ 0 := n29_ne_zero_of_re h.1

lemma n62_s_b_ne (h : n62_s_adm x δ) : z9_b x ≠ 0 := n29_b_ne h.1

lemma n62_s_arg_b (h : n62_s_adm x δ) : arg (z9_b x) = arg x / 2 := by
  rw [z9_b, _root_.sqrt_eq_exp (n62_s_x_ne h), arg_exp]
  have h1 := neg_pi_lt_arg x
  have h2 := arg_le_pi x
  have hpi := Real.pi_pos
  have e : (Complex.log x / 2).im = arg x / 2 := by
    rw [div_ofNat_im, log_im]
  rw [e, toIocMod_eq_self]
  constructor <;> linarith

lemma n62_s_norm_b_sq (h : n62_s_adm x δ) : ‖z9_b x‖ ^ 2 = ‖x‖ := by
  rw [← norm_pow, n29_b_sq h.1]

lemma n62_s_b_eq (h : n62_s_adm x δ) :
    z9_b x = ‖z9_b x‖ * cexp (((arg x / 2 : ℝ) : ℂ) * I) := by
  rw [← n62_s_arg_b h, norm_mul_exp_arg_mul_I]

lemma n62_s_arg_abs (h : n62_s_adm x δ) : |arg x| < π / 2 := by
  rw [abs_lt]
  exact ⟨by have := Complex.neg_pi_div_two_lt_arg_iff.2 (Or.inl h.1); linarith,
    (Complex.arg_lt_pi_div_two_iff.2 (Or.inl h.1))⟩

/-- `Re(b·e^{iδ}) = |b|·cos γ`. -/
lemma n62_s_re_b_mul (h : n62_s_adm x δ) :
    (z9_b x * cexp (δ * I)).re = ‖z9_b x‖ * Real.cos (arg x / 2 + δ) := by
  conv_lhs => rw [n62_s_b_eq h]
  rw [mul_assoc, ← Complex.exp_add, show ((arg x / 2 : ℝ) : ℂ) * I + δ * I =
    ((arg x / 2 + δ : ℝ) : ℂ) * I by push_cast; ring, Complex.re_ofReal_mul,
    Complex.exp_ofReal_mul_I_re]

/-- `Re(e^{iδ}/b) = cos α/|b|`. -/
lemma n62_s_re_div_b (h : n62_s_adm x δ) :
    (cexp (δ * I) / z9_b x).re = Real.cos (arg x / 2 - δ) / ‖z9_b x‖ := by
  have hb := n62_s_b_ne h
  have hn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have e : cexp (δ * I) / z9_b x =
      ((1 / ‖z9_b x‖ : ℝ) : ℂ) * cexp (((-(arg x / 2 - δ)) : ℝ) * I) := by
    conv_lhs => rw [n62_s_b_eq h]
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

lemma n62_s_cos_gam_pos (h : n62_s_adm x δ) : 0 < Real.cos (arg x / 2 + δ) := by
  obtain ⟨-, -, -, hδ, hδ', -⟩ := h
  apply Real.cos_pos_of_mem_Ioo
  constructor
  · have := neg_abs_le (arg x / 2); linarith
  · have := le_abs_self (arg x / 2); linarith

lemma n62_s_cos_alpha (h : n62_s_adm x δ) : 26 / 25 ≤ π * Real.cos (arg x / 2 - δ) := by
  have hc := n43_pi_cos70
  have hpi := Real.pi_pos
  have hα := h.2.2.2.2.2
  have : Real.cos (7 * π / 18) ≤ Real.cos (arg x / 2 - δ) := by
    rw [← Real.cos_abs (arg x / 2 - δ)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hα
  nlinarith

lemma n62_s_slit (h : n62_s_adm x δ) : x ∈ slitPlane := Or.inl h.1

lemma n62_s_dadm (h : n62_s_adm x δ) : δ < π / 2 - |arg (z9_b x)| := by
  rw [n62_s_arg_b h]; exact h.2.2.2.2.1

lemma n62_s_im_pt_mul (l r : ℝ) :
    (n62_s_pt x δ l r * cexp (δ * I)).im = -(l * (z9_b x * cexp (δ * I)).re) := by
  have e : n62_s_pt x δ l r * cexp (δ * I) = -(I * (l * (z9_b x * cexp (δ * I)))) + r := by
    rw [n62_s_pt, add_mul, mul_assoc (r : ℂ), ← Complex.exp_add,
      show -((δ : ℂ) * I) + δ * I = 0 by ring, Complex.exp_zero]; ring
  rw [e]; simp [mul_re]

/-- `|t| = 2π|x|`. -/
lemma n62_s_norm_t (x : ℂ) : ‖n62_s_t x‖ = 2 * π * ‖x‖ := by
  rw [n62_s_t, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]; ring

/-- **No zero of `Φ_b` on the strip** between `L_0` and `L_N` when `N|t| ≤ 1`. -/
theorem n62_s_good_strip (h : n62_s_adm x δ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) {l : ℝ}
    (hlN : l ≤ N) (r : ℝ) : n29_good x (n62_s_pt x δ l r) := by
  intro m n hmn
  have hb := n62_s_b_ne h
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im := by rw [hmn]
  rw [n62_s_im_pt_mul] at h1
  have e : (-(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I)).im =
      -((m + 1 / 2) * (cexp (δ * I) / z9_b x).re + (n + 1 / 2) * (z9_b x * cexp (δ * I)).re) := by
    have : -(I * ((m + 1 / 2) / z9_b x + (n + 1 / 2) * z9_b x)) * cexp (δ * I) =
        -(I * (((m : ℝ) + 1 / 2 : ℝ) * (cexp (δ * I) / z9_b x) +
          ((n : ℝ) + 1 / 2 : ℝ) * (z9_b x * cexp (δ * I)))) := by push_cast; ring
    rw [this]; simp [mul_re]
  rw [e, n62_s_re_b_mul h, n62_s_re_div_b h] at h1
  have hcg := n62_s_cos_gam_pos h
  have hca := n62_s_cos_alpha h
  have hcg1 := Real.cos_le_one (arg x / 2 + δ)
  have hnx := n62_s_norm_b_sq h
  rw [n62_s_norm_t] at hN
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

lemma n62_s_ker_zero (h : n62_s_adm x δ) {y : ℂ} (hy : 1 + cexp (2 * π * y / z9_b x) = 0) :
    ∃ k : ℤ, y = I * z9_b x * (k + 1 / 2) := by
  have hb := n62_s_b_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have h1 : cexp (2 * π * y / z9_b x - π * I) = 1 := by
    rw [Complex.exp_sub, eq_neg_of_add_eq_zero_right hy, Complex.exp_pi_mul_I]; norm_num
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 h1
  refine ⟨k, ?_⟩
  have : 2 * π * y / z9_b x = π * I * (2 * k + 1) := by linear_combination hk
  field_simp at this
  linear_combination this / 2

/-- On the strip the only kernel poles are the points `−i(n + ½)b`, `r = 0`. -/
lemma n62_s_ker_strip (h : n62_s_adm x δ) {l r : ℝ}
    (hy : 1 + cexp (2 * π * n62_s_pt x δ l r / z9_b x) = 0) :
    r = 0 ∧ ∃ k : ℤ, l = -(k + 1 / 2) := by
  obtain ⟨k, hk⟩ := n62_s_ker_zero h hy
  have hpos : 0 < (z9_b x * cexp (δ * I)).re := by
    rw [n62_s_re_b_mul h]
    exact mul_pos (norm_pos_iff.2 (n62_s_b_ne h)) (n62_s_cos_gam_pos h)
  have h1 : (n62_s_pt x δ l r * cexp (δ * I)).im =
      ((I * z9_b x * (k + 1 / 2)) * cexp (δ * I)).im := by rw [hk]
  rw [n62_s_im_pt_mul] at h1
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
lemma n62_s_f_diff (h : n62_s_adm x δ) (u : ℂ) {y : ℂ} (hg : n29_good x y)
    (hk : 1 + cexp (2 * π * y / z9_b x) ≠ 0) : DifferentiableAt ℂ (n62_s_f x u) y := by
  have hc := n29_c_valid (n34_e_inv_re_pos h.1)
  have hP : DifferentiableAt ℂ (fun v ↦ n62_s_Psi x v) y :=
    (n29_differentiableAt_Psi h.1 (by norm_num) (by norm_num) h.2.1 hg).comp
      (f := fun v : ℂ ↦ (x, v)) (x := y) (by fun_prop)
  unfold n62_s_f
  exact ((by fun_prop : DifferentiableAt ℂ (fun v ↦ cexp (-(π * I * v ^ 2) + 2 * π * u * v)) y).mul
    hP).div (by fun_prop) hk

/-! ### The kernel integral as a line integral of `f_u` -/

lemma n62_s_gI_eq (u : ℂ) (r : ℝ) :
    n29_gI x (1 / 2) δ u r * n29_ker x δ r =
      n62_s_f x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  unfold n29_gI n29_ker n62_s_f n62_s_Psi
  rw [div_eq_mul_inv]; ring

/-- `J(u) = ∫ f_u(r·e^{−iδ})·e^{−iδ} dr`, for `Im x > 0` (products at `x`), `Im x < 0` (products
at `1/x`) and real `x` (Faddeev's integral). -/
theorem n62_s_FJ_eq (h : n62_s_adm x δ) (u : ℂ) :
    n29_FJ δ x u = ∫ r : ℝ, n62_s_f x u (r * cexp (-(δ * I))) * cexp (-(δ * I)) := by
  have hx := h.1
  have hcx := h.2.1
  simp_rw [← n62_s_gI_eq]
  unfold n29_FJ
  rcases lt_trichotomy x.im 0 with hxi | hxi | hxi
  · have h0 : ¬ 0 < x.im := by linarith
    simp only [h0, hxi, ↓reduceIte]
    exact n29_glue_J_lower hxi hx (by norm_num) (by norm_num) hcx u
  · have h0 : ¬ 0 < x.im := by linarith
    have h1 : ¬ x.im < 0 := by linarith
    simp only [h0, h1, ↓reduceIte]
    obtain ⟨k1, k2, k3⟩ := n29_c_valid (n34_e_inv_re_pos hx)
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    simp only
    unfold n29_gI
    rw [n34_e_Psi_indep hx k1 k2 k3 (by norm_num) (by norm_num) hcx
      (n29_good_line hx h.2.2.2.1 (n62_s_dadm h) r)]
  · simp only [hxi, ↓reduceIte]
    exact n29_glue_J_upper hxi hx (by norm_num) (by norm_num) hcx u

/-! ### Lemma E: a Gaussian bound for `f_u` on the strip -/

/-- `Re(e^{−iδ}/b) = cos γ/|b|`. -/
lemma n62_s_re_e_div_b (h : n62_s_adm x δ) :
    (cexp (-(δ * I)) / z9_b x).re = Real.cos (arg x / 2 + δ) / ‖z9_b x‖ := by
  have hb := n62_s_b_ne h
  have hn : (‖z9_b x‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hb
  have e : cexp (-(δ * I)) / z9_b x =
      ((1 / ‖z9_b x‖ : ℝ) : ℂ) * cexp (((-(arg x / 2 + δ)) : ℝ) * I) := by
    conv_lhs => rw [n62_s_b_eq h]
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

lemma n62_s_im_sq_le {y₀ : ℂ} {R : ℝ} (hy : ‖y₀‖ ≤ R) (r : ℝ) :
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

/-- **Lemma E of v17** (the ends): on the strip between `L_0` and `L_N`,
`|f_u(y)| ≤ C·e^{−κr² + L|r|}` for `|r| ≥ R₀`, `y = −iλb + r·e^{−iδ}`, `0 ≤ λ ≤ N`. -/
theorem n62_s_f_bound (h : n62_s_adm x δ) (u : ℂ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) :
    ∃ C κ L R₀ : ℝ, 0 < κ ∧ ∀ l : ℝ, 0 ≤ l → l ≤ N → ∀ r : ℝ, R₀ ≤ |r| →
      ‖n62_s_f x u (n62_s_pt x δ l r)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * |r|) := by
  obtain ⟨hx, hcx, hx4, hδ, hδ', -⟩ := id h
  have hb := n62_s_b_ne h
  have hbn : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  set R : ℝ := N * ‖z9_b x‖
  have hR : 0 ≤ R := by positivity
  obtain ⟨C₁, hC₁, S, hev⟩ := n34_e_far_local hR (n62_s_slit h) hδ (n62_s_dadm h)
  have hfar := hev.self_of_nhds
  set cg := Real.cos (arg x / 2 + δ)
  have hcg := n62_s_cos_gam_pos h
  set R₁ : ℝ := (N + 1) * ‖z9_b x‖ / cg
  have hs2 : 0 < Real.sin (2 * δ) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by have := abs_nonneg (arg x / 2); linarith)
  refine ⟨2 * C₁ * Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R), π * Real.sin (2 * δ),
    4 * π * R + 2 * π * ‖u‖, max S R₁, by positivity, fun l hl0 hlN r hr ↦ ?_⟩
  set y₀ : ℂ := -(I * l * z9_b x)
  have hy₀ : ‖y₀‖ ≤ R := by
    simp only [y₀, norm_neg, norm_mul, norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hl0, R]
    exact mul_le_mul_of_nonneg_right hlN hbn.le
  have hpt : n62_s_pt x δ l r = y₀ + r * cexp (-(δ * I)) := rfl
  have hgood : ∀ s : ℝ, n29_good x (y₀ + s * cexp (-(δ * I))) := fun s ↦
    n62_s_good_strip h hN hlN s
  have hiP := fun s : ℝ ↦ n34_e_iPhi_eq_Psi (c := 1 / 2) hx (by norm_num) (by norm_num) hcx
    (hgood s)
  obtain ⟨hL, hRt⟩ := hfar y₀ hy₀ hgood r
  set y := y₀ + r * cexp (-(δ * I))
  rw [hpt]
  -- elementary bounds
  have hG : ‖cexp (-(π * I * y ^ 2))‖ ≤
      Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have : (-(π * I * y ^ 2)).re = π * (y ^ 2).im := by simp [mul_re]
    rw [this]
    exact mul_le_mul_of_nonneg_left (n62_s_im_sq_le hy₀ r) hpi.le
  have hU : ‖cexp (2 * π * u * y)‖ ≤ Real.exp (2 * π * ‖u‖ * (R + |r|)) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.2
    have h1 := Complex.re_le_norm (2 * π * u * y)
    have h2 : ‖y‖ ≤ R + |r| := by
      calc ‖y‖ ≤ ‖y₀‖ + ‖(r : ℂ) * cexp (-(δ * I))‖ := norm_add_le _ _
        _ ≤ R + |r| := by
          rw [norm_mul, n29_norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]; linarith
    have h3 : ‖2 * π * u * y‖ = 2 * π * ‖u‖ * ‖y‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hpi]
    rw [h3] at h1
    have := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 2 * π * ‖u‖)
    linarith
  have hre : (2 * π * y / z9_b x).re =
      2 * π * ((y₀ / z9_b x).re + r * (cg / ‖z9_b x‖)) := by
    rw [show 2 * π * y / z9_b x = 2 * π * (y₀ / z9_b x + r * (cexp (-(δ * I)) / z9_b x)) by
      simp only [y]; ring]
    rw [← n62_s_re_e_div_b h]
    simp [mul_re]
  have hy0b : |(y₀ / z9_b x).re| ≤ N := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_div, div_le_iff₀ hbn]; exact hy₀
  have hR₁ : R₁ * (cg / ‖z9_b x‖) = N + 1 := by
    simp only [R₁]; field_simp; exact div_self hcg.ne'
  have hrR₁ : R₁ ≤ |r| := le_trans (le_max_right _ _) hr
  have hrS : S ≤ |r| := le_trans (le_max_left _ _) hr
  have hcgb : 0 < cg / ‖z9_b x‖ := div_pos hcg hbn
  have hexpo : -(π * I * y ^ 2) + 2 * π * u * y = -(π * I * y ^ 2) + 2 * π * u * y := rfl
  rcases le_or_gt 0 r with hr0 | hr0
  · -- right end: `|e^{πiy²}Ψ| ≤ C₁`, `|1 + e^{2πy/b}| ≥ 1`
    rw [abs_of_nonneg hr0] at hrR₁ hrS hr
    have hK : 1 ≤ ‖1 + cexp (2 * π * y / z9_b x)‖ := by
      have hre2 : 2 * π ≤ (2 * π * y / z9_b x).re := by
        rw [hre]
        have : (N + 1 : ℝ) ≤ r * (cg / ‖z9_b x‖) := by
          rw [← hR₁]; exact mul_le_mul_of_nonneg_right hrR₁ hcgb.le
        have := neg_abs_le (y₀ / z9_b x).re
        nlinarith
      have h1 : 2 ≤ ‖cexp (2 * π * y / z9_b x)‖ := by
        rw [Complex.norm_exp]
        calc (2 : ℝ) ≤ 2 * π + 1 := by linarith
          _ ≤ Real.exp (2 * π) := Real.add_one_le_exp _
          _ ≤ _ := Real.exp_le_exp.2 hre2
      have := norm_sub_norm_le (cexp (2 * π * y / z9_b x)) (-1)
      rw [sub_neg_eq_add, norm_neg, norm_one, add_comm] at this
      linarith
    have hP := hRt hrS
    rw [hiP] at hP
    have hsplit : n62_s_f x u y = cexp (-(π * I * y ^ 2)) * cexp (2 * π * u * y) *
        (cexp (-(π * I * y ^ 2)) * (cexp (π * I * y ^ 2) * n29_Psi x (1 / 2) y)) /
          (1 + cexp (2 * π * y / z9_b x)) := by
      unfold n62_s_f n62_s_Psi
      rw [Complex.exp_add]
      have : cexp (-(π * I * y ^ 2)) * cexp (π * I * y ^ 2) = 1 := by
        rw [← Complex.exp_add]; simp
      linear_combination (cexp (-(π * I * y ^ 2)) * cexp (2 * π * u * y) *
        n29_Psi x (1 / 2) y / (1 + cexp (2 * π * y / z9_b x))) * this.symm
    rw [hsplit, norm_div, norm_mul, norm_mul, norm_mul]
    have hK0 : 0 < ‖1 + cexp (2 * π * y / z9_b x)‖ := by linarith
    rw [div_le_iff₀ hK0]
    have hGn := norm_nonneg (cexp (-(π * I * y ^ 2)))
    have hUn := norm_nonneg (cexp (2 * π * u * y))
    calc _ ≤ Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
          Real.exp (2 * π * ‖u‖ * (R + |r|)) *
          (Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) * C₁) := by
          gcongr
      _ ≤ 2 * C₁ * Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
          Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) * 1 := by
          rw [mul_one]
          have e1 : Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
              Real.exp (2 * π * ‖u‖ * (R + |r|)) *
              (Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) * C₁) =
              C₁ * (Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2))) := by
            have e2 : Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
                Real.exp (2 * π * ‖u‖ * (R + |r|)) *
                Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) =
                Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
                Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
                Real.exp (-(π * Real.sin (2 * δ) * r ^ 2)) := by
              simp only [← Real.exp_add]; ring_nf
            rw [← e2]; ring
          rw [e1]
          have : Real.exp (-(π * Real.sin (2 * δ) * r ^ 2)) ≤ 1 :=
            Real.exp_le_one_iff.2 (by
              have := mul_nonneg (mul_nonneg hpi.le hs2.le) (sq_nonneg r); linarith)
          have hp : 0 ≤ Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) :=
            by positivity
          have h5 := mul_le_mul_of_nonneg_left this hp
          have h6 := mul_le_mul_of_nonneg_left h5 hC₁.le
          nlinarith
      _ ≤ _ := by gcongr
  · -- left end: `|Ψ| ≤ C₁`, `|1 + e^{2πy/b}| ≥ ½`
    rw [abs_of_neg hr0] at hrR₁ hrS hr
    have hK : 1 / 2 ≤ ‖1 + cexp (2 * π * y / z9_b x)‖ := by
      have hre2 : (2 * π * y / z9_b x).re ≤ -(2 * π) := by
        rw [hre]
        have : (N + 1 : ℝ) ≤ -r * (cg / ‖z9_b x‖) := by
          rw [← hR₁]; exact mul_le_mul_of_nonneg_right hrR₁ hcgb.le
        have := le_abs_self (y₀ / z9_b x).re
        nlinarith
      have h1 : ‖cexp (2 * π * y / z9_b x)‖ ≤ 1 / 2 := by
        rw [Complex.norm_exp]
        calc _ ≤ Real.exp (-(2 * π)) := Real.exp_le_exp.2 hre2
          _ ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
          _ ≤ 1 / 2 := by
            have := Real.exp_one_gt_d9
            rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      have := norm_sub_norm_le (1 : ℂ) (-cexp (2 * π * y / z9_b x))
      rw [sub_neg_eq_add, norm_neg, norm_one] at this
      linarith
    have hP := hL (by linarith)
    rw [hiP] at hP
    unfold n62_s_f n62_s_Psi
    rw [Complex.exp_add, norm_div, norm_mul, norm_mul]
    have hK0 : 0 < ‖1 + cexp (2 * π * y / z9_b x)‖ := by linarith
    rw [div_le_iff₀ hK0]
    calc _ ≤ Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
          Real.exp (2 * π * ‖u‖ * (R + |r|)) * C₁ := by gcongr
      _ ≤ 2 * C₁ * Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
          Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
            (1 / 2) := by
          have e1 : Real.exp (π * (R ^ 2 + 2 * R * |r| - Real.sin (2 * δ) * r ^ 2)) *
              Real.exp (2 * π * ‖u‖ * (R + |r|)) =
              Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) *
              Real.exp (-(π * R ^ 2) - 2 * π * R * |r|) := by
            simp only [← Real.exp_add]; ring_nf
          rw [e1]
          have : Real.exp (-(π * R ^ 2) - 2 * π * R * |r|) ≤ 1 :=
            Real.exp_le_one_iff.2 (by
              have := mul_nonneg (mul_nonneg hpi.le hR) (abs_nonneg r)
              have := mul_nonneg hpi.le (sq_nonneg R); linarith)
          have hp : 0 ≤ Real.exp (2 * π * R ^ 2 + 2 * π * ‖u‖ * R) *
              Real.exp (-(π * Real.sin (2 * δ) * r ^ 2) + (4 * π * R + 2 * π * ‖u‖) * |r|) :=
            by positivity
          have h5 := mul_le_mul_of_nonneg_left this hp
          have h6 := mul_le_mul_of_nonneg_left h5 hC₁.le
          nlinarith
      _ ≤ _ := by gcongr

/-! ### The residues at the kernel poles -/

/-- The residue `Res_{y_n} f_u = −(b/2π)·e^{−πiy_n² + 2πuy_n}·Ψ(y_n)`, `y_n = −i(n + ½)b`. -/
def n62_s_res (x : ℂ) (δ : ℝ) (u : ℂ) (n : ℕ) : ℂ :=
  cexp (-(π * I * n62_s_pt x δ (n + 1 / 2) 0 ^ 2) + 2 * π * u * n62_s_pt x δ (n + 1 / 2) 0) *
    n62_s_Psi x (n62_s_pt x δ (n + 1 / 2) 0) * (-(z9_b x / (2 * π)))

lemma n62_s_exp_pole (h : n62_s_adm x δ) (n : ℕ) :
    cexp (2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x) = -1 := by
  have hb := n62_s_b_ne h
  have e : 2 * π * n62_s_pt x δ (n + 1 / 2) 0 / z9_b x = π * I + (-(n + 1) : ℤ) * (2 * π * I) := by
    rw [n62_s_pt]; push_cast; field_simp; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I]; ring

theorem n62_s_tendsto_res (h : n62_s_adm x δ) (u : ℂ) (n : ℕ)
    (hg : n29_good x (n62_s_pt x δ (n + 1 / 2) 0)) :
    Tendsto (fun y ↦ (y - n62_s_pt x δ (n + 1 / 2) 0) * n62_s_f x u y)
      (𝓝[≠] (n62_s_pt x δ (n + 1 / 2) 0)) (𝓝 (n62_s_res x δ u n)) := by
  set a := n62_s_pt x δ (n + 1 / 2) 0
  have hb := n62_s_b_ne h
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  set k : ℂ → ℂ := fun y ↦ 1 + cexp (2 * π * y / z9_b x)
  have hd : HasDerivAt k (cexp (2 * π * a / z9_b x) * (2 * π / z9_b x)) a := by
    have : HasDerivAt (fun y : ℂ ↦ 2 * π * y / z9_b x) (2 * π / z9_b x) a := by
      simpa using ((hasDerivAt_id a).const_mul (2 * π : ℂ)).div_const (z9_b x)
    exact this.cexp.const_add 1
  rw [n62_s_exp_pole h] at hd
  have hka : k a = 0 := by simp only [k]; rw [n62_s_exp_pole h]; ring
  have hsl := hasDerivAt_iff_tendsto_slope.1 hd
  have hne : (-1 * (2 * π / z9_b x)) ≠ 0 := by simp [hb, hpi]
  have hinv := hsl.inv₀ hne
  have hA : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y) * n62_s_Psi x y) a :=
    (by fun_prop : ContinuousAt (fun y ↦ cexp (-(π * I * y ^ 2) + 2 * π * u * y)) a).mul
      ((n29_continuousAt_Psi h.1 (by norm_num) (by norm_num) h.2.1 hg).comp
        (f := fun v : ℂ ↦ (x, v)) (x := a) (by fun_prop))
  have hlim := (hA.tendsto.mono_left nhdsWithin_le_nhds).mul hinv
  have hval : cexp (-(π * I * a ^ 2) + 2 * π * u * a) * n62_s_Psi x a *
      (-1 * (2 * π / z9_b x))⁻¹ = n62_s_res x δ u n := by
    unfold n62_s_res; congr 1; field_simp
  rw [hval] at hlim
  refine hlim.congr' (Eventually.of_forall fun y ↦ ?_)
  simp only [slope_def_field, hka, sub_zero, n62_s_f, k]
  rw [div_eq_mul_inv _ (1 + _), inv_div]; ring

/-- **Moving the line across the poles**: with `J_λ = ∫ f_u(−iλb + r·e)·e dr`,
`J_0 = J_N − 2πi·Σ_{n<N} Res_{y_n} f_u` when `N|t| ≤ 1`. -/
theorem n62_s_shift_y (h : n62_s_adm x δ) (u : ℂ) {N : ℕ} (hN : N * ‖n62_s_t x‖ ≤ 1) :
    (∫ r : ℝ, n62_s_f x u (n62_s_pt x δ 0 r) * cexp (-(δ * I))) =
      (∫ r : ℝ, n62_s_f x u (n62_s_pt x δ N r) * cexp (-(δ * I))) -
        2 * π * I * ∑ n ∈ Finset.range N, n62_s_res x δ u n := by
  obtain ⟨C, κ, L, R₀, hκ, hB⟩ := n62_s_f_bound h u hN
  set e := cexp (-(δ * I))
  have hb := n62_s_b_ne h
  have hwe : 0 < (I * z9_b x / e).im := by
    have : I * z9_b x / e = I * (z9_b x * cexp (δ * I)) := by
      simp only [e]; rw [div_eq_iff (Complex.exp_ne_zero _), mul_assoc, mul_assoc,
        ← Complex.exp_add]; simp
    rw [this, show (I * (z9_b x * cexp (δ * I))).im = (z9_b x * cexp (δ * I)).re by simp,
      n62_s_re_b_mul h]
    exact mul_pos (norm_pos_iff.2 hb) (n62_s_cos_gam_pos h)
  -- one strip
  have step : ∀ n : ℕ, n < N →
      (∫ r : ℝ, n62_s_f x u (n62_s_pt x δ (n + 1) r) * e) -
        (∫ r : ℝ, n62_s_f x u (n62_s_pt x δ n r) * e) = 2 * π * I * n62_s_res x δ u n := by
    intro n hn
    have hnN : (n : ℝ) + 1 ≤ N := by exact_mod_cast hn
    set g := n62_s_pt x δ (n + 1) 0
    have hpt : ∀ r t : ℝ, g + r * e + t * (I * z9_b x) = n62_s_pt x δ (n + 1 - t) r := by
      intro r t; simp only [g, n62_s_pt, e]; push_cast; ring
    have hpole : g + ((0 : ℝ) : ℂ) * e + ((1 / 2 : ℝ) : ℂ) * (I * z9_b x) =
        n62_s_pt x δ (n + 1 / 2) 0 := by rw [hpt]; congr 1; ring
    have hgood : ∀ r t : ℝ, t ∈ Icc (0 : ℝ) 1 → n29_good x (n62_s_pt x δ (n + 1 - t) r) :=
      fun r t ht ↦ n62_s_good_strip h hN (by linarith [ht.1]) r
    have key := integral_line_sub_strip (f := n62_s_f x u) (g := g) (e := e) (w := I * z9_b x)
      (c := n62_s_res x δ u n) (T := 1) (rp := 0) (tp := 1 / 2) (C := C) (κ := κ) (L := L)
      (R₀ := R₀) hwe (by norm_num) (by norm_num) hκ
      (fun r t ht hne ↦ by
        rw [hpt] at hne ⊢
        refine n62_s_f_diff h u (hgood r t ht) fun hk ↦ hne ?_
        obtain ⟨hr, k, hl⟩ := n62_s_ker_strip h hk
        have hk1 : (n : ℝ) ≤ -(k + 1 / 2) := by rw [← hl]; linarith [ht.2]
        have hk2 : -(k + 1 / 2) ≤ (n : ℝ) + 1 := by rw [← hl]; linarith [ht.1]
        have hkn : k = -(n : ℤ) - 1 := by
          have a1 : (k : ℝ) < -n := by linarith
          have a2 : (-(n : ℝ) - 2) < k := by linarith
          have b1 : k < -(n : ℤ) := by exact_mod_cast a1
          have b2 : -(n : ℤ) - 2 < k := by exact_mod_cast a2
          omega
        rw [hpole, hr]; congr 1
        rw [hkn] at hl; push_cast at hl; linarith)
      (by
        rw [hpole]
        have hgp : n29_good x (n62_s_pt x δ (n + 1 / 2) 0) :=
          n62_s_good_strip h hN (by linarith) 0
        have ev1 : ∀ᶠ y in 𝓝 (n62_s_pt x δ (n + 1 / 2) 0), n29_good x y :=
          ((by fun_prop : Continuous fun y : ℂ ↦ (x, y)).tendsto _).eventually
            (n34_e_good_eventually (n62_s_slit h) hgp)
        have ev2 : ∀ᶠ y in 𝓝 (n62_s_pt x δ (n + 1 / 2) 0),
            ‖y - n62_s_pt x δ (n + 1 / 2) 0‖ < ‖z9_b x‖ :=
          by filter_upwards [Metric.ball_mem_nhds _ (norm_pos_iff.2 hb)] with y hy
             rwa [Metric.mem_ball, dist_eq_norm] at hy
        filter_upwards [nhdsWithin_le_nhds (ev1.and ev2), self_mem_nhdsWithin] with y hy hy0
        refine n62_s_f_diff h u hy.1 fun hk ↦ hy0 (Set.mem_singleton_iff.2 ?_)
        obtain ⟨k, hk⟩ := n62_s_ker_zero h hk
        have hd : y - n62_s_pt x δ (n + 1 / 2) 0 = I * z9_b x * ((k + n + 1 : ℤ) : ℂ) := by
          rw [hk, n62_s_pt]; push_cast; ring
        have h2 := hy.2
        rw [hd, norm_mul, norm_mul, norm_I, one_mul, Complex.norm_intCast] at h2
        have h3 : |((k + n + 1 : ℤ) : ℝ)| < 1 := by
          have := norm_pos_iff.2 hb; nlinarith
        have h4 : k + n + 1 = 0 := by
          rw [abs_lt] at h3
          have a1 : k + n + 1 < 1 := by exact_mod_cast h3.2
          have a2 : -1 < k + n + 1 := by exact_mod_cast h3.1
          omega
        rw [hk, n62_s_pt]
        have : (k : ℂ) = -(n : ℂ) - 1 := by
          have : ((k + n + 1 : ℤ) : ℂ) = 0 := by rw [h4]; simp
          push_cast at this; linear_combination this
        rw [this]; push_cast; ring)
      (by rw [hpole]; exact n62_s_tendsto_res h u n (n62_s_good_strip h hN (by linarith) 0))
      (fun r hr t ht ↦ by
        rw [hpt]; exact hB _ (by linarith [ht.2]) (by linarith [ht.1]) r hr)
    obtain ⟨-, -, hk⟩ := key
    have e1 : ∀ r : ℝ, g + r * e = n62_s_pt x δ (n + 1) r := fun r ↦ by
      simpa using hpt r 0
    have e2 : ∀ r : ℝ, g + ((1 : ℝ) : ℂ) * (I * z9_b x) + r * e = n62_s_pt x δ n r := fun r ↦ by
      rw [show g + ((1 : ℝ) : ℂ) * (I * z9_b x) + r * e = g + r * e + ((1 : ℝ) : ℂ) * (I * z9_b x)
        by ring, hpt]; congr 1; ring
    simp only [e1, e2] at hk
    exact hk
  -- iterate
  have hsum : ∀ M : ℕ, M ≤ N →
      (∫ r : ℝ, n62_s_f x u (n62_s_pt x δ M r) * e) -
        (∫ r : ℝ, n62_s_f x u (n62_s_pt x δ 0 r) * e) =
          2 * π * I * ∑ n ∈ Finset.range M, n62_s_res x δ u n := by
    intro M
    induction M with
    | zero => intro; simp
    | succ M ih =>
      intro hM
      have := step M (by omega)
      rw [Finset.sum_range_succ, mul_add, ← ih (by omega), ← this]
      push_cast; ring
  have := hsum N le_rfl
  linear_combination -this

end MockTheta.N62
