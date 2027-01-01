module

public import MockTheta.N74FT1
public import MockTheta.N74FCl
public import MockTheta.N74FC122
import Mathlib.Tactic

/-!
# v120 Theorem 123, Step 5: the contour `L″` for `T₁`

Notation of v120: `t = −2πix`, `E₀(v) = e^{Λ(v)}e^{−v²/(4t)}e^{cv}` (`n74_f_E0`),
`v_± = ±2πi/3` (`n74_f_ws`, `−n74_f_ws`), `κ = 2^{1/2}3^{−1/4}`, `b = x^{1/2}`.
The contour `L″` is the line `Im v = 2π/3` from `−∞` to `v₊`, then the imaginary axis from `v₊`
down to `−iπ`; in the parameter `s` it is `v₊ + (s + 4π/3)` for `s ≤ −4π/3` and `v₋ − is` for
`−4π/3 ≤ s ≤ π/3` (`n74_f_f1`, with the factor `i·e^{−cv₋}`).

* `n74_f_fad_axis`: Lemma S on the axis, `|Λ(iη) + Li₂(−e^{iη})/t| ≤ C|t|` for `|η| ≤ 5π/6`;
* `n74_f_L1_T1`: (L1) on `L″` with the constant `1/400` (Step 5 of the text); the asymptotics
  of `T₁` are `n74_f_T1_asymp` in `MockTheta.N74FT1M`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Interval

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.N49 MockTheta.N63 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

/-- `|L₀(iη)| ≤ 2` for `|η| ≤ 5π/6`. -/
lemma n74_f_norm_L0_axis {η : ℝ} (hη : |η| ≤ 5 * π / 6) : ‖n63_f_L0 ((η : ℂ) * I)‖ ≤ 2 := by
  have hpi := Real.pi_pos
  have h56 : Real.cos (5 * π / 6) = -(√3 / 2) := by
    rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hcos : -(√3 / 2) ≤ Real.cos η := by
    rw [← h56, ← Real.cos_abs η]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hη
  have h3 : √3 ≤ 1.75 := by rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have hn1 : ‖1 + cexp ((η : ℂ) * I)‖ ^ 2 = 2 + 2 * Real.cos η := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [add_re, add_im, one_re, one_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    nlinarith [Real.sin_sq_add_cos_sq η]
  have hpos : 1 / 2 ≤ ‖1 + cexp ((η : ℂ) * I)‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
    rw [hn1]; nlinarith
  rw [n63_f_L0, norm_div, norm_neg, Complex.norm_exp_ofReal_mul_I, div_le_iff₀ (by linarith)]
  linarith

/-- Lemma S on the imaginary axis. -/
theorem n74_f_fad_axis : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 →
    ∀ η : ℝ, |η| ≤ 5 * π / 6 →
    ‖fadInt x ((η : ℂ) * I) (1 / 2) + Li2c (-cexp ((η : ℂ) * I)) / (-2 * π * I * x)‖ ≤
      C * ‖-2 * π * I * x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨C, hC, h⟩ := n74_f_fadS (ε := π / 6) (by positivity)
  refine ⟨C + ‖n63_b_coef 1‖ * 2, by positivity, fun x hx0 hx4 harg η hη ↦ ?_⟩
  refine (h x hx0 hx4 harg _ (by simp; linarith)).trans ?_
  gcongr
  exact n74_f_norm_L0_axis hη

/-- The phase along `L″` (the third branch, beyond `−iπ`, only makes (L1) hold on all of `ℝ`). -/
def n74_f_Vc1 (x : ℂ) (s : ℝ) : ℂ :=
  if s ≤ -(4 * π / 3) then n74_f_V (n74_f_ws + ((min s (-(4 * π / 3)) + 4 * π / 3 : ℝ) : ℂ))
  else if s ≤ π / 3 then (π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I
  else n74_f_V (-n74_f_ws) - (s : ℂ) * (((x.im / ‖x‖ : ℝ) : ℂ) - ((x.re / ‖x‖ : ℝ) : ℂ) * I)

/-- The integrand along `L″` in the parameter `s`, times `i·e^{−cv₋}`. -/
def n74_f_f1 (x : ℂ) (c s : ℝ) : ℂ :=
  if s ≤ -(4 * π / 3) then
    I * cexp (c * n74_f_ws) * n74_f_E0 x c (n74_f_ws + ((min s (-(4 * π / 3)) + 4 * π / 3 : ℝ) : ℂ))
  else if s ≤ π / 3 then
    cexp (c * n74_f_ws) *
      n74_f_E0 x c (((0 : ℝ) : ℂ) +
        ((-(2 * π / 3) - max (-(4 * π / 3)) (min s (π / 3)) : ℝ) : ℂ) * I)
  else 0

lemma n74_f_ws_eq : n74_f_ws = ((2 * π / 3 : ℝ) : ℂ) * I := by
  rw [n74_f_ws]; push_cast; ring

/-- (L1) on `L″`, constant `1/400`. -/
lemma n74_f_L1_T1 (hx0 : x ≠ 0) (ha : 0.89 ≤ x.re / ‖x‖) (hb : 0 ≤ x.im / ‖x‖)
    (hba : x.im / ‖x‖ ≤ x.re / ‖x‖ / 2)
    (hab : (x.re / ‖x‖) ^ 2 + (x.im / ‖x‖) ^ 2 = 1) (s : ℝ) :
    ((n74_f_Vc1 x s - n74_f_V (-n74_f_ws)) *
      (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re ≤ -(1 / 400 * min (s ^ 2) |s|) := by
  have hpi := Real.pi_pos
  have hCl := n74_d_Cl2_ge
  rw [n74_f_t_ratio hx0]
  set a := x.re / ‖x‖
  set b := x.im / ‖x‖
  have hm1 := min_le_left (s ^ 2) |s|
  have hm2 := min_le_right (s ^ 2) |s|
  by_cases h1 : s ≤ -(4 * π / 3)
  · simp only [n74_f_Vc1, h1, ↓reduceIte, min_eq_left h1]
    set r := s + 4 * π / 3 with hr
    have hr0 : r ≤ 0 := by linarith
    have hL := n74_f_L1_line ha hb hba (r := r) (by linarith)
    simp only [n74_f_phiL] at hL
    have e : n74_f_V (n74_f_ws + (r : ℂ)) - n74_f_V (-n74_f_ws) =
        (n74_f_V (n74_f_ws + r) - n74_f_V n74_f_ws) + 2 * Cl2 (π / 3) * I := by
      rw [n74_f_V_ws, n74_f_V_vm]; ring
    rw [e, add_mul, add_re]
    have h2 : ((2 * Cl2 (π / 3) * I) * ((b : ℂ) + (a : ℂ) * I)).re = -(2 * Cl2 (π / 3) * a) := by
      simp
    rw [h2]
    have hs : |s| = -r + 4 * π / 3 := by rw [abs_of_neg (by linarith)]; linarith
    have hprod : 1.78 ≤ 2 * Cl2 (π / 3) * a := by nlinarith
    have hpi3 := Real.pi_lt_d2
    rcases le_or_gt |r| 1 with hr1 | hr1
    · have : min (s ^ 2) |s| ≤ 1 + 4 * π / 3 := by
        rw [abs_of_nonpos hr0] at hr1; linarith
      have hm0 : 0 ≤ min (r ^ 2) |r| := le_min (sq_nonneg r) (abs_nonneg r)
      linarith
    · have hmin : min (r ^ 2) |r| = |r| := min_eq_right (by nlinarith [abs_nonneg r, sq_abs r])
      rw [hmin, abs_of_nonpos hr0] at hL
      rw [abs_of_nonpos hr0] at hr1
      linarith
  by_cases h2 : s ≤ π / 3
  · simp only [n74_f_Vc1, h1, h2, ↓reduceIte, n74_f_V_vm]
    have hq := n74_f_Cl2_quad (θ := π / 3 - s) (by linarith) (by linarith)
    have e : ((((π : ℂ) ^ 2 / 12 - Cl2 (π / 3 - s) * I) - ((π : ℂ) ^ 2 / 12 - Cl2 (π / 3) * I)) *
        ((b : ℂ) + (a : ℂ) * I)).re = a * (Cl2 (π / 3 - s) - Cl2 (π / 3)) := by
      simp; ring
    rw [e]
    have hsq : (π / 3 - s - π / 3) ^ 2 = s ^ 2 := by ring
    rw [hsq] at hq
    have : a * (Cl2 (π / 3 - s) - Cl2 (π / 3)) ≤ -(a * (s ^ 2 / 320)) := by
      have := mul_le_mul_of_nonneg_left hq (by linarith : (0 : ℝ) ≤ a); linarith
    nlinarith [sq_nonneg s]
  · have hs : π / 3 < s := not_le.1 h2
    simp only [n74_f_Vc1, h1, h2, ↓reduceIte]
    have e : ((n74_f_V (-n74_f_ws) - (s : ℂ) * ((b : ℂ) - (a : ℂ) * I) - n74_f_V (-n74_f_ws)) *
        ((b : ℂ) + (a : ℂ) * I)).re = -(s * (b ^ 2 + a ^ 2)) := by
      simp; ring
    rw [e, show b ^ 2 + a ^ 2 = 1 by linarith]
    rw [abs_of_pos (by linarith : (0 : ℝ) < s)] at hm2 ⊢
    linarith

end MockTheta.N74
