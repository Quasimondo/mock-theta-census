module

public import MockTheta.N77P9T313u
public import MockTheta.N77P9T313b
public import MockTheta.N77P9T313c
public import MockTheta.N21Defs
public import MockTheta.N33PropE
import Mathlib.Tactic

/-!
# v279 Theorem 313 (3) (iii): `p·T·K` is exponentially small

`p·T = n21_p x·e^{πi(2a − 1)/x}` (as in `n77_c_cor134`), `|p·T| = e^{−2π(1 − a)·Im x/|x|²}`
(`n77_p9_pT_norm`), and `K = i·P·e^{−πia}·I(a/b)`.

* on `[½, 1]`: `|p·T| ≤ 1` and Theorem 313 (2) (`n77_p9_thm313_2`);
* on `[a₀, ½]`: Theorem 313 (1) uniformly in `a` (`n77_p9_thm313_1u`),
  `|M| ≤ 2·|e^{V_a(w₁)/t}|` (`n77_p9_M_le`), `Re(V_a(w₁) + π²/12) < π²/60` (`n77_p9_Rk_lt`),
  `Im V_a(w₁) = Vol ≥ 0`, so the exponent is at most `−(119π/120)·sin ε/|x|`;
* `√Y·e^{−kY} ≤ (1 + 2/k)·e^{−kY/2}` (`n77_p9_sqrt_exp`) absorbs the powers of `|x|`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N51
  MockTheta.N53 MockTheta.N54 MockTheta.N76 MockTheta.V189 QSeries.Analytic QSeries.Modular

/-- `|p·T| = e^{−2π(1 − a)·Im x/|x|²}`. -/
lemma n77_p9_pT_norm (a : ℝ) {x : ℂ} (hx0 : x ≠ 0) :
    ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ =
      Real.exp (-(2 * π * (1 - a) * x.im / ‖x‖ ^ 2)) := by
  rw [n21_p, qOf, ← Complex.exp_add, Complex.norm_exp]
  congr 1
  have e : 2 * π * I * (-1 / x / 2) + π * I * (2 * a - 1) / x =
      ((2 * π * (a - 1) : ℝ) : ℂ) * (I * x⁻¹) := by push_cast; field_simp; ring
  rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.inv_im, Complex.normSq_eq_norm_sq]
  field_simp
  ring

/-- `√Y·e^{−kY} ≤ (1 + 2/k)·e^{−kY/2}` for `k > 0`, `Y ≥ 0`. -/
lemma n77_p9_sqrt_exp {k Y : ℝ} (hk : 0 < k) (hY : 0 ≤ Y) :
    Real.sqrt Y * Real.exp (-(k * Y)) ≤ (1 + 2 / k) * Real.exp (-(k / 2 * Y)) := by
  have h1 : Real.sqrt Y ≤ 1 + Y := by
    have := Real.sq_sqrt hY
    nlinarith [Real.sqrt_nonneg Y]
  have h2 : Y ≤ 2 / k * Real.exp (k / 2 * Y) := by
    have := Real.add_one_le_exp (k / 2 * Y)
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]; nlinarith
  have h3 : Real.exp (-(k * Y)) ≤ Real.exp (-(k / 2 * Y)) := Real.exp_le_exp.2 (by nlinarith)
  have h4 : Real.exp (k / 2 * Y) * Real.exp (-(k * Y)) = Real.exp (-(k / 2 * Y)) := by
    rw [← Real.exp_add]; ring_nf
  have he := Real.exp_pos (-(k * Y))
  calc Real.sqrt Y * Real.exp (-(k * Y)) ≤ (1 + Y) * Real.exp (-(k * Y)) := by gcongr
    _ = Real.exp (-(k * Y)) + Y * Real.exp (-(k * Y)) := by ring
    _ ≤ Real.exp (-(k / 2 * Y)) + 2 / k * Real.exp (k / 2 * Y) * Real.exp (-(k * Y)) := by
        gcongr
    _ = (1 + 2 / k) * Real.exp (-(k / 2 * Y)) := by rw [mul_assoc, h4]; ring

/-- `1/√(Im x) ≤ √(Im x/|x|²)/s₀` when `Im x ≥ s₀|x| > 0`. -/
lemma n77_p9_inv_sqrt_im {x : ℂ} {s0 : ℝ} (hs0 : 0 < s0) (hx0 : x ≠ 0)
    (hs : s0 * ‖x‖ ≤ x.im) :
    1 / Real.sqrt x.im ≤ Real.sqrt (x.im / ‖x‖ ^ 2) / s0 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hi : 0 < x.im := lt_of_lt_of_le (by positivity) hs
  rw [Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hn.le, div_div,
    div_le_div_iff₀ (Real.sqrt_pos.2 hi) (by positivity), one_mul]
  have := Real.mul_self_sqrt hi.le
  nlinarith [Real.sqrt_nonneg x.im]

/-- `1/√|x| ≤ √(Im x/|x|²)/s₀` when `Im x ≥ s₀|x| > 0`. -/
lemma n77_p9_inv_sqrt_norm {x : ℂ} {s0 : ℝ} (hs0 : 0 < s0) (hx0 : x ≠ 0)
    (hs : s0 * ‖x‖ ≤ x.im) :
    1 / Real.sqrt ‖x‖ ≤ Real.sqrt (x.im / ‖x‖ ^ 2) / s0 := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hi : 0 < x.im := lt_of_lt_of_le (by positivity) hs
  have h := n77_p9_inv_sqrt_im hs0 hx0 hs
  refine le_trans ?_ h
  rw [one_div_le_one_div (Real.sqrt_pos.2 hn) (Real.sqrt_pos.2 hi)]
  exact Real.sqrt_le_sqrt ((abs_im_le_norm x).trans' (le_abs_self _))

/-- `|M(x)| ≤ 2·|e^{V/t}|` for the kernel root `W = W_k(a)`. -/
lemma n77_p9_M_le (a : ℝ) {x : ℂ} (hxr : 0 < x.re) :
    ‖n54_s_M a (n46_W1 a) x‖ ≤
      2 * ‖cexp (n51_dV a (Complex.log (n46_W1 a)) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  set W := n46_W1 a
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxr; simp at hxr
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hb := n29_b_ne hxr
  have hbn : ‖z9_b x‖ ^ 2 = ‖x‖ := by rw [← norm_pow, n29_b_sq hxr]
  have hbn0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  -- `|(1 + W)/(1 + 2W)| ≤ 2`
  have h1W : ‖1 + W‖ ≤ 2 := by
    rw [n53_l_one_add_W1]; rw [norm_neg]
    exact n53_l_norm_le_two (n46_W_eq a)
  have h2W : √3 ≤ ‖1 + 2 * W‖ := by
    have e : 1 + 2 * W = -(1 + 2 * n46_W a) := by simp only [W, n46_W1]; ring
    rw [e, norm_neg]; exact (n46_norm_one_add_two_W a).1
  have hs3 : (1 : ℝ) ≤ √3 := by
    rw [show (1 : ℝ) = √1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hq : ‖(1 + W) / (1 + 2 * W)‖ ≤ 2 := by
    rw [norm_div, div_le_iff₀ (by linarith)]; nlinarith [norm_nonneg (1 + W)]
  -- the square root
  set z : ℂ := 2 * π * (-2 * π * I * x) * (1 + W) / (1 + 2 * W)
  have hz : ‖z‖ ≤ 8 * π ^ 2 * ‖x‖ := by
    have e : z = 4 * π ^ 2 * (-I * x) * ((1 + W) / (1 + 2 * W)) := by simp only [z]; ring
    have h4 : ‖(4 : ℂ) * π ^ 2‖ = 4 * π ^ 2 := by
      rw [norm_mul, Complex.norm_ofNat, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hpi.le]
    have hI : ‖-I * x‖ = ‖x‖ := by rw [norm_mul, norm_neg, Complex.norm_I, one_mul]
    rw [e, norm_mul (4 * (π : ℂ) ^ 2 * (-I * x)), norm_mul (4 * (π : ℂ) ^ 2), h4, hI]
    have : 0 ≤ 4 * π ^ 2 * ‖x‖ := by positivity
    nlinarith
  have hzs : ‖z ^ (1 / 2 : ℂ)‖ ≤ Real.sqrt ‖z‖ := by
    refine (norm_cpow_le _ _).trans (le_of_eq ?_)
    rw [Real.sqrt_eq_rpow]; simp
  set r := ‖z ^ (1 / 2 : ℂ)‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hr2 : r ^ 2 ≤ 8 * π ^ 2 * ‖x‖ := by
    have := Real.sq_sqrt (norm_nonneg z)
    nlinarith [Real.sqrt_nonneg ‖z‖]
  have hB : 0 < 2 * π * ‖z9_b x‖ := by positivity
  have hrB : r ≤ 2 * (2 * π * ‖z9_b x‖) := by nlinarith
  unfold n54_s_M
  rw [norm_mul, norm_mul, norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg hpi.le]
  have he := norm_nonneg (cexp (n51_dV a (Complex.log W) / (-2 * π * I * x)))
  calc 1 / (2 * π * ‖z9_b x‖) * r *
        ‖cexp (n51_dV a (Complex.log W) / (-2 * π * I * x))‖
      ≤ 1 / (2 * π * ‖z9_b x‖) * (2 * (2 * π * ‖z9_b x‖)) *
        ‖cexp (n51_dV a (Complex.log W) / (-2 * π * I * x))‖ := by gcongr
    _ = _ := by field_simp

lemma n77_p9_dV_w1 (a : ℝ) : n51_dV a (Complex.log (n46_W1 a)) = n53_Va a (n53_w1 a) := rfl

/-- The kernel part on `[a₀, ½]`: `|p·T·K| ≤ A·|x|^{−1/2}·e^{−(119π/120)·Im x/|x|²}`. -/
lemma n77_p9_pTK_low {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1 / 2) {x : ℂ} (hx0 : x ≠ 0)
    (hxi : 0 < x.im) (hxr : 0 < x.re) (hx4 : ‖x‖ ≤ 1 / 4) {δ C : ℝ} (hC : 0 ≤ C)
    (hI : ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
      C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖) :
    ‖n21_p x * cexp (π * I * (2 * a - 1) / x) *
        (I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x))‖ ≤
      Real.exp (π / 12) * (1 + C) * 2 / Real.sqrt 2 / Real.sqrt ‖x‖ *
        Real.exp (-(119 * π / 120 * (x.im / ‖x‖ ^ 2))) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hb := n29_b_ne hxr
  have hbn : ‖z9_b x‖ ^ 2 = ‖x‖ := by rw [← norm_pow, n29_b_sq hxr]
  have hbn0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hbs : ‖z9_b x‖ = Real.sqrt ‖x‖ := by
    rw [← hbn, Real.sqrt_sq hbn0.le]
  set M := n54_s_M a (n46_W1 a) x
  set V := n51_dV a (Complex.log (n46_W1 a))
  have hFI : ‖n29_FI δ x (a / z9_b x)‖ ≤ (1 + C) * ‖M‖ := by
    have h1 : ‖n29_FI δ x (a / z9_b x)‖ ≤ ‖M‖ + ‖n29_FI δ x (a / z9_b x) - M‖ := by
      have := norm_add_le M (n29_FI δ x (a / z9_b x) - M)
      rwa [add_sub_cancel] at this
    have : C * ‖x‖ * ‖M‖ ≤ C * ‖M‖ := by
      have := norm_nonneg M
      have : ‖x‖ ≤ 1 := by linarith
      have : C * ‖x‖ ≤ C := by nlinarith
      nlinarith
    linarith
  have hM := n77_p9_M_le a hxr
  have hP : ‖n33_P x‖ = Real.exp (π * x.im / 3) *
      Real.exp (π * x.im / (24 * ‖x‖ ^ 2)) / (Real.sqrt 2 * ‖z9_b x‖) := by
    rw [n33_P, norm_div, norm_mul, norm_qOf, norm_qOf, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    congr 3
    · simp; ring
    · rw [one_div, Complex.inv_im, Complex.normSq_eq_norm_sq, norm_mul]
      simp
      field_simp
      ring
  have hea : ‖cexp (-(π * I * a))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have hE13 : Real.exp (π * x.im / 3) ≤ Real.exp (π / 12) := by
    have : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
    exact Real.exp_le_exp.2 (by nlinarith)
  -- the exponent
  have hVe : ‖cexp (V / (-2 * π * I * x))‖ =
      Real.exp ((x.im * V.re - x.re * V.im) / (2 * π * ‖x‖ ^ 2)) := by
    rw [Complex.norm_exp, n54_s_re_div V hx0]
  have hRk := n77_p9_Rk_lt ha0 (by linarith)
  have hVol : 0 ≤ V.im := by
    have e : V = n53_Va a (n53_w1 a) := rfl
    rw [e, n77_p9_Va_w1_im ha0 (by linarith)]
    exact (n53_vv_Vol_pos ha0 (by linarith)).le
  have hVre : V.re < π ^ 2 / 60 - π ^ 2 / 12 := by
    have : n77_p9_Rk a = V.re + π ^ 2 / 12 := rfl
    linarith
  set Y := x.im / ‖x‖ ^ 2 with hY
  have hN : 0 < ‖x‖ ^ 2 := by positivity
  have hexp : -(2 * π * (1 - a) * x.im / ‖x‖ ^ 2) + π * x.im / (24 * ‖x‖ ^ 2) +
      (x.im * V.re - x.re * V.im) / (2 * π * ‖x‖ ^ 2) ≤ -(119 * π / 120 * Y) := by
    have h1 : (x.im * V.re - x.re * V.im) / (2 * π * ‖x‖ ^ 2) ≤
        (π ^ 2 / 60 - π ^ 2 / 12) / (2 * π) * Y := by
      rw [hY, div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
      have : x.re * V.im ≥ 0 := mul_nonneg hxr.le hVol
      have : x.im * V.re ≤ x.im * (π ^ 2 / 60 - π ^ 2 / 12) :=
        mul_le_mul_of_nonneg_left hVre.le hxi.le
      have hpos : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
      nlinarith
    have h2 : π * x.im / (24 * ‖x‖ ^ 2) = π / 24 * Y := by rw [hY]; field_simp
    have h3 : 2 * π * (1 - a) * x.im / ‖x‖ ^ 2 = 2 * π * (1 - a) * Y := by
      rw [hY]; field_simp
    have h4 : (π ^ 2 / 60 - π ^ 2 / 12) / (2 * π) = -(π / 30) := by field_simp; ring
    have hY0 : 0 ≤ Y := by positivity
    rw [h2, h3]; rw [h4] at h1
    have : π * (1 - a) * Y ≥ π / 2 * Y := by
      nlinarith [mul_nonneg (mul_nonneg hpi.le (sub_nonneg.2 ha1)) hY0]
    linarith
  rw [norm_mul, n77_p9_pT_norm a hx0, norm_mul, norm_mul, norm_mul, Complex.norm_I, hea,
    one_mul, mul_one, hP]
  set E1 := Real.exp (-(2 * π * (1 - a) * x.im / ‖x‖ ^ 2))
  set E2 := Real.exp (π * x.im / (24 * ‖x‖ ^ 2))
  set E3 := ‖cexp (V / (-2 * π * I * x))‖
  have hE : E1 * E2 * E3 ≤ Real.exp (-(119 * π / 120 * Y)) := by
    rw [hVe]
    simp only [E1, E2]
    rw [← Real.exp_add, ← Real.exp_add]
    exact Real.exp_le_exp.2 hexp
  have h2 : 0 < Real.sqrt 2 := by positivity
  have hs : 0 < Real.sqrt ‖x‖ := Real.sqrt_pos.2 hn
  have hE10 : 0 ≤ E1 := (Real.exp_pos _).le
  have hE20 : 0 ≤ E2 := (Real.exp_pos _).le
  calc E1 * (Real.exp (π * x.im / 3) * E2 / (Real.sqrt 2 * ‖z9_b x‖) *
        ‖n29_FI δ x (a / z9_b x)‖)
      ≤ E1 * (Real.exp (π / 12) * E2 / (Real.sqrt 2 * ‖z9_b x‖) * ((1 + C) * (2 * E3))) := by
        gcongr
        exact hFI.trans (mul_le_mul_of_nonneg_left hM (by linarith))
    _ = Real.exp (π / 12) * (1 + C) * 2 / Real.sqrt 2 / Real.sqrt ‖x‖ * (E1 * E2 * E3) := by
        rw [hbs]; field_simp
    _ ≤ _ := by
        gcongr

/-- **v279 Theorem 313 (3) (iii)** (`p·T·K` is exponentially small): for `0 < a₀ < 1`,
`0 < ε₀ ≤ ε_max < 90°` there are `C, c, x₁ > 0` with `|p·T·K| ≤ C·e^{−c·sin ε/|x|}` for all
`a ∈ [a₀, 1]`, `ε₀ ≤ ε = arg x ≤ ε_max`, `0 < |x| ≤ x₁`, where `p·T = n21_p x·e^{πi(2a − 1)/x}` and
`K = i·P·e^{−πia}·I(a/b)`, `I = n29_FI δ x` for every `0 < δ < 90° − ε_max/2`.

Scope: as the text's proof, part (1) on `[a₀, ½]` (`n77_p9_thm313_1u`, with
`Re(V_a(w₁) + π²/12) < π²/60` and `Vol ≥ 0` in place of the stated inequality, which it implies)
and part (2) on `[½, 1]` (`n77_p9_thm313_2`); `c = π/48`.
[formalises: v279 Theorem 313 (3, iii)] -/
theorem n77_p9_thm313_3iii {a0 : ℝ} (ha0 : 0 < a0) (ha01 : a0 < 1) {ε0 εm : ℝ} (hε0 : 0 < ε0)
    (hε0m : ε0 ≤ εm) (hεm : εm < π / 2) :
    ∃ C c x₁ : ℝ, 0 < c ∧ 0 < x₁ ∧ ∀ a ∈ Icc a0 1, ∀ x : ℂ, x ≠ 0 → ε0 ≤ arg x →
      arg x ≤ εm → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
      ‖n21_p x * cexp (π * I * (2 * a - 1) / x) *
          (I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x))‖ ≤
        C * Real.exp (-(c * Real.sin (arg x) / ‖x‖)) := by
  have hpi := Real.pi_pos
  set a0' := min a0 (1 / 2) with ha0'
  have ha0'0 : 0 < a0' := lt_min ha0 (by norm_num)
  have ha0'1 : a0' ≤ 1 / 2 := min_le_right _ _
  obtain ⟨C1, x1, hx1, h1⟩ := n77_p9_thm313_1u ha0'0 ha0'1 (by norm_num) (by linarith) hεm
  set s0 := Real.sin ε0
  have hs0 : 0 < s0 := Real.sin_pos_of_pos_of_lt_pi hε0 (by linarith)
  have hs01 : s0 ≤ 1 := Real.sin_le_one _
  have hcos : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  set C1' := max C1 0
  set κ := n77_p9_kap εm
  set A2 := Real.exp (π / 12) * Real.exp ((30 * κ + 3) * π) / Real.sqrt 2
  set A1 := Real.exp (π / 12) * (1 + C1') * 2 / Real.sqrt 2
  set k1 := 119 * π / 120
  set k2 := π / 24
  refine ⟨max (A1 / s0 * (1 + 2 / k1)) (A2 / s0 * (1 + 2 / k2)), π / 48,
    min x1 (min (1 / 4) (Real.cos εm / 2)), by positivity,
    lt_min hx1 (lt_min (by norm_num) (by positivity)), fun a ha x hx0 harg0 harg1 hxx δ hδ hδ2 ↦ ?_⟩
  have hxs : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) := hxx.trans (min_le_right _ _)
  have hx14 : ‖x‖ ≤ 1 / 4 := hxs.trans (min_le_left _ _)
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hargp : 0 < arg x := lt_of_lt_of_le hε0 harg0
  have hsin : Real.sin (arg x) = x.im / ‖x‖ := Complex.sin_arg x
  have hs : s0 ≤ Real.sin (arg x) :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) harg0
  have hsx : s0 * ‖x‖ ≤ x.im := by
    rw [hsin, le_div_iff₀ hn] at hs; linarith
  have hxi : 0 < x.im := lt_of_lt_of_le (by positivity) hsx
  have hY : Real.sin (arg x) / ‖x‖ = x.im / ‖x‖ ^ 2 := by rw [hsin]; field_simp
  set Y := x.im / ‖x‖ ^ 2
  have hY0 : 0 ≤ Y := by positivity
  have hcY : -(π / 48 * Real.sin (arg x) / ‖x‖) = -(π / 48 * Y) := by
    rw [mul_div_assoc, hY]
  rw [hcY]
  have hκ := n77_p9_kap_ge εm
  have hcone := (n77_p9_sector hεm (abs_le.2 ⟨by linarith, harg1⟩) hxs).2
  have hxr := re_pos_sector hx0 hκ hcone
  rcases le_total a (1 / 2) with hah | hah
  · -- part (1)
    have hI := h1 a ⟨le_trans (min_le_left _ _) ha.1, hah⟩ x hx0 (hxx.trans (min_le_left _ _))
      hargp.le harg1 δ hδ hδ2
    have hI' : ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
        C1' * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖ :=
      hI.trans (by gcongr; exact le_max_left _ _)
    have hb := n77_p9_pTK_low (lt_of_lt_of_le ha0 ha.1) hah hx0 hxi hxr hx14
      (le_max_right _ _) hI'
    have hsq := n77_p9_inv_sqrt_norm hs0 hx0 hsx
    have hk1 : 0 < k1 := by positivity
    have hse := n77_p9_sqrt_exp hk1 hY0
    have hA1 : 0 ≤ A1 := by positivity
    refine hb.trans ?_
    calc A1 / Real.sqrt ‖x‖ * Real.exp (-(k1 * Y))
        = A1 * (1 / Real.sqrt ‖x‖) * Real.exp (-(k1 * Y)) := by ring
      _ ≤ A1 * (Real.sqrt Y / s0) * Real.exp (-(k1 * Y)) := by gcongr
      _ = A1 / s0 * (Real.sqrt Y * Real.exp (-(k1 * Y))) := by ring
      _ ≤ A1 / s0 * ((1 + 2 / k1) * Real.exp (-(k1 / 2 * Y))) := by gcongr
      _ ≤ A1 / s0 * ((1 + 2 / k1) * Real.exp (-(π / 48 * Y))) := by
          have hk12 : π / 48 ≤ k1 / 2 := by simp only [k1]; linarith
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
            (neg_le_neg (mul_le_mul_of_nonneg_right hk12 hY0))) (by positivity)) (by positivity)
      _ ≤ _ := by
          rw [← mul_assoc]; gcongr; exact le_max_left _ _
  · -- part (2)
    have hb := n77_p9_thm313_2 hεm hah ha.2 hx0 hargp harg1 hxs hδ (by linarith)
    have hpT : ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ ≤ 1 := by
      rw [n77_p9_pT_norm a hx0, Real.exp_le_one_iff]
      have : 0 ≤ 1 - a := by linarith [ha.2]
      have : 0 ≤ 2 * π * (1 - a) * x.im / ‖x‖ ^ 2 := by positivity
      linarith
    have hsq := n77_p9_inv_sqrt_im hs0 hx0 hsx
    have hxim : ‖x‖ * Real.sin (arg x) = x.im := by rw [hsin]; field_simp
    have hex : Real.exp (-((2 * a - 11 / 12) * π * Real.sin (arg x) / (2 * ‖x‖))) ≤
        Real.exp (-(k2 * Y)) := by
      apply Real.exp_le_exp.2
      have e : (2 * a - 11 / 12) * π * Real.sin (arg x) / (2 * ‖x‖) =
          (2 * a - 11 / 12) * π / 2 * Y := by
        rw [← hY]; field_simp
      rw [e]; simp only [k2]
      have : π / 24 ≤ (2 * a - 11 / 12) * π / 2 := by nlinarith
      nlinarith
    have hk2 : 0 < k2 := by positivity
    have hse := n77_p9_sqrt_exp hk2 hY0
    have hA2 : 0 ≤ A2 := by positivity
    rw [norm_mul]
    calc ‖n21_p x * cexp (π * I * (2 * a - 1) / x)‖ *
          ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)‖
        ≤ 1 * (A2 / Real.sqrt (‖x‖ * Real.sin (arg x)) *
          Real.exp (-((2 * a - 11 / 12) * π * Real.sin (arg x) / (2 * ‖x‖)))) := by
          gcongr
      _ ≤ A2 * (Real.sqrt Y / s0) * Real.exp (-(k2 * Y)) := by
          rw [one_mul, hxim, div_eq_mul_one_div A2]
          gcongr
      _ = A2 / s0 * (Real.sqrt Y * Real.exp (-(k2 * Y))) := by ring
      _ ≤ A2 / s0 * ((1 + 2 / k2) * Real.exp (-(k2 / 2 * Y))) := by gcongr
      _ = A2 / s0 * ((1 + 2 / k2) * Real.exp (-(π / 48 * Y))) := by
          congr 3; simp only [k2]; ring
      _ ≤ _ := by
          rw [← mul_assoc]; gcongr; exact le_max_right _ _

end MockTheta.N77
