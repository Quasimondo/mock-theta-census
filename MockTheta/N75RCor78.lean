module

public import MockTheta.N75C1Cor78
import Mathlib.Tactic

/-!
# v216 Corollary 78: the sign and the decimal value of `d₀`

`d₀ = P·S` (`n75_c1_d0_eq`) with `S = t₀ + t₁ + t₂ = u(A) + v(A)ω` explicit in `ℚ(A, ω)` and
`P = r·e^{iχ}`, `r > 0`, `χ = arg(1 − ω/A)/3 ∈ (−π/6, 0)`. Since `Re S > 0` and `Im S > 0`,
`Re d₀ > 0` (`n75_r_d0_re_pos`); with the closed form of `d₀²` this gives
`d₀ = 1.2379918… + 0.5061922…i` (`n75_r_d0_dec`), and Corollary 78 is complete (`n75_r_cor78`).
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N75

/-! ### `S = t₀ + t₁ + t₂` -/

lemma n75_r_StK : n75_c1_StK =
    ⟨⟨2 / 3, 1 / 3, -2 / 3, -1 / 3, 2 / 3, 0⟩, ⟨1 / 3, 2 / 3, -4 / 3, 1 / 3, 1 / 3, 0⟩⟩ := by
  decide +kernel

/-- `u(A) = (2 + A − 2A² − A³ + 2A⁴)/3`. -/
def n75_r_Su : ℝ := (2 + n75_c1_Ar - 2 * n75_c1_Ar ^ 2 - n75_c1_Ar ^ 3 + 2 * n75_c1_Ar ^ 4) / 3

/-- `v(A) = (1 + 2A − 4A² + A³ + A⁴)/3`. -/
def n75_r_Sv : ℝ := (1 + 2 * n75_c1_Ar - 4 * n75_c1_Ar ^ 2 + n75_c1_Ar ^ 3 + n75_c1_Ar ^ 4) / 3

lemma n75_r_evS : n75_c1_ev n75_c1_StK =
    ((n75_r_Su - n75_r_Sv / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 * n75_r_Sv : ℝ) : ℂ) * I := by
  rw [n75_r_StK]
  simp only [n75_c1_evK, n75_c1_evQA, n75_r_Su, n75_r_Sv]
  rw [n75_c1_om_eq]; push_cast; ring

lemma n75_r_Sv_pos : 0 < n75_r_Sv := by
  have h3 := n75_c1_Ar_cube
  have hb := n75_c1_Ar_bounds
  have hg := n75_c1_gold_bounds
  have h4 : n75_c1_Ar ^ 4 = Real.goldenRatio * n75_c1_Ar := by rw [← h3]; ring
  rw [n75_r_Sv, h3, h4]
  nlinarith [mul_pos (show (0 : ℝ) < Real.goldenRatio - 1.618 by linarith)
      (show (0 : ℝ) < n75_c1_Ar by linarith),
    mul_pos (show (0 : ℝ) < 1.18 - n75_c1_Ar by linarith)
      (show (0 : ℝ) < n75_c1_Ar - 1.17 by linarith)]

lemma n75_r_Su_gt : n75_r_Sv / 2 < n75_r_Su := by
  have h3 := n75_c1_Ar_cube
  have hb := n75_c1_Ar_bounds
  have hg := n75_c1_gold_bounds
  have h4 : n75_c1_Ar ^ 4 = Real.goldenRatio * n75_c1_Ar := by rw [← h3]; ring
  rw [n75_r_Sv, n75_r_Su, h3, h4]
  nlinarith [mul_pos (show (0 : ℝ) < Real.goldenRatio - 1.618 by linarith)
      (show (0 : ℝ) < n75_c1_Ar by linarith),
    mul_pos (show (0 : ℝ) < 1.18 - n75_c1_Ar by linarith)
      (show (0 : ℝ) < n75_c1_Ar - 1.17 by linarith)]

/-! ### `P = r·e^{iχ}` -/

/-- `χ = arg(1 − ω/A)/3`. -/
def n75_r_chi : ℝ := arg (n75_c1_Y 1) / 3

/-- The modulus `r = (1 + φ/2)^{−1/2}·e^{−L/6}·(1 − 1/A)^{−1/2}` of `P`. -/
def n75_r_rP : ℝ := (1 + Real.goldenRatio / 2) ^ (-(1 / 2) : ℝ) *
  Real.exp (-(Real.log Real.goldenRatio / 6)) * Real.exp (-(Real.log (1 - n75_c1_Ar⁻¹)) / 2)

lemma n75_r_rP_pos : 0 < n75_r_rP := by
  rw [n75_r_rP]
  have : 0 < 1 + Real.goldenRatio / 2 := by linarith [Real.goldenRatio_pos]
  positivity

lemma n75_r_Pc_eq : n75_c1_Pc = (n75_r_rP : ℂ) * cexp ((n75_r_chi : ℂ) * I) := by
  have hY0 : 0 ≤ 1 - n75_c1_Ar⁻¹ := by linarith [n75_c1_Arinv_lt]
  have hl0 : n75_c1_l 0 = ((Real.log (1 - n75_c1_Ar⁻¹) : ℝ) : ℂ) := by
    rw [n75_c1_l, n75_c1_Y0_eq, ofReal_log hY0]
  have hl : (n75_c1_l 1 - n75_c1_l 2) / 6 = (n75_r_chi : ℂ) * I := by
    rw [n75_c1_l2, Complex.sub_conj, log_im, n75_r_chi]; push_cast; ring
  have hM : n75_c1_M = (((1 + Real.goldenRatio / 2) ^ (-(1 / 2) : ℝ) : ℝ) : ℂ) := by
    rw [n75_c1_M, ofReal_cpow (by linarith [Real.goldenRatio_pos])]; push_cast; ring_nf
  rw [n75_c1_Pc, n75_c1_E0, exp_add, hl, hl0, hM, n75_r_rP]
  push_cast
  ring

lemma n75_r_chi_bounds : -(π / 6) < n75_r_chi ∧ n75_r_chi < 0 := by
  rw [n75_r_chi]
  constructor
  · linarith [n75_c1_arg1_gt]
  · linarith [n75_c1_arg1_neg]

/-! ### The sign and the decimal value -/

lemma n75_r_d0_eq : n75_c1_d78 0 = (n75_r_rP : ℂ) * (cexp ((n75_r_chi : ℂ) * I) *
    (((n75_r_Su - n75_r_Sv / 2 : ℝ) : ℂ) + ((Real.sqrt 3 / 2 * n75_r_Sv : ℝ) : ℂ) * I)) := by
  rw [n75_c1_d0_eq, n75_r_Pc_eq, n75_r_evS]; ring

/-- `Re d₀ > 0`: this fixes the sign of `d₀ = ±√(d₀²)`. -/
theorem n75_r_d0_re_pos : 0 < (n75_c1_d78 0).re := by
  rw [n75_r_d0_eq, re_ofReal_mul]
  refine mul_pos n75_r_rP_pos ?_
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  simp only [mul_re, add_re, ofReal_re, ofReal_im, mul_im, I_re, I_im, add_im]
  obtain ⟨h1, h2⟩ := n75_r_chi_bounds
  have hcos : 0 < Real.cos n75_r_chi := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by
    linarith [Real.pi_pos]⟩
  have hsin : Real.sin n75_r_chi < 0 :=
    Real.sin_neg_of_neg_of_neg_pi_lt h2 (by linarith [Real.pi_pos])
  have h3 : 0 < Real.sqrt 3 := Real.sqrt_pos.2 (by norm_num)
  have hv := n75_r_Sv_pos
  have hu := n75_r_Su_gt
  nlinarith [mul_pos hcos (show 0 < n75_r_Su - n75_r_Sv / 2 by linarith),
    mul_pos (mul_pos h3 hv) (neg_pos.2 hsin)]

/-- The real numbers behind the closed form of `d₀²`: `x² − y² = a`, `2xy = b`, `x > 0` with
`a = 3/2 − √5/10`, `b = √3/2 + √15/10` give `x = 1.2379918…`, `y = 0.5061922…`. -/
lemma n75_r_dec_aux {x y : ℝ} (hx : 0 < x)
    (h1 : x ^ 2 - y ^ 2 = 3 / 2 - Real.sqrt 5 / 10)
    (h2 : 2 * x * y = Real.sqrt 3 / 2 + Real.sqrt 15 / 10) :
    1.23799175 < x ∧ x < 1.23799185 ∧ 0.50619215 < y ∧ y < 0.50619225 := by
  have s5a : (2.236067977 : ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s5b : Real.sqrt 5 < 2.236067978 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s3a : (1.7320508075 : ℝ) < Real.sqrt 3 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s3b : Real.sqrt 3 < 1.7320508076 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  have s15a : (3.8729833462 : ℝ) < Real.sqrt 15 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have s15b : Real.sqrt 15 < 3.8729833463 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  set a := 3 / 2 - Real.sqrt 5 / 10 with ha
  set b := Real.sqrt 3 / 2 + Real.sqrt 15 / 10 with hb
  have ha1 : 1.2763932022 < a := by rw [ha]; linarith
  have ha2 : a < 1.2763932023 := by rw [ha]; linarith
  have hb1 : 1.25332373835 < b := by rw [hb]; linarith
  have hb2 : b < 1.25332373845 := by rw [hb]; linarith
  set s := x ^ 2 with hs
  have hy2 : y ^ 2 = s - a := by linarith
  have hq : 4 * s ^ 2 - 4 * a * s - b ^ 2 = 0 := by
    have : (2 * x * y) ^ 2 = b ^ 2 := by rw [h2]
    have e : (2 * x * y) ^ 2 = 4 * s * y ^ 2 := by rw [hs]; ring
    rw [e, hy2] at this; linarith
  have hsa : a ≤ s := by nlinarith [sq_nonneg y]
  have hb0 : 0 < b := by linarith
  have hs1 : 1.532623792 < s := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (show (0 : ℝ) ≤ 4 * (1.532623792 + s) - 4 * a by
      linarith), mul_pos (sub_pos.2 ha1) (show (0 : ℝ) < 1.532623792 by norm_num),
      mul_pos (sub_pos.2 hb1) (show (0 : ℝ) < b + 1.25332373835 by linarith)]
  have hs2 : s < 1.5326237922 := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonneg (sub_nonneg.2 hc) (show (0 : ℝ) ≤ 4 * (1.5326237922 + s) - 4 * a by
      linarith), mul_pos (sub_pos.2 ha2) (show (0 : ℝ) < 1.5326237922 by norm_num),
      mul_pos (sub_pos.2 hb2) (show (0 : ℝ) < b + 1.25332373845 by linarith)]
  have hy : 0 < y := by
    by_contra hc; push Not at hc
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hx.le hc]
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_contra hc; push Not at hc
    nlinarith [mul_le_mul hc hc hx.le (by norm_num : (0 : ℝ) ≤ 1.23799175)]
  · by_contra hc; push Not at hc
    nlinarith [mul_le_mul hc hc (by norm_num : (0 : ℝ) ≤ 1.23799185) (by linarith)]
  · by_contra hc; push Not at hc
    nlinarith [mul_le_mul hc hc hy.le (by norm_num : (0 : ℝ) ≤ 0.50619215)]
  · by_contra hc; push Not at hc
    nlinarith [mul_le_mul hc hc (by norm_num : (0 : ℝ) ≤ 0.50619225) (by linarith)]

/-- `d₀ = 1.2379918 + 0.5061922i` to the seven digits printed: `|Re d₀ − 1.2379918| < 5·10⁻⁸`,
`|Im d₀ − 0.5061922| < 5·10⁻⁸`. -/
theorem n75_r_d0_dec : |(n75_c1_d78 0).re - 1.2379918| < 5e-8 ∧
    |(n75_c1_d78 0).im - 0.5061922| < 5e-8 := by
  have hsq := n75_c1_cor78.1
  have h1 := congrArg re hsq
  have h2 := congrArg im hsq
  simp only [pow_two, mul_re, mul_im, add_re, add_im, sub_re, sub_im, div_re, div_im, ofReal_re,
    ofReal_im, I_re, I_im] at h1 h2
  norm_num at h1 h2
  obtain ⟨a1, a2, a3, a4⟩ := n75_r_dec_aux n75_r_d0_re_pos (x := (n75_c1_d78 0).re)
    (y := (n75_c1_d78 0).im) (by nlinarith) (by nlinarith)
  constructor <;> rw [abs_lt] <;> constructor <;> norm_num <;> linarith

/-- **Corollary 78** (v216): the constants at the order 3:
`d₀² = 3/2 − √5/10 + i(√3/2 + √15/10)`, `d₁/d₀ = −11√5/40 − i√3/20`,
`d₂/d₀ = 4089/3200 + 17i√15/160`, and `d₀ = 1.2379918 + 0.5061922i`.

Scope: `d_j` as in `n75_c1_cor78` (`n75_c1_d78`, v216 §5 with the recipe `(R₃)` and principal
powers); the decimal value is proved as `Re d₀ > 0` with both parts within `5·10⁻⁸` of the
printed digits. The identification `d₀` = the `d₀` of Theorem 228 is `n75_r_d0_T228`.
[formalises: v216 Corollary 78] -/
theorem n75_r_cor78 :
    (n75_c1_d78 0 ^ 2 = 3 / 2 - ((Real.sqrt 5 : ℝ) : ℂ) / 10 +
      I * (((Real.sqrt 3 : ℝ) : ℂ) / 2 + ((Real.sqrt 15 : ℝ) : ℂ) / 10) ∧
    n75_c1_d78 1 / n75_c1_d78 0 =
      -11 * ((Real.sqrt 5 : ℝ) : ℂ) / 40 - I * ((Real.sqrt 3 : ℝ) : ℂ) / 20 ∧
    n75_c1_d78 2 / n75_c1_d78 0 = 4089 / 3200 + 17 * I * ((Real.sqrt 15 : ℝ) : ℂ) / 160) ∧
    0 < (n75_c1_d78 0).re ∧ |(n75_c1_d78 0).re - 1.2379918| < 5e-8 ∧
    |(n75_c1_d78 0).im - 0.5061922| < 5e-8 :=
  ⟨n75_c1_cor78, n75_r_d0_re_pos, n75_r_d0_dec⟩

end MockTheta.N75
