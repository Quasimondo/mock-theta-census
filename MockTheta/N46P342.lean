module

public import Mathlib
import Mathlib.Tactic

/-!
# v252 Lemma P342 (1a), (1b): the saddle `W(a)`

For real `a` put `z(a) = −(1 + 4e^{−2πia})` and `W(a) = (−1 + i·z(a)^{1/2})/2` (principal square
root), so `(1 + 2W)² = 1 + 4e^{−2πia}` and `W² + W = e^{−2πia}`. For `0 < a < 1`, `z(a)` lies
off `(−∞, 0]`, so `Im W(a) > 0`: `W(a)` is the root of v252 with positive imaginary part, and it is
the only such root (`n46_W_unique`). `r₀ = log|W|`, `η₀ = arg W`, `W₁ = −1 − W`,
`r₁ = log|W₁|`, `η₁ = arg W₁`, `w₀ = Log W`, `w₁ = Log W₁`.

* (1a) `n46_lemmaP342_1a`: `W(1 − a) = −1 − conj W(a)`, `|W(1 − a)| = |W(a)|⁻¹`,
  `r₀(1 − a) = −r₀(a)`, `w₁(a) = conj w₀(1 − a)`, `r₁(a) = −r₀(a)`, `η₁(a) = −η₀(1 − a)`;
* (1b) `n46_lemmaP342_1b`: `√3 ≤ |1 + 2W| ≤ √5`, `r₀′ = −2π·Im W/|1 + 2W|² < 0`,
  `η₀′ = −2π(3/2·|W|⁻² + ½|W|² − ½)/|1 + 2W|² < 0`, so `r₀`, `η₀` decrease strictly on `(0, 1)`;
  `r₀ → log φ`, `η₀ → π` as `a → 0⁺`, `r₀ → −log φ`, `η₀ → 0` as `a → 1⁻`, `r₀(½) = 0`,
  `η₀(½) = 2π/3`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N46

/-- `z(a) = −(1 + 4e^{−2πia})`. -/
def n46_z (a : ℝ) : ℂ := -(1 + 4 * cexp (-(2 * π * a * I)))

/-- `W(a) = (−1 + i·z(a)^{1/2})/2`. -/
def n46_W (a : ℝ) : ℂ := (-1 + I * n46_z a ^ (2⁻¹ : ℂ)) / 2

/-- `r₀ = log|W|`. -/
def n46_r0 (a : ℝ) : ℝ := Real.log ‖n46_W a‖

/-- `η₀ = arg W`. -/
def n46_eta0 (a : ℝ) : ℝ := (n46_W a).arg

/-- `W₁ = −1 − W`. -/
def n46_W1 (a : ℝ) : ℂ := -1 - n46_W a

lemma n46_e_re (a : ℝ) : (cexp (-(2 * π * a * I))).re = Real.cos (2 * π * a) := by
  rw [show -(2 * (π : ℂ) * a * I) = ((-(2 * π * a)) : ℝ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_re, Real.cos_neg]

lemma n46_e_im (a : ℝ) : (cexp (-(2 * π * a * I))).im = -Real.sin (2 * π * a) := by
  rw [show -(2 * (π : ℂ) * a * I) = ((-(2 * π * a)) : ℝ) * I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

lemma n46_norm_e (a : ℝ) : ‖cexp (-(2 * π * a * I))‖ = 1 := by
  rw [show -(2 * (π : ℂ) * a * I) = ((-(2 * π * a)) : ℝ) * I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

lemma n46_one_add_two_W_sq (a : ℝ) : (1 + 2 * n46_W a) ^ 2 = 1 + 4 * cexp (-(2 * π * a * I)) := by
  have hs : (n46_z a ^ (2⁻¹ : ℂ)) ^ 2 = n46_z a := Complex.cpow_ofNat_inv_pow _ 2
  have hz : n46_z a = -(1 + 4 * cexp (-(2 * π * a * I))) := rfl
  rw [n46_W]
  linear_combination (-1 : ℂ) * hs + (n46_z a ^ (2⁻¹ : ℂ)) ^ 2 * Complex.I_sq - hz

/-- `W² + W = e^{−2πia}`. -/
theorem n46_W_eq (a : ℝ) : n46_W a ^ 2 + n46_W a = cexp (-(2 * π * a * I)) := by
  have h := n46_one_add_two_W_sq a
  linear_combination h / 4

lemma n46_z_re (a : ℝ) : (n46_z a).re = -1 - 4 * Real.cos (2 * π * a) := by
  simp only [n46_z, Complex.neg_re, Complex.add_re, Complex.one_re, Complex.mul_re, n46_e_re,
    n46_e_im]
  norm_num; ring

lemma n46_z_im (a : ℝ) : (n46_z a).im = 4 * Real.sin (2 * π * a) := by
  simp only [n46_z, Complex.neg_im, Complex.add_im, Complex.one_im, Complex.mul_im, n46_e_re,
    n46_e_im]
  norm_num

lemma n46_sin_ne {a : ℝ} (h0 : 0 < a) (h1 : a < 1) (h2 : a ≠ 1 / 2) :
    Real.sin (2 * π * a) ≠ 0 := by
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne h2 with h | h
  · exact (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith)).ne'
  · have : Real.sin (2 * π * a - 2 * π) < 0 :=
      Real.sin_neg_of_neg_of_neg_pi_lt (by nlinarith) (by nlinarith)
    rw [Real.sin_sub_two_pi] at this
    exact this.ne

lemma n46_z_slit {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n46_z a ∈ slitPlane := by
  rw [mem_slitPlane_iff]
  by_cases h2 : a = 1 / 2
  · left; rw [n46_z_re, h2, show 2 * π * (1 / 2) = π by ring, Real.cos_pi]; norm_num
  · right; rw [n46_z_im]; exact mul_ne_zero (by norm_num) (n46_sin_ne h0 h1 h2)

lemma n46_norm_add_re_pos {z : ℂ} (hz : z ∈ slitPlane) : 0 < ‖z‖ + z.re := by
  rcases mem_slitPlane_iff.1 hz with h | h
  · linarith [norm_nonneg z]
  · have := Complex.abs_re_lt_norm.2 h
    have := neg_abs_le z.re
    linarith

/-- `Im W(a) > 0` for `0 < a < 1`. -/
theorem n46_W_im_pos {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 0 < (n46_W a).im := by
  have h := n46_norm_add_re_pos (n46_z_slit h0 h1)
  have : (n46_W a).im = (n46_z a ^ (2⁻¹ : ℂ)).re / 2 := by
    simp [n46_W]
  rw [this, Complex.cpow_inv_two_re]
  have : 0 < √((‖n46_z a‖ + (n46_z a).re) / 2) := Real.sqrt_pos.2 (by linarith)
  linarith

/-- The root with positive imaginary part is unique. -/
theorem n46_W_unique {a : ℝ} (h0 : 0 < a) (h1 : a < 1) {V : ℂ}
    (hV : V ^ 2 + V = cexp (-(2 * π * a * I))) (hVi : 0 < V.im) : V = n46_W a := by
  have hW := n46_W_eq a
  have hfac : (V - n46_W a) * (V + n46_W a + 1) = 0 := by linear_combination hV - hW
  rcases mul_eq_zero.1 hfac with h | h
  · exact sub_eq_zero.1 h
  · have : (V + n46_W a + 1).im = 0 := by rw [h]; simp
    simp only [Complex.add_im, Complex.one_im, add_zero] at this
    linarith [n46_W_im_pos h0 h1]

lemma n46_norm_W_mul (a : ℝ) : ‖n46_W a‖ * ‖1 + n46_W a‖ = 1 := by
  rw [← norm_mul, show n46_W a * (1 + n46_W a) = n46_W a ^ 2 + n46_W a by ring, n46_W_eq,
    n46_norm_e]

lemma n46_W_ne {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n46_W a ≠ 0 := by
  intro h; have := n46_W_im_pos h0 h1; rw [h] at this; simp at this

/-- **v252 Lemma P342 (1a)**, without the volume. For `0 < a < 1`: `W(1 − a) = −1 − conj W(a)`
`= conj W₁(a)`, `|W(1 − a)| = |W(a)|⁻¹`, `r₀(1 − a) = −r₀(a)`, `w₁(a) = conj w₀(1 − a)`,
`r₁(a) = −r₀(a)`, `η₁(a) = −η₀(1 − a)`.

[formalises: v252 Lemma P342 (1a, without the volume)]

Scope: `W = n46_W`, `w₀ = Log W`, `w₁ = Log W₁`, `r₁ = log|W₁|`, `η₁ = arg W₁`. The volume
`Vol = |D(−W)|` (Bloch–Wigner) is not defined here, so `Vol(1 − a) = Vol(a)` is not formalised. -/
theorem n46_lemmaP342_1a {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n46_W (1 - a) = -1 - conj (n46_W a) ∧ n46_W (1 - a) = conj (n46_W1 a) ∧
    ‖n46_W (1 - a)‖ = ‖n46_W a‖⁻¹ ∧ n46_r0 (1 - a) = -n46_r0 a ∧
    Complex.log (n46_W1 a) = conj (Complex.log (n46_W (1 - a))) ∧
    Real.log ‖n46_W1 a‖ = -n46_r0 a ∧ (n46_W1 a).arg = -n46_eta0 (1 - a) := by
  have h0' : 0 < 1 - a := by linarith
  have h1' : 1 - a < 1 := by linarith
  have hA : n46_W (1 - a) = -1 - conj (n46_W a) := by
    symm
    refine n46_W_unique h0' h1' ?_ (by simpa using n46_W_im_pos h0 h1)
    have hc : conj (n46_W a ^ 2 + n46_W a) = conj (cexp (-(2 * π * a * I))) := by rw [n46_W_eq]
    rw [map_add, map_pow, ← Complex.exp_conj] at hc
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat] at hc
    have he : cexp (-(2 * π * ((1 - a : ℝ) : ℂ) * I)) = cexp (-(2 * π * a * -I)) := by
      rw [show -(2 * π * ((1 - a : ℝ) : ℂ) * I) = -(2 * π * a * -I) + (-1 : ℤ) * (2 * π * I) by
        push_cast; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [he, ← hc]; ring
  have hB : n46_W (1 - a) = conj (n46_W1 a) := by
    rw [hA, n46_W1]; simp
  have hn : ‖n46_W (1 - a)‖ = ‖n46_W a‖⁻¹ := by
    have := n46_norm_W_mul a
    rw [hA, show -1 - conj (n46_W a) = -conj (1 + n46_W a) by simp; ring, norm_neg,
      Complex.norm_conj]
    have hW : ‖n46_W a‖ ≠ 0 := norm_ne_zero_iff.2 (n46_W_ne h0 h1)
    field_simp; linarith
  have hr : n46_r0 (1 - a) = -n46_r0 a := by rw [n46_r0, n46_r0, hn, Real.log_inv]
  have hW1 : n46_W1 a = conj (n46_W (1 - a)) := by rw [hB]; simp
  have harg : (n46_W (1 - a)).arg ≠ π := by
    intro h
    have := n46_W_im_pos h0' h1'
    have h2 : (n46_W (1 - a)).arg < π := by
      rw [Complex.arg_lt_pi_iff]; right; exact this.ne'
    linarith
  refine ⟨hA, hB, hn, hr, ?_, ?_, ?_⟩
  · rw [hW1, Complex.log_conj _ harg]
  · rw [hW1, Complex.norm_conj, ← n46_r0, hr]
  · rw [hW1, Complex.arg_conj]; simp [harg, n46_eta0]

/-! ### (1b): the bounds and the derivatives -/

lemma n46_norm_one_add_two_W (a : ℝ) :
    √3 ≤ ‖1 + 2 * n46_W a‖ ∧ ‖1 + 2 * n46_W a‖ ≤ √5 := by
  have hsq : ‖1 + 2 * n46_W a‖ ^ 2 = ‖1 + 4 * cexp (-(2 * π * a * I))‖ := by
    rw [← norm_pow, n46_one_add_two_W_sq]
  have h1 : 3 ≤ ‖1 + 4 * cexp (-(2 * π * a * I))‖ := by
    have := norm_sub_norm_le (4 * cexp (-(2 * π * a * I))) (-1)
    rw [norm_mul, n46_norm_e, sub_neg_eq_add, add_comm, norm_neg, norm_one] at this
    norm_num at this; linarith
  have h2 : ‖1 + 4 * cexp (-(2 * π * a * I))‖ ≤ 5 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, n46_norm_e]; norm_num
  have hn := norm_nonneg (1 + 2 * n46_W a)
  constructor
  · rw [← Real.sqrt_sq hn]; exact Real.sqrt_le_sqrt (by linarith)
  · rw [← Real.sqrt_sq hn]; exact Real.sqrt_le_sqrt (by linarith)

lemma n46_one_add_two_W_ne (a : ℝ) : 1 + 2 * n46_W a ≠ 0 := by
  intro h
  have := (n46_norm_one_add_two_W a).1
  rw [h, norm_zero] at this
  have : 0 < √3 := Real.sqrt_pos.2 (by norm_num)
  linarith

/-- The complex form of `W`. -/
def n46_Wc (u : ℂ) : ℂ := (-1 + I * (-(1 + 4 * cexp (-(2 * π * u * I)))) ^ (2⁻¹ : ℂ)) / 2

lemma n46_hasDerivAt_e (a : ℝ) :
    HasDerivAt (fun t : ℝ ↦ cexp (-(2 * π * t * I)))
      (-(2 * π * I) * cexp (-(2 * π * a * I))) a := by
  have h : HasDerivAt (fun u : ℂ ↦ cexp (-(2 * π * u * I)))
      (cexp (-(2 * π * a * I)) * (-(2 * π * I))) (a : ℂ) := by
    have := ((hasDerivAt_id (a : ℂ)).const_mul (-(2 * π * I))).cexp
    convert this using 1
    · funext u; simp only [id]; ring_nf
    · simp only [id]; ring_nf
  convert h.comp_ofReal using 1; ring

/-- `W′ = −2πi·e^{−2πia}/(1 + 2W)` for `0 < a < 1`. -/
theorem n46_hasDerivAt_W {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt n46_W (-(2 * π * I) * cexp (-(2 * π * a * I)) / (1 + 2 * n46_W a)) a := by
  have hz : (-(1 + 4 * cexp (-(2 * π * (a : ℂ) * I)))) ∈ slitPlane := n46_z_slit h0 h1
  have hzd : HasDerivAt (fun u : ℂ ↦ -(1 + 4 * cexp (-(2 * π * u * I))))
      (-(4 * (cexp (-(2 * π * a * I)) * (-(2 * π * I))))) (a : ℂ) := by
    have := (((hasDerivAt_id (a : ℂ)).const_mul (-(2 * π * I))).cexp.const_mul 4).const_add 1
    have := this.fun_neg
    convert this using 1
    · funext u; simp only [id]; ring_nf
    · simp only [id]; ring_nf
  have hW := (((hzd.cpow_const (c := 2⁻¹) hz).const_mul I).const_add (-1)).div_const 2
  have hWr : HasDerivAt n46_W _ a := hW.comp_ofReal
  -- identify the derivative through `W² + W = e`
  set D := (I * (2⁻¹ * (-(1 + 4 * cexp (-(2 * π * (a : ℂ) * I)))) ^ (2⁻¹ - 1 : ℂ) *
    -(4 * (cexp (-(2 * π * a * I)) * (-(2 * π * I)))))) / 2
  have hsq : HasDerivAt (fun t ↦ n46_W t ^ 2 + n46_W t) (2 * n46_W a * D + D) a := by
    have := (hWr.pow 2).add hWr
    convert this using 1; simp
  have he : HasDerivAt (fun t ↦ n46_W t ^ 2 + n46_W t)
      (-(2 * π * I) * cexp (-(2 * π * a * I))) a := by
    convert n46_hasDerivAt_e a using 1; funext t; exact n46_W_eq t
  have hu := hsq.unique he
  have hne := n46_one_add_two_W_ne a
  have hD : D = -(2 * π * I) * cexp (-(2 * π * a * I)) / (1 + 2 * n46_W a) := by
    rw [eq_div_iff hne]; linear_combination hu
  rw [← hD]
  exact hWr

lemma n46_hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).re) f'.re x := by
  convert (Complex.reCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

lemma n46_hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (h : HasDerivAt f f' x) :
    HasDerivAt (fun t ↦ (f t).im) f'.im x := by
  convert (Complex.imCLM.hasFDerivAt).comp_hasDerivAt x h using 1 <;> rfl

lemma n46_W_slit {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : n46_W a ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr (n46_W_im_pos h0 h1).ne')

/-- `d/da Log W = −2πi(1 + W)/(1 + 2W)`. -/
lemma n46_hasDerivAt_logW {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt (fun t ↦ Complex.log (n46_W t))
      (-(2 * π * I) * (1 + n46_W a) / (1 + 2 * n46_W a)) a := by
  convert (n46_hasDerivAt_W h0 h1).clog_real (n46_W_slit h0 h1) using 1
  have hW := n46_W_ne h0 h1
  have hne := n46_one_add_two_W_ne a
  rw [← n46_W_eq]; field_simp; ring

lemma n46_normSq_one_add_two_W (a : ℝ) :
    ‖1 + 2 * n46_W a‖ ^ 2 = (1 + 2 * (n46_W a).re) ^ 2 + 4 * (n46_W a).im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring

/-- `r₀′ = −2π·Im W/|1 + 2W|²`. -/
theorem n46_hasDerivAt_r0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt n46_r0 (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2) a := by
  have h := n46_hasDerivAt_re (n46_hasDerivAt_logW h0 h1)
  simp only [Complex.log_re] at h
  convert h using 1
  · rfl
  have hne := n46_one_add_two_W_ne a
  have hN : (1 + 2 * (n46_W a).re) ^ 2 + 4 * (n46_W a).im ^ 2 ≠ 0 := by
    rw [← n46_normSq_one_add_two_W]; positivity
  rw [n46_normSq_one_add_two_W, Complex.div_re]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

/-- `η₀′ = −2π(3/2·|W|⁻² + ½|W|² − ½)/|1 + 2W|²`. -/
theorem n46_hasDerivAt_eta0 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    HasDerivAt n46_eta0 (-(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
      ‖1 + 2 * n46_W a‖ ^ 2) a := by
  have h := n46_hasDerivAt_im (n46_hasDerivAt_logW h0 h1)
  simp only [Complex.log_im] at h
  convert h using 1
  · rfl
  have hne := n46_one_add_two_W_ne a
  have hN : (1 + 2 * (n46_W a).re) ^ 2 + 4 * (n46_W a).im ^ 2 ≠ 0 := by
    rw [← n46_normSq_one_add_two_W]; positivity
  -- `|W|⁻² = |1 + W|²`
  have hinv : ‖n46_W a‖⁻¹ ^ 2 = (1 + (n46_W a).re) ^ 2 + (n46_W a).im ^ 2 := by
    have hm := n46_norm_W_mul a
    have : ‖n46_W a‖⁻¹ = ‖1 + n46_W a‖ := by
      exact inv_eq_of_mul_eq_one_right hm
    rw [this, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp; ring
  have hW2 : ‖n46_W a‖ ^ 2 = (n46_W a).re ^ 2 + (n46_W a).im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  rw [hinv, hW2, n46_normSq_one_add_two_W, Complex.div_im]
  simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im, Complex.add_re,
    Complex.add_im, Complex.neg_re, Complex.neg_im, Complex.one_re, Complex.one_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat]
  field_simp
  ring

lemma n46_r0_deriv_neg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    -(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2 < 0 := by
  have := n46_W_im_pos h0 h1
  have : 0 < ‖1 + 2 * n46_W a‖ ^ 2 := by
    have := n46_one_add_two_W_ne a; positivity
  have : 0 < 2 * π * (n46_W a).im := by positivity
  exact div_neg_of_neg_of_pos (by linarith) (by assumption)

lemma n46_eta0_deriv_neg {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    -(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
      ‖1 + 2 * n46_W a‖ ^ 2 < 0 := by
  have hN : 0 < ‖1 + 2 * n46_W a‖ ^ 2 := by
    have := n46_one_add_two_W_ne a; positivity
  have ht : 0 < ‖n46_W a‖ := norm_pos_iff.2 (n46_W_ne h0 h1)
  have hpos : 0 < 3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2 := by
    set t := ‖n46_W a‖
    have : 3 / 2 * t⁻¹ ^ 2 + t ^ 2 / 2 - 1 / 2 = (3 + t ^ 4 - t ^ 2) / (2 * t ^ 2) := by
      field_simp
    rw [this]
    apply div_pos _ (by positivity)
    nlinarith [sq_nonneg (t ^ 2 - 1 / 2)]
  exact div_neg_of_neg_of_pos (by nlinarith [Real.pi_pos]) hN

/-! ### (1b): monotonicity, end values, the value at `½` -/

lemma n46_strictAntiOn {f : ℝ → ℝ} {f' : ℝ → ℝ}
    (hd : ∀ a, 0 < a → a < 1 → HasDerivAt f (f' a) a) (hn : ∀ a, 0 < a → a < 1 → f' a < 0) :
    StrictAntiOn f (Ioo 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun a ha ↦ (hd a ha.1 ha.2).continuousAt.continuousWithinAt) ?_
  intro a ha
  rw [interior_Ioo] at ha
  rw [(hd a ha.1 ha.2).deriv]; exact hn a ha.1 ha.2

/-- The principal square root on `Im z ≥ 0`, written with real square roots. -/
def n46_F (z : ℂ) : ℂ := (√((‖z‖ + z.re) / 2) : ℂ) + (√((‖z‖ - z.re) / 2) : ℂ) * I

lemma n46_cpow_eq_F {z : ℂ} (hz : 0 ≤ z.im) : z ^ (2⁻¹ : ℂ) = n46_F z := by
  apply Complex.ext
  · rw [Complex.cpow_inv_two_re]; simp [n46_F]
  · rw [Complex.cpow_inv_two_im_eq_sqrt hz]; simp [n46_F]

lemma n46_continuous_F : Continuous n46_F := by unfold n46_F; fun_prop

lemma n46_continuous_z : Continuous n46_z := by unfold n46_z; fun_prop

lemma n46_z_zero : n46_z 0 = -5 := by simp [n46_z]; norm_num

lemma n46_F_neg_five : n46_F (-5) = (√5 : ℂ) * I := by
  simp only [n46_F, norm_neg, Complex.neg_re]
  norm_num

lemma n46_W_tendsto_zero :
    Tendsto n46_W (𝓝[>] 0) (𝓝 ((-1 - √5) / 2 : ℝ)) := by
  set G : ℝ → ℂ := fun a ↦ (-1 + I * n46_F (n46_z a)) / 2
  have hG : Continuous G := by
    have := n46_continuous_F.comp n46_continuous_z; simp only [G]; fun_prop
  have hG0 : G 0 = (((-1 - √5) / 2 : ℝ) : ℂ) := by
    simp only [G, n46_z_zero, n46_F_neg_five]; push_cast
    rw [show I * ((√5 : ℂ) * I) = (√5 : ℂ) * I ^ 2 by ring, Complex.I_sq]; ring
  have h := (hG.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  rw [hG0] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 2 by norm_num)] with a ha
  have hpi := Real.pi_pos
  have him : 0 ≤ (n46_z a).im := by
    rw [n46_z_im]
    have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * a) (by nlinarith [ha.1])
      (by nlinarith [ha.2])
    linarith
  simp only [G, n46_W, n46_cpow_eq_F him]

lemma n46_W_one_sub {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n46_W a = -1 - conj (n46_W (1 - a)) := by
  have := (n46_lemmaP342_1a (a := 1 - a) (by linarith) (by linarith)).1
  rwa [sub_sub_cancel] at this

lemma n46_W_tendsto_one :
    Tendsto n46_W (𝓝[<] 1) (𝓝 ((√5 - 1) / 2 : ℝ)) := by
  have h1 : Tendsto (fun a : ℝ ↦ 1 - a) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have : Tendsto (fun a : ℝ ↦ 1 - a) (𝓝 1) (𝓝 (1 - 1)) := tendsto_const_nhds.sub tendsto_id
      rw [sub_self] at this; exact this.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      simp only [mem_Ioi, sub_pos]; exact ha
  have h2 := n46_W_tendsto_zero.comp h1
  have h3 : Tendsto (fun a ↦ -1 - conj (n46_W (1 - a))) (𝓝[<] 1)
      (𝓝 (-1 - conj ((((-1 - √5) / 2 : ℝ)) : ℂ))) :=
    tendsto_const_nhds.sub ((Complex.continuous_conj.tendsto _).comp h2)
  rw [Complex.conj_ofReal] at h3
  have he : (-1 - (((-1 - √5) / 2 : ℝ) : ℂ)) = (((√5 - 1) / 2 : ℝ) : ℂ) := by push_cast; ring
  rw [he] at h3
  refine h3.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with a ha
  exact (n46_W_one_sub ha.1 ha.2).symm

lemma n46_sqrt5 : (2.236 : ℝ) < √5 ∧ √5 < 2.237 := by
  constructor
  · rw [Real.lt_sqrt (by norm_num)]; norm_num
  · rw [Real.sqrt_lt' (by norm_num)]; norm_num

lemma n46_log_phi : Real.log ((√5 - 1) / 2) = -Real.log ((1 + √5) / 2) := by
  have h5 : √5 * √5 = 5 := Real.mul_self_sqrt (by norm_num)
  rw [← Real.log_inv]; congr 1
  have : (1 + √5) / 2 ≠ 0 := by positivity
  field_simp; nlinarith

/-- **v252 Lemma P342 (1b).** For `0 < a < 1`: `√3 ≤ |1 + 2W(a)| ≤ √5`,
`r₀′(a) = −2π·Im W/|1 + 2W|² < 0`, `η₀′(a) = −2π(3/2·|W|⁻² + ½|W|² − ½)/|1 + 2W|² < 0`; `r₀`
and `η₀` decrease strictly on `(0, 1)`, `r₀` from `log φ` (`a → 0⁺`) to `−log φ` (`a → 1⁻`) with
`r₀(½) = 0`, `η₀` from `π` to `0` with `η₀(½) = 2π/3`.

[formalises: v252 Lemma P342 (1b)]

Scope: `W = n46_W`, `r₀ = n46_r0 = log|W|`, `η₀ = n46_eta0 = arg W`, `φ = (1 + √5)/2`; the end
values are the one-sided limits. -/
theorem n46_lemmaP342_1b :
    (∀ a : ℝ, √3 ≤ ‖1 + 2 * n46_W a‖ ∧ ‖1 + 2 * n46_W a‖ ≤ √5) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      HasDerivAt n46_r0 (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2) a ∧
      -(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2 < 0 ∧
      HasDerivAt n46_eta0 (-(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
        ‖1 + 2 * n46_W a‖ ^ 2) a ∧
      -(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
        ‖1 + 2 * n46_W a‖ ^ 2 < 0) ∧
    StrictAntiOn n46_r0 (Ioo 0 1) ∧ StrictAntiOn n46_eta0 (Ioo 0 1) ∧
    Tendsto n46_r0 (𝓝[>] 0) (𝓝 (Real.log ((1 + √5) / 2))) ∧
    Tendsto n46_r0 (𝓝[<] 1) (𝓝 (-Real.log ((1 + √5) / 2))) ∧
    Tendsto n46_eta0 (𝓝[>] 0) (𝓝 π) ∧ Tendsto n46_eta0 (𝓝[<] 1) (𝓝 0) ∧
    n46_r0 (1 / 2) = 0 ∧ n46_eta0 (1 / 2) = 2 * π / 3 := by
  obtain ⟨h51, h52⟩ := n46_sqrt5
  -- the value at `½`
  have hW12 : n46_W (1 / 2) = ((-1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * I := by
    have hz : n46_z (1 / 2) = ((3 : ℝ) : ℂ) := by
      rw [n46_z, show -(2 * (π : ℂ) * ((1 / 2 : ℝ) : ℂ) * I) = -(π * I) by push_cast; ring,
        Complex.exp_neg, Complex.exp_pi_mul_I]
      push_cast; norm_num
    have h3 : ((3 : ℝ) : ℂ) ^ (2⁻¹ : ℂ) = ((√3 : ℝ) : ℂ) := by
      rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
    rw [n46_W, hz, h3]
    push_cast; ring
  have hlim0 := n46_W_tendsto_zero
  have hlim1 := n46_W_tendsto_one
  have hφ0 : ((-1 - √5) / 2 : ℝ) < 0 := by linarith
  have hφ1 : 0 < ((√5 - 1) / 2 : ℝ) := by linarith
  refine ⟨n46_norm_one_add_two_W, fun a h0 h1 ↦ ⟨n46_hasDerivAt_r0 h0 h1, n46_r0_deriv_neg h0 h1,
    n46_hasDerivAt_eta0 h0 h1, n46_eta0_deriv_neg h0 h1⟩,
    n46_strictAntiOn (fun a h0 h1 ↦ n46_hasDerivAt_r0 h0 h1) (fun a h0 h1 ↦ n46_r0_deriv_neg h0 h1),
    n46_strictAntiOn (fun a h0 h1 ↦ n46_hasDerivAt_eta0 h0 h1)
      (fun a h0 h1 ↦ n46_eta0_deriv_neg h0 h1), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := ((continuous_norm.tendsto _).comp hlim0).log (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_pos.2 hφ0.ne).ne')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg hφ0,
      show -((-1 - √5) / 2) = (1 + √5) / 2 by ring] at this
    exact this
  · have := ((continuous_norm.tendsto _).comp hlim1).log (by
      rw [Complex.norm_real, Real.norm_eq_abs]; exact (abs_pos.2 hφ1.ne').ne')
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hφ1, n46_log_phi] at this
    exact this
  · have hw : ContinuousWithinAt Complex.arg {z : ℂ | 0 ≤ z.im} (((-1 - √5) / 2 : ℝ) : ℂ) :=
      Complex.continuousWithinAt_arg_of_re_neg_of_im_zero (by simpa using hφ0) (by simp)
    have hT : Tendsto n46_W (𝓝[>] 0) (𝓝[{z : ℂ | 0 ≤ z.im}] (((-1 - √5) / 2 : ℝ) : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim0 ?_
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with a ha
      exact (n46_W_im_pos ha.1 ha.2).le
    have := hw.tendsto.comp hT
    rwa [Complex.arg_ofReal_of_neg hφ0] at this
  · have hw : ContinuousAt Complex.arg (((√5 - 1) / 2 : ℝ) : ℂ) :=
      Complex.continuousAt_arg (by rw [mem_slitPlane_iff]; left; simpa using hφ1)
    have := hw.tendsto.comp hlim1
    rwa [Complex.arg_ofReal_of_nonneg hφ1.le] at this
  · rw [n46_r0, hW12]
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    have : ‖((-1 / 2 : ℝ) : ℂ) + ((√3 / 2 : ℝ) : ℂ) * I‖ = 1 := by
      rw [← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp; nlinarith
    rw [this, Real.log_one]
  · rw [n46_eta0, hW12]
    have hc : Real.cos (2 * π / 3) = -1 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]; ring
    have hs : Real.sin (2 * π / 3) = √3 / 2 := by
      rw [show 2 * π / 3 = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    rw [← hc, ← hs]; push_cast
    have := Complex.arg_cos_add_sin_mul_I (θ := 2 * π / 3)
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    push_cast at this; exact this

end MockTheta.N46
