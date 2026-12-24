module

public import MockTheta.R187
public import QSeries.Analytic.AltSumLimit
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.PSeries
import Mathlib.Tactic

/-!
# v191 Lemma P197: `V_e` at the roots of unity of odd order

For `N` odd, `ζ` a primitive `N`-th root of unity and `e = 2k − 1` odd:
`V_e(ζe^{−t}) = 1 + 2·Σ_{n≥1} c_n(ζe^{−t}) → V_e°(ζ) = 1 + Σ_{r=1}^{N} c_r(ζ)` as `t → 0+`,
`c_n = RK.rk_cz q k n = (−1)^n q^{n² + kn}/(1 + q^n)`, `V_e° = RK.rk_Vo ζ N k`.

Proof as in the text: for `n = r + Nj` (`1 ≤ r ≤ N`), `c_n(ζe^{−t}) = γ_r·(−1)^j·W_r(n)` with
`γ_r = (−1)^r ζ^{r² + kr}`, `W_r(x) = e^{−t(x² + kx)}/(1 + ζ^r e^{−tx})` (`N` odd). The alternating
sum `Σ_j (−1)^j W_r(r + Nj)` tends to `W_r(r)|_{t=0}/2 = 1/(2(1 + ζ^r))` by two Euler
transformations (`QSeries.Analytic.tendsto_alt_tsum`); the second differences are bounded by
`N²·sup|W_r″| ≤ N²A/(1 + x)²` uniformly in `0 < t ≤ 1` (`n60c_vW2_bound`), which replaces the
second-order Euler–Maclaurin formula of the text.
-/

@[expose] public section

open Filter Topology Finset
open scoped Real

namespace MockTheta.N60

open MockTheta.RK QSeries.Analytic

/-! ### The functions `E(x) = e^{−t(x² + bx)}` and `H(x) = 1/(1 + w e^{−tx})` -/

/-- `E(x) = e^{−t(x² + bx)}`. -/
noncomputable def n60c_vE (t b x : ℝ) : ℝ := Real.exp (-(t * (x ^ 2 + b * x)))

/-- `E′`. -/
noncomputable def n60c_vE1 (t b x : ℝ) : ℝ := -(t * (2 * x + b)) * n60c_vE t b x

/-- `E″`. -/
noncomputable def n60c_vE2 (t b x : ℝ) : ℝ := (t ^ 2 * (2 * x + b) ^ 2 - 2 * t) * n60c_vE t b x

lemma n60c_vhasDerivAt_E (t b x : ℝ) : HasDerivAt (n60c_vE t b) (n60c_vE1 t b x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ -(t * (y ^ 2 + b * y))) (-(t * (2 * x + b))) x := by
    have := ((((hasDerivAt_id' x).fun_pow 2).add ((hasDerivAt_id' x).const_mul b)).const_mul
      t).fun_neg
    convert this using 1; norm_num
  have := h.exp
  convert this using 1
  · rfl
  · unfold n60c_vE1 n60c_vE; ring

lemma n60c_vhasDerivAt_E1 (t b x : ℝ) : HasDerivAt (n60c_vE1 t b) (n60c_vE2 t b x) x := by
  have h : HasDerivAt (fun y : ℝ ↦ -(t * (2 * y + b))) (-(t * 2)) x := by
    have := ((((hasDerivAt_id' x).const_mul 2).add_const b).const_mul t).fun_neg
    convert this using 1; ring
  have := h.mul (n60c_vhasDerivAt_E t b x)
  convert this using 1
  · ext y; simp [n60c_vE1]
  · unfold n60c_vE2 n60c_vE1; ring

/-- `D(x) = 1 + w e^{−tx}`. -/
noncomputable def n60c_vD (t : ℝ) (w : ℂ) (x : ℝ) : ℂ := 1 + w * (Real.exp (-(t * x)) : ℂ)

/-- `H = 1/D`. -/
noncomputable def n60c_vH (t : ℝ) (w : ℂ) (x : ℝ) : ℂ := (n60c_vD t w x)⁻¹

/-- `H′ = t w e^{−tx} H²`. -/
noncomputable def n60c_vH1 (t : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  t * w * (Real.exp (-(t * x)) : ℂ) * n60c_vH t w x ^ 2

/-- `H″`. -/
noncomputable def n60c_vH2 (t : ℝ) (w : ℂ) (x : ℝ) : ℂ :=
  -((t : ℂ) ^ 2 * w * (Real.exp (-(t * x)) : ℂ) * n60c_vH t w x ^ 2) +
    2 * (t : ℂ) ^ 2 * w ^ 2 * (Real.exp (-(t * x)) : ℂ) ^ 2 * n60c_vH t w x ^ 3

lemma n60c_vhasDerivAt_ex (t x : ℝ) :
    HasDerivAt (fun y : ℝ ↦ ((Real.exp (-(t * y)) : ℝ) : ℂ))
      (((-t * Real.exp (-(t * x)) : ℝ) : ℂ)) x := by
  have h : HasDerivAt (fun y : ℝ ↦ -(t * y)) (-t) x := by
    simpa using ((hasDerivAt_id' x).const_mul t).fun_neg
  have := h.exp.ofReal_comp
  convert this using 2; ring

lemma n60c_vhasDerivAt_H (t : ℝ) (w : ℂ) (x : ℝ) (hD : n60c_vD t w x ≠ 0) :
    HasDerivAt (n60c_vH t w) (n60c_vH1 t w x) x := by
  have hd : HasDerivAt (n60c_vD t w) (w * ((-t * Real.exp (-(t * x)) : ℝ) : ℂ)) x := by
    exact ((n60c_vhasDerivAt_ex t x).const_mul w).const_add 1
  have := HasDerivAt.comp (h₂ := fun z : ℂ ↦ z⁻¹) (hh₂ := hasDerivAt_inv hD) (hh := hd)
  convert this using 1
  · rfl
  unfold n60c_vH1 n60c_vH
  push_cast
  field_simp

lemma n60c_vhasDerivAt_H1 (t : ℝ) (w : ℂ) (x : ℝ) (hD : n60c_vD t w x ≠ 0) :
    HasDerivAt (n60c_vH1 t w) (n60c_vH2 t w x) x := by
  have := (((n60c_vhasDerivAt_ex t x).const_mul ((t : ℂ) * w)).mul
    ((n60c_vhasDerivAt_H t w x hD).fun_pow 2))
  convert this using 1
  · ext y; simp [n60c_vH1]
  · simp only [n60c_vH2, n60c_vH1]; push_cast; ring

/-- `W = E·H`. -/
noncomputable def n60c_vW (t : ℝ) (w : ℂ) (b x : ℝ) : ℂ := (n60c_vE t b x : ℂ) * n60c_vH t w x

/-- `W′`. -/
noncomputable def n60c_vW1 (t : ℝ) (w : ℂ) (b x : ℝ) : ℂ :=
  (n60c_vE1 t b x : ℂ) * n60c_vH t w x + (n60c_vE t b x : ℂ) * n60c_vH1 t w x

/-- `W″`. -/
noncomputable def n60c_vW2 (t : ℝ) (w : ℂ) (b x : ℝ) : ℂ :=
  (n60c_vE2 t b x : ℂ) * n60c_vH t w x + 2 * ((n60c_vE1 t b x : ℂ) * n60c_vH1 t w x) +
    (n60c_vE t b x : ℂ) * n60c_vH2 t w x

lemma n60c_vhasDerivAt_W (t : ℝ) (w : ℂ) (b x : ℝ) (hD : n60c_vD t w x ≠ 0) :
    HasDerivAt (n60c_vW t w b) (n60c_vW1 t w b x) x :=
  ((n60c_vhasDerivAt_E t b x).ofReal_comp.mul (n60c_vhasDerivAt_H t w x hD)).congr_deriv
    (by simp [n60c_vW1])

lemma n60c_vhasDerivAt_W1 (t : ℝ) (w : ℂ) (b x : ℝ) (hD : n60c_vD t w x ≠ 0) :
    HasDerivAt (n60c_vW1 t w b) (n60c_vW2 t w b x) x := by
  have := ((n60c_vhasDerivAt_E1 t b x).ofReal_comp.mul (n60c_vhasDerivAt_H t w x hD)).add
    ((n60c_vhasDerivAt_E t b x).ofReal_comp.mul (n60c_vhasDerivAt_H1 t w x hD))
  convert this using 1
  · ext y; simp [n60c_vW1]
  · unfold n60c_vW2; ring

/-! ### Bounds for `W″`, uniform in `0 < t ≤ 1` -/

lemma n60c_vgap {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ -1) :
    0 < (1 + w.re) / 2 ∧ ∀ y : ℝ, 0 ≤ y → (1 + w.re) / 2 ≤ ‖1 + w * y‖ := by
  have h2 : w.re ^ 2 + w.im ^ 2 = 1 := by
    have := Complex.sq_norm w
    rw [hw, Complex.normSq_apply] at this; nlinarith
  have hre : -1 < w.re := by
    rcases (show -1 ≤ w.re by nlinarith [sq_nonneg w.im, sq_nonneg (w.re + 1)]).lt_or_eq with
      h | h
    · exact h
    · exfalso; apply hw1
      have him : w.im = 0 := by nlinarith [sq_nonneg w.im]
      exact Complex.ext (by simp [← h]) (by simp [him])
  have hre1 : w.re ≤ 1 := by nlinarith [sq_nonneg w.im]
  refine ⟨by linarith, fun y hy ↦ ?_⟩
  have hn : ‖1 + w * y‖ ^ 2 = 1 + 2 * y * w.re + y ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.add_im, Complex.one_im, Complex.mul_im]
    nlinarith [h2]
  refine (pow_le_pow_iff_left₀ (by linarith) (norm_nonneg _) two_ne_zero).1 ?_
  rw [hn]
  rcases le_total 0 w.re with h | h
  · nlinarith [mul_nonneg hy h]
  · nlinarith [sq_nonneg (y + w.re)]

lemma n60c_vexp_le_one {t x : ℝ} (ht : 0 ≤ t) (hx : 0 ≤ x) : Real.exp (-(t * x)) ≤ 1 :=
  Real.exp_le_one_iff.2 (by nlinarith)

lemma n60c_vnorm_H {t : ℝ} {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) (x : ℝ) : ‖n60c_vH t w x‖ ≤ 1 / δ := by
  rw [n60c_vH, norm_inv]
  exact inv_anti₀ hδ (hgap _ (Real.exp_pos _).le) |>.trans_eq (one_div δ).symm

lemma n60c_vD_ne {t : ℝ} {w : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) (x : ℝ) : n60c_vD t w x ≠ 0 := fun h ↦ by
  have := hgap _ (Real.exp_pos (-(t * x))).le
  rw [← n60c_vD, h, norm_zero] at this; linarith

lemma n60c_vnorm_H1 {t : ℝ} {w : ℂ} {δ : ℝ} (ht : 0 ≤ t) (hw : ‖w‖ = 1) (hδ : 0 < δ)
    (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) {x : ℝ} (hx : 0 ≤ x) :
    ‖n60c_vH1 t w x‖ ≤ t / δ ^ 2 := by
  have hH := n60c_vnorm_H (t := t) hδ hgap x
  have he := n60c_vexp_le_one ht hx
  rw [n60c_vH1, norm_mul, norm_mul, norm_mul, norm_pow, hw, Complex.norm_real,
    Complex.norm_real, Real.norm_of_nonneg ht, Real.norm_of_nonneg (Real.exp_pos _).le]
  calc _ ≤ t * 1 * 1 * (1 / δ) ^ 2 := by gcongr
    _ = t / δ ^ 2 := by ring

lemma n60c_vnorm_H2 {t : ℝ} {w : ℂ} {δ : ℝ} (ht : 0 ≤ t) (hw : ‖w‖ = 1) (hδ : 0 < δ)
    (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) {x : ℝ} (hx : 0 ≤ x) :
    ‖n60c_vH2 t w x‖ ≤ t ^ 2 / δ ^ 2 + 2 * t ^ 2 / δ ^ 3 := by
  have hH := n60c_vnorm_H (t := t) hδ hgap x
  have he := n60c_vexp_le_one ht hx
  have he0 := (Real.exp_pos (-(t * x))).le
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg]
  simp only [norm_mul, norm_pow, hw, Complex.norm_real, Real.norm_of_nonneg ht,
    Real.norm_of_nonneg he0, Complex.norm_ofNat, one_pow]
  gcongr
  · calc _ ≤ t ^ 2 * 1 * 1 * (1 / δ) ^ 2 := by gcongr
      _ = _ := by ring
  · calc _ ≤ 2 * t ^ 2 * 1 * 1 ^ 2 * (1 / δ) ^ 3 := by gcongr
      _ = _ := by ring

/-- `(t + t²s²)e^{−ts²/4} ≤ 36/s²`. -/
lemma n60c_vcore {t s : ℝ} (ht : 0 < t) (hs : s ≠ 0) :
    (t + t ^ 2 * s ^ 2) * Real.exp (-(t * s ^ 2 / 4)) ≤ 36 / s ^ 2 := by
  set u := t * s ^ 2 / 4 with hu
  have hs2 : 0 < s ^ 2 := by positivity
  have hu0 : 0 ≤ u := by positivity
  have hexp : 1 + u + u ^ 2 / 2 ≤ Real.exp u := Real.quadratic_le_exp_of_nonneg hu0
  have e : (t + t ^ 2 * s ^ 2) = (4 * u + 16 * u ^ 2) / s ^ 2 := by
    rw [hu]; field_simp; ring
  rw [e, Real.exp_neg, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hs2,
    mul_inv_le_iff₀ (Real.exp_pos u)]
  nlinarith [hexp]

/-- The constant `K(δ) = 2/δ + 2/δ² + 2/δ³`. -/
noncomputable def n60c_vK (δ : ℝ) : ℝ := 2 / δ + 2 / δ ^ 2 + 2 / δ ^ 3

/-- The constant `A(b, δ)` of the bound `|W″(x)| ≤ A/(1 + x)²`. -/
noncomputable def n60c_vA (b δ : ℝ) : ℝ :=
  Real.exp (b ^ 2 / 4) * n60c_vK δ * (36 + (1 + (3 * |b| + 2) ^ 2) * (|b| + 2) ^ 2)

lemma n60c_vcore2 {t b x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hx : 0 ≤ x) :
    (t + t ^ 2 * (2 * x + b) ^ 2) * Real.exp (-(t * (2 * x + b) ^ 2 / 4)) ≤
      (36 + (1 + (3 * |b| + 2) ^ 2) * (|b| + 2) ^ 2) / (1 + x) ^ 2 := by
  have hx1 : 0 < (1 + x) ^ 2 := by positivity
  have hP : 0 ≤ (1 + (3 * |b| + 2) ^ 2) * (|b| + 2) ^ 2 := by positivity
  rcases le_or_gt (|b| + 1) x with h | h
  · have hs : (1 + x) ^ 2 ≤ (2 * x + b) ^ 2 := by
      have : 1 + x ≤ |2 * x + b| := by
        have := neg_abs_le b
        rw [abs_of_nonneg (by linarith)]; linarith
      calc _ ≤ |2 * x + b| ^ 2 := by gcongr
        _ = _ := sq_abs _
    have hs0 : 2 * x + b ≠ 0 := fun h0 ↦ by rw [h0] at hs; nlinarith
    refine (n60c_vcore ht hs0).trans ?_
    rw [add_div]
    have : 36 / (2 * x + b) ^ 2 ≤ 36 / (1 + x) ^ 2 := by gcongr
    have : 0 ≤ (1 + (3 * |b| + 2) ^ 2) * (|b| + 2) ^ 2 / (1 + x) ^ 2 := by positivity
    linarith
  · have hs : (2 * x + b) ^ 2 ≤ (3 * |b| + 2) ^ 2 := by
      rw [← sq_abs (2 * x + b)]
      have : |2 * x + b| ≤ 3 * |b| + 2 := by
        refine (abs_add_le _ _).trans ?_
        rw [abs_of_nonneg (by linarith)]; linarith
      gcongr
    have he : Real.exp (-(t * (2 * x + b) ^ 2 / 4)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have := sq_nonneg (2 * x + b); nlinarith)
    have h1 : (t + t ^ 2 * (2 * x + b) ^ 2) * Real.exp (-(t * (2 * x + b) ^ 2 / 4)) ≤
        1 + (3 * |b| + 2) ^ 2 := by
      have ht2 : t ^ 2 ≤ 1 := by nlinarith
      calc _ ≤ (t + t ^ 2 * (2 * x + b) ^ 2) * 1 := by gcongr
        _ ≤ 1 + 1 * (3 * |b| + 2) ^ 2 := by
          have := mul_le_mul_of_nonneg_right ht2 (sq_nonneg (2 * x + b)); nlinarith
        _ = _ := by ring
    have h2 : 1 + (3 * |b| + 2) ^ 2 ≤ (1 + (3 * |b| + 2) ^ 2) * (|b| + 2) ^ 2 / (1 + x) ^ 2 := by
      rw [le_div_iff₀ hx1]
      have : (1 + x) ^ 2 ≤ (|b| + 2) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
      have : 0 ≤ 1 + (3 * |b| + 2) ^ 2 := by positivity
      nlinarith
    rw [add_div]
    have : 0 ≤ 36 / (1 + x) ^ 2 := by positivity
    linarith

lemma n60c_vW2_bound {t : ℝ} {w : ℂ} {b δ x : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hw : ‖w‖ = 1)
    (hδ : 0 < δ) (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) (hx : 0 ≤ x) :
    ‖n60c_vW2 t w b x‖ ≤ n60c_vA b δ / (1 + x) ^ 2 := by
  set s := 2 * x + b with hs
  have hE0 : 0 < n60c_vE t b x := Real.exp_pos _
  have hH := n60c_vnorm_H (t := t) hδ hgap x
  have hH1 := n60c_vnorm_H1 ht.le hw hδ hgap hx
  have hH2 := n60c_vnorm_H2 ht.le hw hδ hgap hx
  have hE1 : |n60c_vE1 t b x| = t * |s| * n60c_vE t b x := by
    rw [n60c_vE1, abs_mul, abs_neg, abs_mul, abs_of_pos ht, abs_of_pos hE0]
  have hE2 : |n60c_vE2 t b x| ≤ (t ^ 2 * s ^ 2 + 2 * t) * n60c_vE t b x := by
    rw [n60c_vE2, abs_mul, abs_of_pos hE0]
    gcongr
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  have hW : ‖n60c_vW2 t w b x‖ ≤ |n60c_vE2 t b x| * (1 / δ) +
      2 * (|n60c_vE1 t b x| * (t / δ ^ 2)) +
      n60c_vE t b x * (t ^ 2 / δ ^ 2 + 2 * t ^ 2 / δ ^ 3) := by
    refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    · rw [norm_mul, Complex.norm_ofNat, norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hE0.le]; gcongr
  have hK : |n60c_vE2 t b x| * (1 / δ) + 2 * (|n60c_vE1 t b x| * (t / δ ^ 2)) +
      n60c_vE t b x * (t ^ 2 / δ ^ 2 + 2 * t ^ 2 / δ ^ 3) ≤
      n60c_vE t b x * n60c_vK δ * (t + t ^ 2 * s ^ 2) := by
    rw [hE1]
    have h1 : 0 < 1 / δ := by positivity
    have h2 : 0 < 1 / δ ^ 2 := by positivity
    have h3 : 0 < 1 / δ ^ 3 := by positivity
    have hts : 2 * t ^ 2 * |s| ≤ t + t ^ 2 * s ^ 2 := by
      have h1 := mul_nonneg ht.le (sq_nonneg (t * |s| - 1))
      have h2 := mul_le_mul_of_nonneg_left ht1 (by positivity : 0 ≤ t ^ 2 * s ^ 2)
      have h3 := sq_abs s
      have e : t * (t * |s| - 1) ^ 2 = t ^ 3 * |s| ^ 2 - 2 * t ^ 2 * |s| + t := by ring
      rw [e, h3] at h1
      nlinarith
    have ht2 : t ^ 2 ≤ t := by nlinarith
    have e : n60c_vE t b x * n60c_vK δ * (t + t ^ 2 * s ^ 2) = n60c_vE t b x *
        ((t + t ^ 2 * s ^ 2) * (2 * (1 / δ)) + (t + t ^ 2 * s ^ 2) * (2 * (1 / δ ^ 2)) +
          (t + t ^ 2 * s ^ 2) * (2 * (1 / δ ^ 3))) := by
      unfold n60c_vK; ring
    rw [e]
    have hb : |n60c_vE2 t b x| * (1 / δ) ≤ n60c_vE t b x * ((t ^ 2 * s ^ 2 + 2 * t) * (1 / δ)) := by
      calc _ ≤ (t ^ 2 * s ^ 2 + 2 * t) * n60c_vE t b x * (1 / δ) := by gcongr
        _ = _ := by ring
    have e2 : 2 * (t * |s| * n60c_vE t b x * (t / δ ^ 2)) + n60c_vE t b x *
        (t ^ 2 / δ ^ 2 + 2 * t ^ 2 / δ ^ 3) = n60c_vE t b x * ((2 * t ^ 2 * |s|) * (1 / δ ^ 2) +
          t ^ 2 * (1 / δ ^ 2) + 2 * t ^ 2 * (1 / δ ^ 3)) := by ring
    rw [add_assoc, e2]
    rw [← mul_add]
    have hss : 0 ≤ t ^ 2 * s ^ 2 := by positivity
    refine (add_le_add hb le_rfl).trans ?_
    rw [← mul_add]
    refine mul_le_mul_of_nonneg_left ?_ hE0.le
    nlinarith [mul_le_mul_of_nonneg_right hts h2.le, mul_le_mul_of_nonneg_right ht2 h2.le,
      mul_le_mul_of_nonneg_right ht2 h3.le, mul_nonneg hss h1.le, mul_nonneg hss h2.le,
      mul_nonneg hss h3.le, mul_nonneg ht.le h3.le]
  have hEb : n60c_vE t b x ≤ Real.exp (b ^ 2 / 4) * Real.exp (-(t * s ^ 2 / 4)) := by
    rw [n60c_vE, ← Real.exp_add]
    gcongr
    have e : -(t * (x ^ 2 + b * x)) = -(t * s ^ 2 / 4) + t * b ^ 2 / 4 := by rw [hs]; ring
    rw [e]; nlinarith [mul_le_mul_of_nonneg_right ht1 (sq_nonneg b)]
  have hc := n60c_vcore2 (b := b) ht ht1 hx
  have hK0 : 0 ≤ n60c_vK δ := by unfold n60c_vK; positivity
  have hts0 : 0 ≤ t + t ^ 2 * s ^ 2 := by positivity
  calc _ ≤ n60c_vE t b x * n60c_vK δ * (t + t ^ 2 * s ^ 2) := hW.trans hK
    _ ≤ Real.exp (b ^ 2 / 4) * Real.exp (-(t * s ^ 2 / 4)) * n60c_vK δ * (t + t ^ 2 * s ^ 2) := by
      gcongr
    _ = Real.exp (b ^ 2 / 4) * n60c_vK δ *
        ((t + t ^ 2 * s ^ 2) * Real.exp (-(t * s ^ 2 / 4))) := by ring
    _ ≤ Real.exp (b ^ 2 / 4) * n60c_vK δ *
        ((36 + (1 + (3 * |b| + 2) ^ 2) * (|b| + 2) ^ 2) / (1 + x) ^ 2) := by gcongr
    _ = _ := by unfold n60c_vA; ring

/-! ### The alternating sum over one residue class -/

lemma n60c_vtendsto_W (w : ℂ) (b x : ℝ) (hw : 1 + w ≠ 0) :
    Tendsto (fun t ↦ n60c_vW t w b x) (𝓝[>] 0) (𝓝 (1 + w)⁻¹) := by
  have h1 : Tendsto (fun t : ℝ ↦ ((n60c_vE t b x : ℝ) : ℂ)) (𝓝 0) (𝓝 1) := by
    have : Continuous fun t : ℝ ↦ ((n60c_vE t b x : ℝ) : ℂ) := by unfold n60c_vE; fun_prop
    simpa [n60c_vE] using this.tendsto 0
  have h2 : Tendsto (fun t : ℝ ↦ n60c_vD t w x) (𝓝 0) (𝓝 (1 + w)) := by
    have : Continuous fun t : ℝ ↦ n60c_vD t w x := by unfold n60c_vD; fun_prop
    simpa [n60c_vD] using this.tendsto 0
  have := h1.mul (h2.inv₀ hw)
  rw [one_mul] at this
  exact this.mono_left nhdsWithin_le_nhds

lemma n60c_vnorm_W_le {t : ℝ} {w : ℂ} {b δ : ℝ} (ht : 0 < t) (hδ : 0 < δ)
    (hgap : ∀ y : ℝ, 0 ≤ y → δ ≤ ‖1 + w * y‖) {x : ℝ} (j : ℕ) (hx : (j : ℝ) ≤ x) :
    ‖n60c_vW t w b x‖ ≤ Real.exp (t * ((b - 1) ^ 2 / 4)) / δ * Real.exp (-t) ^ j := by
  have hH := n60c_vnorm_H (t := t) hδ hgap x
  rw [n60c_vW, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (show 0 ≤ n60c_vE t b x from (Real.exp_pos _).le)]
  have hE : n60c_vE t b x ≤ Real.exp (t * ((b - 1) ^ 2 / 4)) * Real.exp (-t) ^ j := by
    rw [n60c_vE, ← Real.exp_nat_mul, ← Real.exp_add]
    gcongr
    have : x - (b - 1) ^ 2 / 4 ≤ x ^ 2 + b * x := by nlinarith [sq_nonneg (x + (b - 1) / 2)]
    nlinarith
  calc _ ≤ Real.exp (t * ((b - 1) ^ 2 / 4)) * Real.exp (-t) ^ j * (1 / δ) := by gcongr
    _ = _ := by ring

/-- `Σ_j (−1)^j W(x₀ + Nj) → 1/(2(1 + w))` as `t → 0+`. -/
lemma n60c_vtendsto_alt {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ -1) (b : ℝ) {N : ℕ} (hN : 0 < N)
    {x₀ : ℝ} (hx₀ : 0 ≤ x₀) :
    Tendsto (fun t ↦ ∑' j : ℕ, (-1) ^ j * n60c_vW t w b (x₀ + N * j)) (𝓝[>] 0)
      (𝓝 ((1 + w)⁻¹ / 2)) := by
  obtain ⟨hδ, hgap⟩ := n60c_vgap hw hw1
  set δ := (1 + w.re) / 2
  have hw0 : 1 + w ≠ 0 := fun h ↦ hw1 (by linear_combination h)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hxj : ∀ j : ℕ, (j : ℝ) ≤ x₀ + N * j := fun j ↦ by
    have := Nat.cast_nonneg (α := ℝ) j; nlinarith
  set A := n60c_vA b δ
  have hA : 0 ≤ A := by unfold A n60c_vA n60c_vK; positivity
  refine tendsto_alt_tsum (fun t j ↦ n60c_vW t w b (x₀ + N * j)) _
    (fun j ↦ N ^ 2 * A * (1 / ((j : ℝ) + 1) ^ 2)) ?_ (n60c_vtendsto_W w b _ hw0)
    (n60c_vtendsto_W w b _ hw0) (fun j ↦ ?_) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ n60c_vnorm_W_le ht hδ hgap j (hxj j)) ?_
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
  · have := (((n60c_vtendsto_W w b (x₀ + N * ((j + 2 : ℕ) : ℝ)) hw0).sub
      ((n60c_vtendsto_W w b (x₀ + N * ((j + 1 : ℕ) : ℝ)) hw0).const_mul 2)).add
      (n60c_vtendsto_W w b (x₀ + N * (j : ℝ)) hw0))
    rw [show (1 + w)⁻¹ - 2 * (1 + w)⁻¹ + (1 + w)⁻¹ = 0 by ring] at this
    exact this
  · have : Summable fun j : ℕ ↦ 1 / ((j : ℝ) + 1) ^ 2 := by
      have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
      simpa using this
    exact this.mul_left _
  · filter_upwards [Ioc_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ⟨ht, ht1⟩ j
    have hx : 0 ≤ x₀ + N * j := by positivity
    have hb := norm_second_diff_le (W := n60c_vW t w b) (W1 := n60c_vW1 t w b)
      (W2 := n60c_vW2 t w b) (x := x₀ + N * j) (h := N) (C := A / (1 + (x₀ + N * j)) ^ 2)
      (Nat.cast_nonneg N) (fun y _ ↦ n60c_vhasDerivAt_W t w b y (n60c_vD_ne hδ hgap y))
      (fun y _ ↦ n60c_vhasDerivAt_W1 t w b y (n60c_vD_ne hδ hgap y)) (fun y hy ↦ by
        refine (n60c_vW2_bound ht ht1 hw hδ hgap (hx.trans hy.1)).trans ?_
        gcongr; exact hy.1)
    have e1 : x₀ + N * ((j + 1 : ℕ) : ℝ) = x₀ + N * j + N := by push_cast; ring
    have e2 : x₀ + N * ((j + 2 : ℕ) : ℝ) = x₀ + N * j + 2 * N := by push_cast; ring
    simp only [e1, e2]
    refine hb.trans ?_
    rw [mul_div_assoc', mul_one_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) (by linarith [hxj j]) 2)

/-! ### The residue classes modulo `N` -/

/-- `w_r = ζ^{r+1}`. -/
noncomputable def n60c_vw (ζ : ℂ) (r : ℕ) : ℂ := ζ ^ ((r : ℤ) + 1)

/-- `γ_r = (−1)^{r+1} ζ^{(r+1)² + k(r+1)}`. -/
noncomputable def n60c_vgam (ζ : ℂ) (k : ℤ) (r : ℕ) : ℂ :=
  (-1) ^ ((r : ℤ) + 1) * ζ ^ (((r : ℤ) + 1) ^ 2 + k * ((r : ℤ) + 1))

lemma n60c_vexp_zpow (t : ℝ) (m : ℤ) :
    ((Real.exp (-t) : ℝ) : ℂ) ^ m = ((Real.exp (-(t * m)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, ← Complex.exp_int_mul, Complex.ofReal_exp]
  push_cast; ring_nf

/-- `c_{r+1+Nj}(ζe^{−t}) = γ_r·(−1)^j·W_r(r + 1 + Nj)`. -/
lemma n60c_vterm {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) (t : ℝ)
    (r j : ℕ) :
    rk_cz (ζ * (Real.exp (-t) : ℂ)) k (((j * N + r : ℕ) : ℤ) + 1) =
      n60c_vgam ζ k r * ((-1) ^ j * n60c_vW t (n60c_vw ζ r) k ((r : ℝ) + 1 + N * j)) := by
  have hz : ζ ≠ 0 := hζ.ne_zero hN.pos.ne'
  have hζN : ζ ^ (N : ℤ) = 1 := hζ.zpow_eq_one
  set M : ℤ := ((j * N + r : ℕ) : ℤ) + 1 with hMdef
  have hM : M = ((r : ℤ) + 1) + N * j := by rw [hMdef]; push_cast; ring
  have hMr : (M : ℝ) = (r : ℝ) + 1 + N * j := by rw [hM]; push_cast; ring
  have k1 : (-1 : ℂ) ^ M = (-1) ^ ((r : ℤ) + 1) * (-1) ^ j := by
    rw [hM, zpow_add₀ (by norm_num), zpow_mul, zpow_natCast, zpow_natCast, hN.neg_one_pow]
  have k2 : (ζ * (Real.exp (-t) : ℂ)) ^ M =
      n60c_vw ζ r * ((Real.exp (-(t * ((r : ℝ) + 1 + N * j))) : ℝ) : ℂ) := by
    rw [mul_zpow, n60c_vexp_zpow, hMr, n60c_vw, hM, zpow_add₀ hz, zpow_mul, hζN, one_zpow,
      mul_one]
  have k3 : (ζ * (Real.exp (-t) : ℂ)) ^ (M ^ 2 + k * M) =
      ζ ^ (((r : ℤ) + 1) ^ 2 + k * ((r : ℤ) + 1)) *
        ((n60c_vE t k ((r : ℝ) + 1 + N * j) : ℝ) : ℂ) := by
    rw [mul_zpow, n60c_vexp_zpow, n60c_vE]
    congr 1
    · rw [show M ^ 2 + k * M = (((r : ℤ) + 1) ^ 2 + k * ((r : ℤ) + 1)) +
          N * (j * (2 * ((r : ℤ) + 1) + N * j + k)) by rw [hM]; ring,
        zpow_add₀ hz, zpow_mul, hζN, one_zpow, mul_one]
    · congr 2; push_cast; rw [hMr]
  rw [rk_cz, k1, k2, k3, n60c_vgam, n60c_vW, n60c_vH, n60c_vD, div_eq_mul_inv]
  ring

lemma n60c_vw_norm {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (r : ℕ) :
    ‖n60c_vw ζ r‖ = 1 := by
  rw [n60c_vw, norm_zpow, hζ.norm'_eq_one hN.ne', one_zpow]

lemma n60c_vw_ne {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (r : ℕ) :
    n60c_vw ζ r ≠ -1 := by
  intro h
  have h1 : n60c_vw ζ r = ζ ^ (r + 1) := by rw [n60c_vw]; exact_mod_cast zpow_natCast ζ (r + 1)
  rw [h1] at h
  have h2 : ζ ^ (2 * (r + 1)) = 1 := by rw [pow_mul', h]; norm_num
  have h3 : N ∣ r + 1 :=
    hN.coprime_two_right.dvd_of_dvd_mul_left ((hζ.pow_eq_one_iff_dvd _).1 h2)
  rw [(hζ.pow_eq_one_iff_dvd _).2 h3] at h
  norm_num at h

lemma n60c_vnorm_gam {N : ℕ} (hN : 0 < N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) (r : ℕ) :
    ‖n60c_vgam ζ k r‖ = 1 := by
  rw [n60c_vgam, norm_mul, norm_zpow, norm_zpow, norm_neg, norm_one, one_zpow,
    hζ.norm'_eq_one hN.ne', one_zpow, one_mul]

/-- `Σ_{n≥1} c_n(ζe^{−t}) = Σ_{r<N} γ_r·Σ_j (−1)^j W_r(r + 1 + Nj)` for `t > 0`. -/
lemma n60c_vtsum_split {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) {t : ℝ}
    (ht : 0 < t) :
    ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1) =
      ∑ r ∈ range N, n60c_vgam ζ k r *
        ∑' j : ℕ, (-1) ^ j * n60c_vW t (n60c_vw ζ r) k ((r : ℝ) + 1 + N * j) := by
  have hN0 := hN.pos
  have : NeZero N := ⟨hN0.ne'⟩
  set f : ℕ → ℂ := fun n ↦ rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1)
  let e : Fin N × ℕ ≃ ℕ := (Equiv.prodComm _ _).trans (Nat.divModEquiv N).symm
  have he : ∀ p : Fin N × ℕ, e p = p.2 * N + p.1 := fun p ↦ by
    simp [e, Nat.divModEquiv_symm_apply]
  set F : Fin N × ℕ → ℂ := fun p ↦ f (e p)
  have hF : ∀ r : Fin N, ∀ j : ℕ, F (r, j) = n60c_vgam ζ k r *
      ((-1) ^ j * n60c_vW t (n60c_vw ζ r) k ((r : ℝ) + 1 + N * j)) := fun r j ↦ by
    simp only [F, f, he]
    exact_mod_cast n60c_vterm hN hζ k t r j
  have hfib : ∀ r : Fin N, Summable fun j ↦ ‖F (r, j)‖ := fun r ↦ by
    obtain ⟨hδ, hgap⟩ := n60c_vgap (n60c_vw_norm hN0 hζ r) (n60c_vw_ne hN hζ r)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
      ((summable_geometric_of_lt_one (Real.exp_pos (-t)).le
        (Real.exp_lt_one_iff.2 (neg_lt_zero.2 ht))).mul_left
        (Real.exp (t * (((k : ℝ) - 1) ^ 2 / 4)) / ((1 + (n60c_vw ζ r).re) / 2)))
    rw [hF, norm_mul, n60c_vnorm_gam hN0 hζ, one_mul, norm_mul, norm_pow, norm_neg, norm_one,
      one_pow, one_mul]
    refine n60c_vnorm_W_le ht hδ hgap j ?_
    have := Nat.cast_nonneg (α := ℝ) j
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN0
    have := Nat.cast_nonneg (α := ℝ) (r : ℕ)
    nlinarith
  have hFs : Summable F := Summable.of_norm
    ((summable_prod_of_nonneg (fun _ ↦ norm_nonneg _)).2 ⟨hfib, Summable.of_finite⟩)
  have h1 := hFs.hasSum.prod_fiberwise fun r ↦ (Summable.of_norm (hfib r)).hasSum
  have h2 : ∑' n, f n = ∑' p, F p := (e.tsum_eq f).symm
  rw [h2, h1.unique (hasSum_fintype _)]
  rw [← Fin.sum_univ_eq_sum_range (fun r ↦ n60c_vgam ζ k r *
    ∑' j : ℕ, (-1) ^ j * n60c_vW t (n60c_vw ζ r) k ((r : ℝ) + 1 + N * j)) N]
  refine sum_congr rfl fun r _ ↦ ?_
  simp_rw [hF]
  exact tsum_mul_left

/-- **Lemma P197 (the limit)** of v191: for `N` odd, `ζ` a primitive `N`-th root of unity and
`e` odd, `V_e(ζe^{−t}) = 1 + 2·Σ_{n≥1} c_n(ζe^{−t})` tends to
`V_e°(ζ) = 1 + Σ_{r=1}^{N} c_r(ζ)` as `t → 0+`, `c_n(q) = (−1)^n q^{n² + (e+1)n/2}/(1 + q^n)`.

Scope: `ζ ∈ ℂ`, `k = (e + 1)/2 ∈ ℤ` arbitrary, `c_n = RK.rk_cz q k n` and `V_e° = RK.rk_Vo ζ N k`
as in v187 Lemma P183. The limit is proved; the rate `O(t^{1/2})` of the text is not formalised.
The second-order Euler–Maclaurin formula is replaced by two Euler transformations of the
alternating sum over each residue class with second differences bounded via `W″`.

[formalises: v191 Lemma P197 (the limit, without the rate)] -/
theorem n60_lemmaP197 {N : ℕ} (hN : Odd N) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ N) (k : ℤ) :
    Tendsto (fun t : ℝ ↦ 1 + 2 * ∑' n : ℕ, rk_cz (ζ * (Real.exp (-t) : ℂ)) k ((n : ℤ) + 1))
      (𝓝[>] 0) (𝓝 (rk_Vo ζ N k)) := by
  have hN0 := hN.pos
  have hlim : Tendsto (fun t : ℝ ↦ 1 + 2 * ∑ r ∈ range N, n60c_vgam ζ k r *
      ∑' j : ℕ, (-1) ^ j * n60c_vW t (n60c_vw ζ r) k ((r : ℝ) + 1 + N * j)) (𝓝[>] 0)
      (𝓝 (1 + 2 * ∑ r ∈ range N, n60c_vgam ζ k r * ((1 + n60c_vw ζ r)⁻¹ / 2))) :=
    ((tendsto_finsetSum _ fun r _ ↦ (n60c_vtendsto_alt (n60c_vw_norm hN0 hζ r)
      (n60c_vw_ne hN hζ r) (k : ℝ) hN0 (by positivity : (0 : ℝ) ≤ r + 1)).const_mul
      (n60c_vgam ζ k r)).const_mul 2).const_add 1
  have hv : 1 + 2 * ∑ r ∈ range N, n60c_vgam ζ k r * ((1 + n60c_vw ζ r)⁻¹ / 2) = rk_Vo ζ N k := by
    rw [rk_Vo, mul_sum]
    congr 1
    refine sum_congr rfl fun r _ ↦ ?_
    rw [rk_cz, n60c_vgam, n60c_vw, div_eq_mul_inv]
    ring
  rw [hv] at hlim
  refine hlim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [n60c_vtsum_split hN hζ k ht]

end MockTheta.N60
