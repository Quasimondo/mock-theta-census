module

public import MockTheta.N34PhiLemma
public import MockTheta.N34EDef
import Mathlib.Tactic

/-!
# v23 Lemma U: Faddeev's dilogarithm is unitary on the real line for real `b`

For real `b > 0` and real `y`, `log Φ_b(y) = ∫_{ℝ+iε} e^{−2iyξ}/(4ξ·sinh(bξ)·sinh(ξ/b)) dξ`
(`N34.n34_fad b y ε`) is purely imaginary: the conjugate of the integrand at `t + iε` is minus
the integrand at `−t + iε`, and `t ↦ −t` preserves the Lebesgue integral. The same holds for the
`w`-form `fadInt x w c` (real `x > 0`, real `w`) and for the continuation `Ψ = n29_Psi x c` of
`1/Φ_b` at real `y` (there `Ψ(y) = e^{−fadInt x (2πby) c}`).

* `n43_fad_re`, `n43_lemmaU`: `Re log Φ_b(y) = 0`, `|Φ_b(y)| = 1`;
* `n43_fadInt_re`, `n43_norm_Psi`: `Re fadInt x w c = 0` and `|Ψ(y)| = 1` at real `x > 0`, real
  `y`; `n43_norm_iPhi`: the same for `1/Φ_b` on the cut plane (`n34_e_iPhi`).
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N43

open MockTheta.N34 MockTheta.N29 MockTheta.Z9 QSeries.Analytic

/-- An integral over `ℝ` whose integrand satisfies `conj f(t) = −f(−t)` is purely imaginary. -/
lemma n43_re_integral_of_conj {f : ℝ → ℂ} (h : ∀ t, conj (f t) = -f (-t)) :
    (∫ t : ℝ, f t).re = 0 := by
  have e : conj (∫ t : ℝ, f t) = -∫ t : ℝ, f t := by
    rw [← integral_conj]
    simp only [h]
    rw [integral_neg, integral_neg_eq_self f volume]
  have := congrArg Complex.re e
  rw [conj_re, neg_re] at this
  linarith

lemma n43_conj_sinh (z : ℂ) : conj (Complex.sinh z) = Complex.sinh (conj z) :=
  (Complex.sinh_conj z).symm

lemma n43_conj_exp (z : ℂ) : conj (cexp z) = cexp (conj z) := (Complex.exp_conj z).symm

lemma n43_conj_t (t ε : ℝ) : conj ((t : ℂ) + ε * I) = -(((-t : ℝ) : ℂ) + ε * I) := by
  apply Complex.ext <;> simp

/-- **The real part of Faddeev's integral vanishes** for real `b`, real `y` (every height). -/
theorem n43_fad_re (b y ε : ℝ) : (n34_fad b y ε).re = 0 := by
  unfold n34_fad
  refine n43_re_integral_of_conj fun t ↦ ?_
  have hs := n43_conj_t t ε
  set σ : ℂ := ((-t : ℝ) : ℂ) + ε * I
  have hN : conj (cexp (-(2 * I * (y : ℂ) * (t + ε * I)))) = cexp (-(2 * I * (y : ℂ) * σ)) := by
    rw [n43_conj_exp]; congr 1
    simp only [map_neg, map_mul, map_ofNat, conj_I, conj_ofReal, hs]; ring
  have hD : conj (4 * Complex.sinh (b * (t + ε * I)) * Complex.sinh ((t + ε * I) / b) *
      (t + ε * I)) = -(4 * Complex.sinh (b * σ) * Complex.sinh (σ / b) * σ) := by
    simp only [map_mul, map_div₀, map_ofNat, conj_ofReal, n43_conj_sinh, hs, mul_neg, neg_div,
      Complex.sinh_neg]
    ring
  rw [map_div₀, hN, hD, div_neg]

/-- **Lemma U** of v23: for real `b > 0` and real `y`, `|Φ_b(y)| = 1`, where
`Φ_b(y) = exp ∫_{ℝ+i0} e^{−2iyξ}/(4ξ·sinh(bξ)·sinh(ξ/b)) dξ` (v16 §1); `log Φ_b(y)` is purely
imaginary.

Scope: as stated (`b > 0`, `y` real), with the contour `ℝ + i0` any line `Im ξ = ε`; the identity
`Re log Φ_b(y) = 0` holds for every real `ε` (for `0 < ε < π·min(b, 1/b)` this is `Φ_b`).
[formalises: v23 Lemma U] -/
theorem n43_lemmaU {b : ℝ} (_hb : 0 < b) (y ε : ℝ) :
    (n34_fad b y ε).re = 0 ∧ ‖cexp (n34_fad b y ε)‖ = 1 := by
  refine ⟨n43_fad_re b y ε, ?_⟩
  rw [Complex.norm_exp, n43_fad_re, Real.exp_zero]

/-- The `w`-form: `Re fadInt x w c = 0` for real `x` and real `w`. -/
theorem n43_fadInt_re (x w c : ℝ) : (fadInt x w c).re = 0 := by
  unfold fadInt fadDen
  refine n43_re_integral_of_conj fun t ↦ ?_
  have hs := n43_conj_t t c
  set σ : ℂ := ((-t : ℝ) : ℂ) + c * I
  have hN : conj (cexp (-(I * (w : ℂ) * (t + c * I)))) = cexp (-(I * (w : ℂ) * σ)) := by
    rw [n43_conj_exp]; congr 1; simp only [map_neg, map_mul, conj_I, conj_ofReal, hs]; ring
  have hD : conj (4 * (t + c * I) * Complex.sinh (π * (t + c * I)) *
      Complex.sinh (π * (x : ℂ) * (t + c * I))) =
      -(4 * σ * Complex.sinh (π * σ) * Complex.sinh (π * (x : ℂ) * σ)) := by
    simp only [map_mul, map_ofNat, conj_ofReal, n43_conj_sinh, hs, mul_neg, Complex.sinh_neg]
    ring
  rw [map_div₀, hN, hD, div_neg]

lemma n43_b_real {x : ℝ} (hx : 0 < x) : z9_b (x : ℂ) = ((Real.sqrt x : ℝ) : ℂ) := by
  unfold z9_b
  rw [Complex.sqrt, Complex.cpow_def_of_ne_zero (by exact_mod_cast hx.ne'),
    ← Complex.ofReal_log hx.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  push_cast; ring_nf

/-- At real `x > 0` and real `y`, `Ψ(y) = e^{−fadInt x (2πby) c}`. -/
lemma n43_Psi_real {x : ℝ} (hx : 0 < x) (c y : ℝ) :
    n29_Psi x c y = cexp (-fadInt x (((2 * π * Real.sqrt x * y : ℝ)) : ℂ) c) := by
  have hw : n29_w x y = ((2 * π * Real.sqrt x * y : ℝ) : ℂ) := by
    rw [n29_w, n43_b_real hx]; push_cast; ring
  have hN : n29_N (n29_w x y) = 0 := by
    rw [hw, n29_N, ofReal_im, zero_div, zero_add, Int.floor_eq_iff]; norm_num
  unfold n29_Psi n29_T n29_P
  rw [hN, hw]
  simp

/-- `|Ψ(y)| = 1` at real `x > 0` and real `y` (Lemma U for the continuation of `1/Φ_b`). -/
theorem n43_norm_Psi {x : ℝ} (hx : 0 < x) (c y : ℝ) : ‖n29_Psi x c y‖ = 1 := by
  rw [n43_Psi_real hx, Complex.norm_exp, neg_re, n43_fadInt_re, neg_zero, Real.exp_zero]

/-- `|1/Φ_b(y)| = 1` at real `x > 0`, real `y`, for `1/Φ_b` on the cut plane (`n34_e_iPhi`). -/
theorem n43_norm_iPhi {x : ℝ} (hx : 0 < x) (y : ℝ) : ‖n34_e_iPhi x y‖ = 1 := by
  unfold n34_e_iPhi
  simp only [ofReal_im, lt_irrefl, ite_false]
  exact n43_norm_Psi hx _ y

end MockTheta.N43
