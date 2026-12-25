module

public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Tactic

/-!
# The principal square root: characterisation by the sign of the real part

* `sqrt_eq_of_sq_of_re_pos`: if `s² = X` and `Re s > 0`, then `√X = s` (principal root,
  `Complex.sqrt`);
* `re_sqrt_pos`: `Re √X > 0` for `X ∈ ℂ \ (−∞, 0]`; `im_sqrt_pos`: `Im √X > 0` for `Im X > 0`;
* `sqrt_eq_of_sq_of_im_pos`: if `s² = X`, `Im X > 0` and `Im s > 0`, then `√X = s`;
* `conj_sqrt`: `conj √X = √(conj X)` for `X ∈ ℂ \ (−∞, 0]`.
-/

@[expose] public section

open Complex ComplexConjugate

noncomputable section

namespace QSeries.Analytic

lemma sqrt_sq_self (X : ℂ) : Complex.sqrt X ^ 2 = X := by
  rw [Complex.sqrt]; exact cpow_ofNat_inv_pow X 2

lemma re_sqrt_nonneg (X : ℂ) : 0 ≤ (Complex.sqrt X).re := by
  rw [Complex.sqrt, cpow_inv_two_re]; exact Real.sqrt_nonneg _

/-- `Re √X > 0` on the slit plane. -/
lemma re_sqrt_pos {X : ℂ} (hX : X ∈ slitPlane) : 0 < (Complex.sqrt X).re := by
  rw [Complex.sqrt, cpow_inv_two_re]
  refine Real.sqrt_pos.2 (div_pos ?_ two_pos)
  rcases hX with h | h
  · have := norm_nonneg X; linarith
  · have := abs_re_lt_norm.2 h; have := neg_abs_le X.re; linarith

/-- `Im √X > 0` for `Im X > 0`. -/
lemma im_sqrt_pos {X : ℂ} (hX : 0 < X.im) : 0 < (Complex.sqrt X).im := by
  rw [Complex.sqrt, cpow_inv_two_im_eq_sqrt hX.le]
  refine Real.sqrt_pos.2 (div_pos ?_ two_pos)
  have := abs_re_lt_norm.2 hX.ne'; have := le_abs_self X.re; linarith

/-- **The principal root is the root with positive real part**: `s² = X`, `Re s > 0` give
`√X = s`. -/
lemma sqrt_eq_of_sq_of_re_pos {X s : ℂ} (h : s ^ 2 = X) (hs : 0 < s.re) :
    Complex.sqrt X = s := by
  have h1 : (Complex.sqrt X - s) * (Complex.sqrt X + s) = 0 := by
    rw [show (Complex.sqrt X - s) * (Complex.sqrt X + s) = Complex.sqrt X ^ 2 - s ^ 2 by ring,
      sqrt_sq_self, h, sub_self]
  have h2 : Complex.sqrt X + s ≠ 0 := by
    intro h0
    have := congrArg re h0
    simp only [add_re, zero_re] at this
    linarith [re_sqrt_nonneg X]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)

/-- In the upper half-plane the principal root is the root with positive imaginary part. -/
lemma sqrt_eq_of_sq_of_im_pos {X s : ℂ} (h : s ^ 2 = X) (hX : 0 < X.im) (hs : 0 < s.im) :
    Complex.sqrt X = s := by
  have h1 : (Complex.sqrt X - s) * (Complex.sqrt X + s) = 0 := by
    rw [show (Complex.sqrt X - s) * (Complex.sqrt X + s) = Complex.sqrt X ^ 2 - s ^ 2 by ring,
      sqrt_sq_self, h, sub_self]
  have h2 : Complex.sqrt X + s ≠ 0 := by
    intro h0
    have := congrArg im h0
    simp only [add_im, zero_im] at this
    linarith [im_sqrt_pos hX]
  exact sub_eq_zero.1 ((mul_eq_zero.1 h1).resolve_right h2)

/-- `conj √X = √(conj X)` on the slit plane. -/
lemma conj_sqrt {X : ℂ} (hX : X ∈ slitPlane) : conj (Complex.sqrt X) = Complex.sqrt (conj X) :=
  (sqrt_eq_of_sq_of_re_pos (by rw [← map_pow, sqrt_sq_self]) (by
    rw [conj_re]; exact re_sqrt_pos hX)).symm

end QSeries.Analytic
