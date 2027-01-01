module

public import MockTheta.N29Glue
import Mathlib.Tactic

/-!
# v16 Lemma Φ (i) for `Re b² > 0`: Faddeev's integral is the product formula

Notation of v16 §1: for `Re x > 0`, `b = √x`, Faddeev's integral in the variable `w = 2πby` is
`Λ(w) = ∫_{Im σ = c} e^{−iwσ}/(4σ·sinh(πσ)·sinh(πxσ)) dσ` (`fadInt x w c`,
`0 < c < min(1, Re(1/x))`), valid for `|Im w| < π(1 + Re x)`, and `Φ_b(y) = e^{Λ(2πby)}`.

* `n33_lemmaPhi_i`: for `Im x > 0` the integral is the product formula of v12 at the modulus `x`
  (`z9_Phi x`), for `Im x < 0` the product formula at the modulus `1/x`, that is `Φ_{1/b}`
  (`√(1/x) = 1/b`). The identities are stated without division, `e^{Λ}·D = N`, and as
  `e^{Λ} = N/D` where `D ≠ 0`.

The proofs are `fad_product_upper` and `fad_product_lower` (`QSeries.Analytic.FaddeevProduct`)
after the change of variables `w = 2πby`, `w/x = 2πy/b`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N33

open MockTheta.Z9 QSeries.Analytic MockTheta.N29

variable {x : ℂ}

lemma n33_N_eq (y : ℂ) : z9_N x y = fadN x (2 * π * z9_b x * y) := rfl

lemma n33_D_eq (hx : 0 < x.re) (y : ℂ) : z9_D x y = fadD x (2 * π * z9_b x * y) := by
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 := n29_ne_zero_of_re hx
  have key : 2 * π * z9_b x * y / x = 2 * π * y / z9_b x := by
    rw [div_eq_div_iff hx0 hb]; linear_combination (2 * π * y) * hb2
  unfold z9_D fadD z9_aD z9_Qt; rw [key]

lemma n33_N_inv_eq (hx : 0 < x.re) (y : ℂ) : z9_N x⁻¹ y = fadNl x (2 * π * z9_b x * y) := by
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 := n29_ne_zero_of_re hx
  have e1 : 2 * π * (z9_b x)⁻¹ * y = 2 * π * z9_b x * y / x := by
    rw [eq_div_iff hx0]; field_simp; linear_combination (-y) * hb2
  unfold z9_N fadNl z9_aN z9_Q
  rw [n29_b_inv hx, e1, div_eq_mul_inv (π * I), div_eq_mul_inv (2 * π * I)]

lemma n33_D_inv_eq (hx : 0 < x.re) (y : ℂ) : z9_D x⁻¹ y = fadDl x (2 * π * z9_b x * y) := by
  have e4 : 2 * π * y * z9_b x = 2 * π * z9_b x * y := by ring
  unfold z9_D fadDl z9_aD z9_Qt
  rw [n29_b_inv hx, div_inv_eq_mul, div_inv_eq_mul, div_inv_eq_mul, e4]

/-- **Lemma Φ (i)** of v16 for `Re b² > 0`: Faddeev's integral `Λ(w)`, `w = 2πby`, is the
logarithm of the product formula, `Φ_b(y) = e^{Λ(2πby)}`. For `Im x > 0` it is the product
formula of v12, `(−q^{1/2}e^{2πby}; q)_∞/(−p·e^{2πy/b}; p²)_∞` (`z9_Phi x`); for `Im x < 0` it is
the product formula at the modulus `1/x`, that is `Φ_{1/b}` (`z9_Phi x⁻¹`, `√(1/x) = 1/b`).

Scope: `x = b²` with `Re x > 0` (the text has `Re b > 0`, that is `|arg x| < π`; the integral in
the variable `w`, which is the form used afterwards, needs `Re x > 0`), `Im x ≠ 0`, the contour
`Im σ = c` with `0 < c < min(1, Re(1/x))` in place of `ℝ + i0`, and `y` with
`|Im(2πby)| < π(1 + Re x)` (the strip of the `w`-form of §1, in place of
`|Im y| < Re(b + 1/b)/2`). The product formula is stated as `e^{Λ}·D = N` (the numerator and the
denominator of the product can vanish together in this strip) and as `e^{Λ} = N/D` where `D ≠ 0`.
[formalises: v16 Lemma Φ (i, Re b² > 0)] -/
theorem n33_lemmaPhi_i {c : ℝ} (hx : 0 < x.re) (hc : 0 < c) (hc1 : c < 1) (hcx : c < (x⁻¹).re)
    {y : ℂ} (hy : |(2 * π * z9_b x * y).im| < π * (1 + x.re)) :
    (0 < x.im → cexp (fadInt x (2 * π * z9_b x * y) c) * z9_D x y = z9_N x y ∧
      (z9_D x y ≠ 0 → cexp (fadInt x (2 * π * z9_b x * y) c) = z9_Phi x y)) ∧
    (x.im < 0 → cexp (fadInt x (2 * π * z9_b x * y) c) * z9_D x⁻¹ y = z9_N x⁻¹ y ∧
      (z9_D x⁻¹ y ≠ 0 → cexp (fadInt x (2 * π * z9_b x * y) c) = z9_Phi x⁻¹ y)) := by
  refine ⟨fun hxi ↦ ?_, fun hxi ↦ ?_⟩
  · have h := fad_product_upper hxi hx hc hc1 hcx hy
    rw [← n33_D_eq hx, ← n33_N_eq] at h
    exact ⟨h, fun hD ↦ by rw [z9_Phi, ← h, mul_div_cancel_right₀ _ hD]⟩
  · have h := fad_product_lower hxi hx hc hc1 hcx hy
    rw [← n33_D_inv_eq hx, ← n33_N_inv_eq hx] at h
    exact ⟨h, fun hD ↦ by rw [z9_Phi, ← h, mul_div_cancel_right₀ _ hD]⟩

/-- **Lemma Φ (ii)** of v16 for `Re b² > 0`, without the inversion relation: Faddeev's integral
`Λ(w)` is holomorphic in `(x, w)` (`x = b²`), and `e^{Λ}` satisfies the two functional equations
`Φ_b(z − ib^{±1}/2) = (1 + e^{2πb^{±1}z})·Φ_b(z + ib^{±1}/2)`, which in the variable `w = 2πbz`
read `e^{Λ(w − πix)} = (1 + e^w)·e^{Λ(w + πix)}` and `e^{Λ(w − πi)} = (1 + e^{w/x})·e^{Λ(w + πi)}`.

Scope: `Re x > 0` (the text has `Re b > 0`), the contour `Im σ = c` with `0 < c < min(1,
Re(1/x))`; holomorphy in `(x, w)` on the domain `|Im w| < π(1 + Re x)` of the integral (in
place of analyticity in `b` for fixed `z`), the functional equations for `|Im w| < π`, resp.
`|Im w| < π·Re x`, where all four integrals converge. Not covered here: the inversion relation
with `Φ_b(0)² = e^{−t/24 + π²/(6t)}` and the meromorphic continuation in `z` (on the lines
`e^{−iδ}ℝ` these are `n29_Psi_inversion` and `n29_Psi`, without the value of `Φ_b(0)²`).
[formalises: v16 Lemma Φ (ii, Re b² > 0, analyticity and the functional equations)] -/
theorem n33_lemmaPhi_ii {c : ℝ} (hc : 0 < c) (hc1 : c < 1) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ fadInt p.1 p.2 c) (fadDom c) ∧
    (∀ x w : ℂ, 0 < x.re → c < (x⁻¹).re → |w.im| < π →
      cexp (fadInt x (w - π * I * x) c) = (1 + cexp w) * cexp (fadInt x (w + π * I * x) c)) ∧
    (∀ x w : ℂ, 0 < x.re → c < (x⁻¹).re → |w.im| < π * x.re →
      cexp (fadInt x (w - π * I) c) = (1 + cexp (w / x)) * cexp (fadInt x (w + π * I) c)) :=
  ⟨differentiableOn_fadInt hc hc1, fun _ _ hx hcx hw ↦ fadInt_exp_shift_x hx hc hc1 hcx hw,
    fun _ _ hx hcx hw ↦ fadInt_exp_shift_one hx hc hc1 hcx hw⟩

end MockTheta.N33
