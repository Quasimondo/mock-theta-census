module

public import MockTheta.N77AK5P410
public import QSeries.Analytic.SlitClosedForm
import Mathlib.Tactic

/-!
# v289 Lemma P410 (1) along arbitrary paths

The Green's-form integrals of Lemma P410 (1) do not depend on the path: for `z ∈ ℍ` the 1-form
`[u, r_z]` is closed on `ℍ` slit along the cut `{Re z + it : 0 < t ≤ Im z}` below `z`
(`Δu = u/4` termwise from Bessel's equation, `Δr_z = r_z/4` by direct computation), and the
general path-independence theorem `QSeries.Analytic.greenForm_slit_path_integral` turns the
vertical-ray formula `n77_ak5_P410_one` into the same formula along every path from `z` to
`i∞` in the slit half-plane; likewise for `[r_z, u]`, `z ∈ ℍ₋`, with the cut below `z̄`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N77

/-! ### `r_z` in coordinates: `r_z(x + iy) = (y/(AB))^{1/2}`, `A = τ − z`, `B = τ̄ − z` -/

/-- `A = τ − z` at `τ = x + iy`. -/
def n77_ak6_A (z : ℂ) (x y : ℝ) : ℂ := ((x : ℂ) - z.re) + I * ((y : ℂ) - z.im)

/-- `B = τ̄ − z` at `τ = x + iy`. -/
def n77_ak6_B (z : ℂ) (x y : ℝ) : ℂ := ((x : ℂ) - z.re) - I * ((y : ℂ) + z.im)

/-- `W = y/(AB)`, so that `r_z = W^{1/2}`. -/
def n77_ak6_W (z : ℂ) (x y : ℝ) : ℂ := (y : ℂ) / (n77_ak6_A z x y * n77_ak6_B z x y)

/-- `R = W^{1/2} = r_z(x + iy)`. -/
def n77_ak6_R (z : ℂ) (x y : ℝ) : ℂ := n77_ak6_W z x y ^ (1 / 2 : ℂ)

lemma n77_ak6_A_eq (z : ℂ) (x y : ℝ) : (x : ℂ) + y * I - z = n77_ak6_A z x y := by
  rw [n77_ak6_A]; apply Complex.ext <;> simp

lemma n77_ak6_B_eq (z : ℂ) (x y : ℝ) : conj ((x : ℂ) + y * I) - z = n77_ak6_B z x y := by
  rw [n77_ak6_B]; apply Complex.ext <;> simp; ring

lemma n77_ak6_r_eq (z : ℂ) (x y : ℝ) : n77_ak5_r z ((x : ℂ) + y * I) = n77_ak6_R z x y := by
  rw [n77_ak5_r, n77_ak6_R, n77_ak6_W, n77_ak6_A_eq, n77_ak6_B_eq]
  simp

lemma n77_ak6_AB_sub (z : ℂ) (x y : ℝ) : n77_ak6_A z x y - n77_ak6_B z x y = 2 * I * y := by
  rw [n77_ak6_A, n77_ak6_B]; ring

lemma n77_ak6_norm_A (z : ℂ) (x y : ℝ) : |y - z.im| ≤ ‖n77_ak6_A z x y‖ := by
  have h := abs_im_le_norm (n77_ak6_A z x y)
  simpa [n77_ak6_A] using h

lemma n77_ak6_norm_B (z : ℂ) (x y : ℝ) : |y + z.im| ≤ ‖n77_ak6_B z x y‖ := by
  have h := abs_im_le_norm (n77_ak6_B z x y)
  have e : |-z.im + -y| = |y + z.im| := by rw [← abs_neg]; ring_nf
  simpa [n77_ak6_B, e] using h

/-- The slit domain of `r_z`: `ℍ` minus the cut below `z` (or `z̄`). -/
abbrev n77_ak6_dom (z : ℂ) : Set (ℝ × ℝ) := slitDom z.re |z.im|

lemma n77_ak6_A_ne {z : ℂ} {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) : n77_ak6_A z x y ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [n77_ak6_A] at h1 h2
  have hb : |z.im| < y := hp.2 (by linarith)
  have : y = z.im := by linarith
  rw [this] at hb
  exact (lt_irrefl _ ((le_abs_self _).trans_lt hb))

lemma n77_ak6_B_ne {z : ℂ} {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) : n77_ak6_B z x y ≠ 0 := by
  intro h
  have h1 := congrArg Complex.re h
  have h2 := congrArg Complex.im h
  simp [n77_ak6_B] at h1 h2
  have hb : |z.im| < y := hp.2 (by linarith)
  have : y = -z.im := by linarith
  rw [this] at hb
  exact (lt_irrefl _ ((neg_le_abs _).trans_lt hb))

lemma n77_ak6_W_slit {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) :
    n77_ak6_W z x y ∈ slitPlane := by
  have hy : 0 < y := hp.1
  by_cases hx : x = z.re
  · have hb := hp.2 hx
    have hAB : n77_ak6_A z x y * n77_ak6_B z x y = (((y - z.im) * (y + z.im) : ℝ) : ℂ) := by
      rw [n77_ak6_A, n77_ak6_B, hx]; push_cast; ring_nf; rw [I_sq]; ring
    have hpos : 0 < (y - z.im) * (y + z.im) := by
      have h1 := le_abs_self z.im
      have h2 := neg_abs_le z.im
      apply mul_pos <;> linarith
    rw [n77_ak6_W, hAB, ← ofReal_div]
    exact ofReal_mem_slitPlane.2 (div_pos hy hpos)
  · refine Or.inr ?_
    have hA := n77_ak6_A_ne hp
    have hB := n77_ak6_B_ne hp
    set D := n77_ak6_A z x y * n77_ak6_B z x y
    have hD : D ≠ 0 := mul_ne_zero hA hB
    have hDim : D.im = -2 * z.im * (x - z.re) := by
      simp only [D, n77_ak6_A, n77_ak6_B, mul_im, sub_re, add_re, ofReal_re, mul_re, I_re,
        ofReal_im, I_im, sub_im, add_im, mul_im]; ring
    rw [n77_ak6_W, div_im]
    simp only [ofReal_im, zero_mul, zero_div, ofReal_re, zero_sub, ne_eq, neg_eq_zero]
    have hns : 0 < normSq D := normSq_pos.2 hD
    rw [hDim]
    have hxa : x - z.re ≠ 0 := sub_ne_zero.2 hx
    exact div_ne_zero (mul_ne_zero hy.ne' (mul_ne_zero (mul_ne_zero (by norm_num) hz) hxa))
      hns.ne'

/-! ### Derivatives of `W` and `R` -/

/-- `D = AB`. -/
def n77_ak6_D (z : ℂ) (x y : ℝ) : ℂ := n77_ak6_A z x y * n77_ak6_B z x y

/-- `X = A + B = ∂ₓD`. -/
def n77_ak6_X (z : ℂ) (x : ℝ) : ℂ := 2 * ((x : ℂ) - z.re) - 2 * I * z.im

lemma n77_ak6_W_eq (z : ℂ) (x y : ℝ) : n77_ak6_W z x y = (y : ℂ) / n77_ak6_D z x y := rfl

lemma n77_ak6_D_ne {z : ℂ} {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) : n77_ak6_D z x y ≠ 0 :=
  mul_ne_zero (n77_ak6_A_ne hp) (n77_ak6_B_ne hp)

lemma n77_ak6_X_sq (z : ℂ) (x y : ℝ) :
    n77_ak6_X z x ^ 2 = 4 * (n77_ak6_D z x y - (y : ℂ) ^ 2) := by
  simp only [n77_ak6_X, n77_ak6_D, n77_ak6_A, n77_ak6_B]
  have hI : I * I = -1 := I_mul_I
  linear_combination (4 * (y : ℂ) ^ 2) * hI

lemma n77_ak6_hasDerivAt_D_x (z : ℂ) (x y : ℝ) :
    HasDerivAt (fun x ↦ n77_ak6_D z x y) (n77_ak6_X z x) x := by
  have h1 := n77_ak5_hasDerivAt_ofReal x
  have h := ((h1.sub_const (z.re : ℂ)).add_const (I * ((y : ℂ) - z.im))).mul
    ((h1.sub_const (z.re : ℂ)).sub_const (I * ((y : ℂ) + z.im)))
  refine h.congr_deriv ?_
  simp only [n77_ak6_X]; ring

lemma n77_ak6_hasDerivAt_D_y (z : ℂ) (x y : ℝ) :
    HasDerivAt (fun y ↦ n77_ak6_D z x y) (2 * (y : ℂ)) y := by
  have h1 := n77_ak5_hasDerivAt_ofReal y
  have h := (((h1.sub_const (z.im : ℂ)).const_mul I).const_add ((x : ℂ) - z.re)).mul
    (((h1.add_const (z.im : ℂ)).const_mul I).const_sub ((x : ℂ) - z.re))
  refine h.congr_deriv ?_
  have hI : I * I = -1 := I_mul_I
  linear_combination (-2 * (y : ℂ)) * hI

lemma n77_ak6_hasDerivAt_X (z : ℂ) (x : ℝ) : HasDerivAt (fun x ↦ n77_ak6_X z x) 2 x := by
  have h := (((n77_ak5_hasDerivAt_ofReal x).sub_const (z.re : ℂ)).const_mul 2).sub_const
    (2 * I * z.im)
  exact h.congr_deriv (by ring)

/-- `∂ₓW`. -/
def n77_ak6_Wx (z : ℂ) (x y : ℝ) : ℂ := -(y : ℂ) * n77_ak6_X z x / n77_ak6_D z x y ^ 2
/-- `∂_yW`. -/
def n77_ak6_Wy (z : ℂ) (x y : ℝ) : ℂ :=
  (n77_ak6_D z x y - 2 * (y : ℂ) ^ 2) / n77_ak6_D z x y ^ 2
/-- `∂ₓ²W`. -/
def n77_ak6_Wxx (z : ℂ) (x y : ℝ) : ℂ :=
  -(y : ℂ) * (2 * n77_ak6_D z x y - 2 * n77_ak6_X z x ^ 2) / n77_ak6_D z x y ^ 3
/-- `∂ₓ∂_yW`. -/
def n77_ak6_Wxy (z : ℂ) (x y : ℝ) : ℂ :=
  -n77_ak6_X z x / n77_ak6_D z x y ^ 2 + 4 * (y : ℂ) ^ 2 * n77_ak6_X z x / n77_ak6_D z x y ^ 3
/-- `∂_y²W`. -/
def n77_ak6_Wyy (z : ℂ) (x y : ℝ) : ℂ := -2 * (y : ℂ) / n77_ak6_D z x y ^ 2 -
  4 * (y : ℂ) * (n77_ak6_D z x y - 2 * (y : ℂ) ^ 2) / n77_ak6_D z x y ^ 3

section WDeriv

variable {z : ℂ} {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z)
include hp

lemma n77_ak6_hasDerivAt_W_x : HasDerivAt (fun x ↦ n77_ak6_W z x y) (n77_ak6_Wx z x y) x := by
  have hD := n77_ak6_D_ne hp
  have h := (hasDerivAt_const x (y : ℂ)).div (n77_ak6_hasDerivAt_D_x z x y) hD
  refine h.congr_deriv ?_
  simp only [n77_ak6_Wx]
  ring

lemma n77_ak6_hasDerivAt_W_y : HasDerivAt (fun y ↦ n77_ak6_W z x y) (n77_ak6_Wy z x y) y := by
  have hD := n77_ak6_D_ne hp
  have h := (n77_ak5_hasDerivAt_ofReal y).div (n77_ak6_hasDerivAt_D_y z x y) hD
  refine h.congr_deriv ?_
  simp only [n77_ak6_Wy]
  field_simp

lemma n77_ak6_hasDerivAt_Wx_x :
    HasDerivAt (fun x ↦ n77_ak6_Wx z x y) (n77_ak6_Wxx z x y) x := by
  have hD := n77_ak6_D_ne hp
  have h := (((n77_ak6_hasDerivAt_X z x).const_mul (-(y : ℂ)))).div
    ((n77_ak6_hasDerivAt_D_x z x y).pow 2) (pow_ne_zero 2 hD)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Wxx, Pi.pow_apply]
  field_simp
  ring

lemma n77_ak6_hasDerivAt_Wx_y :
    HasDerivAt (fun y ↦ n77_ak6_Wx z x y) (n77_ak6_Wxy z x y) y := by
  have hD := n77_ak6_D_ne hp
  have h := ((n77_ak5_hasDerivAt_ofReal y).neg.mul_const (n77_ak6_X z x)).div
    ((n77_ak6_hasDerivAt_D_y z x y).pow 2) (pow_ne_zero 2 hD)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Wxy, Pi.pow_apply, Pi.neg_apply]
  field_simp
  ring

lemma n77_ak6_hasDerivAt_Wy_x :
    HasDerivAt (fun x ↦ n77_ak6_Wy z x y) (n77_ak6_Wxy z x y) x := by
  have hD := n77_ak6_D_ne hp
  have h := ((n77_ak6_hasDerivAt_D_x z x y).sub_const (2 * (y : ℂ) ^ 2)).div
    ((n77_ak6_hasDerivAt_D_x z x y).pow 2) (pow_ne_zero 2 hD)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Wxy, Pi.pow_apply]
  field_simp
  ring

lemma n77_ak6_hasDerivAt_Wy_y :
    HasDerivAt (fun y ↦ n77_ak6_Wy z x y) (n77_ak6_Wyy z x y) y := by
  have hD := n77_ak6_D_ne hp
  have h := ((n77_ak6_hasDerivAt_D_y z x y).sub (((n77_ak5_hasDerivAt_ofReal y).pow 2).const_mul
    2)).div ((n77_ak6_hasDerivAt_D_y z x y).pow 2) (pow_ne_zero 2 hD)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Wyy, Pi.pow_apply, Pi.sub_apply]
  field_simp
  ring

end WDeriv

/-! ### Derivatives of `R = W^{1/2}` -/

lemma n77_ak6_sqrt_mul_self {w : ℂ} (hw : w ≠ 0) : w ^ (1 / 2 : ℂ) * w ^ (1 / 2 : ℂ) = w := by
  rw [← cpow_add _ _ hw]; norm_num

lemma n77_ak6_hasDerivAt_sqrt {f : ℝ → ℂ} {f' : ℂ} {t : ℝ} (hf : HasDerivAt f f' t)
    (hs : f t ∈ slitPlane) :
    HasDerivAt (fun t ↦ f t ^ (1 / 2 : ℂ)) (f' / (2 * f t ^ (1 / 2 : ℂ))) t := by
  have hw := slitPlane_ne_zero hs
  have hss := n77_ak6_sqrt_mul_self hw
  have hs0 : f t ^ (1 / 2 : ℂ) ≠ 0 := fun h ↦ hw (by rw [← hss, h, zero_mul])
  have h := (hasStrictDerivAt_cpow_const (c := (1 / 2 : ℂ)) hs).hasDerivAt.comp t hf
  refine h.congr_deriv ?_
  rw [cpow_sub _ _ hw, cpow_one]
  generalize f t ^ (1 / 2 : ℂ) = r at *
  rw [← hss]
  field_simp

/-- `∂ₓR`. -/
def n77_ak6_Rx (z : ℂ) (x y : ℝ) : ℂ := n77_ak6_Wx z x y / (2 * n77_ak6_R z x y)
/-- `∂_yR`. -/
def n77_ak6_Ry (z : ℂ) (x y : ℝ) : ℂ := n77_ak6_Wy z x y / (2 * n77_ak6_R z x y)
/-- `∂ₓ²R`. -/
def n77_ak6_Rxx (z : ℂ) (x y : ℝ) : ℂ :=
  (n77_ak6_Wxx z x y - n77_ak6_Wx z x y ^ 2 / (2 * n77_ak6_W z x y)) / (2 * n77_ak6_R z x y)
/-- `∂ₓ∂_yR`. -/
def n77_ak6_Rxy (z : ℂ) (x y : ℝ) : ℂ :=
  (n77_ak6_Wxy z x y - n77_ak6_Wx z x y * n77_ak6_Wy z x y / (2 * n77_ak6_W z x y)) /
    (2 * n77_ak6_R z x y)
/-- `∂_y²R`. -/
def n77_ak6_Ryy (z : ℂ) (x y : ℝ) : ℂ :=
  (n77_ak6_Wyy z x y - n77_ak6_Wy z x y ^ 2 / (2 * n77_ak6_W z x y)) / (2 * n77_ak6_R z x y)

section RDeriv

variable {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z)
include hz hp

lemma n77_ak6_W_ne : n77_ak6_W z x y ≠ 0 := slitPlane_ne_zero (n77_ak6_W_slit hz hp)

lemma n77_ak6_RR : n77_ak6_R z x y * n77_ak6_R z x y = n77_ak6_W z x y :=
  n77_ak6_sqrt_mul_self (n77_ak6_W_ne hz hp)

lemma n77_ak6_R_ne : n77_ak6_R z x y ≠ 0 := fun h ↦
  n77_ak6_W_ne hz hp (by rw [← n77_ak6_RR hz hp, h, zero_mul])

lemma n77_ak6_hasDerivAt_R_x : HasDerivAt (fun x ↦ n77_ak6_R z x y) (n77_ak6_Rx z x y) x :=
  n77_ak6_hasDerivAt_sqrt (n77_ak6_hasDerivAt_W_x hp) (n77_ak6_W_slit hz hp)

lemma n77_ak6_hasDerivAt_R_y : HasDerivAt (fun y ↦ n77_ak6_R z x y) (n77_ak6_Ry z x y) y :=
  n77_ak6_hasDerivAt_sqrt (n77_ak6_hasDerivAt_W_y hp) (n77_ak6_W_slit hz hp)

lemma n77_ak6_hasDerivAt_Rx_x :
    HasDerivAt (fun x ↦ n77_ak6_Rx z x y) (n77_ak6_Rxx z x y) x := by
  have hR := n77_ak6_R_ne hz hp
  have h := (n77_ak6_hasDerivAt_Wx_x hp).div ((n77_ak6_hasDerivAt_R_x hz hp).const_mul 2)
    (mul_ne_zero two_ne_zero hR)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Rxx, n77_ak6_Rx]
  rw [← n77_ak6_RR hz hp]
  field_simp

lemma n77_ak6_hasDerivAt_Rx_y :
    HasDerivAt (fun y ↦ n77_ak6_Rx z x y) (n77_ak6_Rxy z x y) y := by
  have hR := n77_ak6_R_ne hz hp
  have h := (n77_ak6_hasDerivAt_Wx_y hp).div ((n77_ak6_hasDerivAt_R_y hz hp).const_mul 2)
    (mul_ne_zero two_ne_zero hR)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Rxy, n77_ak6_Ry]
  rw [← n77_ak6_RR hz hp]
  field_simp

lemma n77_ak6_hasDerivAt_Ry_x :
    HasDerivAt (fun x ↦ n77_ak6_Ry z x y) (n77_ak6_Rxy z x y) x := by
  have hR := n77_ak6_R_ne hz hp
  have h := (n77_ak6_hasDerivAt_Wy_x hp).div ((n77_ak6_hasDerivAt_R_x hz hp).const_mul 2)
    (mul_ne_zero two_ne_zero hR)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Rxy, n77_ak6_Rx]
  rw [← n77_ak6_RR hz hp]
  field_simp

lemma n77_ak6_hasDerivAt_Ry_y :
    HasDerivAt (fun y ↦ n77_ak6_Ry z x y) (n77_ak6_Ryy z x y) y := by
  have hR := n77_ak6_R_ne hz hp
  have h := (n77_ak6_hasDerivAt_Wy_y hp).div ((n77_ak6_hasDerivAt_R_y hz hp).const_mul 2)
    (mul_ne_zero two_ne_zero hR)
  refine h.congr_deriv ?_
  simp only [n77_ak6_Ryy, n77_ak6_Ry]
  rw [← n77_ak6_RR hz hp]
  field_simp

/-- **`Δ₀r_z = −r_z/(4y²)`**, i.e. `Δr_z = r_z/4` for the hyperbolic Laplacian. -/
lemma n77_ak6_R_laplace :
    n77_ak6_Rxx z x y + n77_ak6_Ryy z x y = -1 / (4 * (y : ℂ) ^ 2) * n77_ak6_R z x y := by
  have hR := n77_ak6_R_ne hz hp
  have hW := n77_ak6_W_ne hz hp
  have hD := n77_ak6_D_ne hp
  have hy : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.1.ne'
  have key : n77_ak6_Wxx z x y + n77_ak6_Wyy z x y -
      (n77_ak6_Wx z x y ^ 2 + n77_ak6_Wy z x y ^ 2) / (2 * n77_ak6_W z x y) =
      -n77_ak6_W z x y / (2 * (y : ℂ) ^ 2) := by
    have hX := n77_ak6_X_sq z x y
    simp only [n77_ak6_Wxx, n77_ak6_Wyy, n77_ak6_Wx, n77_ak6_Wy, n77_ak6_W_eq]
    field_simp
    linear_combination (3 * (y : ℂ) ^ 2) * hX
  have e : n77_ak6_Rxx z x y + n77_ak6_Ryy z x y = (n77_ak6_Wxx z x y + n77_ak6_Wyy z x y -
      (n77_ak6_Wx z x y ^ 2 + n77_ak6_Wy z x y ^ 2) / (2 * n77_ak6_W z x y)) /
        (2 * n77_ak6_R z x y) := by
    simp only [n77_ak6_Rxx, n77_ak6_Ryy]; ring
  rw [e, key, ← n77_ak6_RR hz hp]
  field_simp
  ring

end RDeriv

/-! ### Continuity of `R` and its partial derivatives on the slit domain -/

section RCont

variable {z : ℂ} (hz : z.im ≠ 0)

lemma n77_ak6_cont_D : Continuous fun p : ℝ × ℝ ↦ n77_ak6_D z p.1 p.2 := by
  simp only [n77_ak6_D, n77_ak6_A, n77_ak6_B]; fun_prop

lemma n77_ak6_cont_X : Continuous fun p : ℝ × ℝ ↦ n77_ak6_X z p.1 := by
  simp only [n77_ak6_X]; fun_prop

lemma n77_ak6_cont_W : ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_W z p.1 p.2) (n77_ak6_dom z) := by
  simp only [n77_ak6_W_eq]
  exact (by fun_prop : Continuous fun p : ℝ × ℝ ↦ ((p.2 : ℝ) : ℂ)).continuousOn.div
    n77_ak6_cont_D.continuousOn fun _ hp ↦ n77_ak6_D_ne hp

include hz in
lemma n77_ak6_cont_R : ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_R z p.1 p.2) (n77_ak6_dom z) :=
  n77_ak6_cont_W.cpow_const fun _ hp ↦ n77_ak6_W_slit hz hp

lemma n77_ak6_cont_Wx : ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Wx z p.1 p.2) (n77_ak6_dom z) := by
  simp only [n77_ak6_Wx]
  exact ContinuousOn.div (Continuous.continuousOn (by
      have h1 := n77_ak6_cont_X (z := z)
      have h2 := n77_ak6_cont_D (z := z)
      fun_prop)) ((n77_ak6_cont_D).pow 2).continuousOn
    fun _ hp ↦ pow_ne_zero 2 (n77_ak6_D_ne hp)

lemma n77_ak6_cont_Wy : ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Wy z p.1 p.2) (n77_ak6_dom z) := by
  simp only [n77_ak6_Wy]
  exact ContinuousOn.div (Continuous.continuousOn (by
      have h1 := n77_ak6_cont_X (z := z)
      have h2 := n77_ak6_cont_D (z := z)
      fun_prop)) ((n77_ak6_cont_D).pow 2).continuousOn
    fun _ hp ↦ pow_ne_zero 2 (n77_ak6_D_ne hp)

lemma n77_ak6_cont_Wxx :
    ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Wxx z p.1 p.2) (n77_ak6_dom z) := by
  simp only [n77_ak6_Wxx]
  exact ContinuousOn.div (Continuous.continuousOn (by
      have h1 := n77_ak6_cont_X (z := z)
      have h2 := n77_ak6_cont_D (z := z)
      fun_prop)) ((n77_ak6_cont_D).pow 3).continuousOn
    fun _ hp ↦ pow_ne_zero 3 (n77_ak6_D_ne hp)

lemma n77_ak6_cont_Wxy :
    ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Wxy z p.1 p.2) (n77_ak6_dom z) := by
  simp only [n77_ak6_Wxy]
  exact (ContinuousOn.div (Continuous.continuousOn (by
      have h1 := n77_ak6_cont_X (z := z)
      have h2 := n77_ak6_cont_D (z := z)
      fun_prop)) ((n77_ak6_cont_D).pow 2).continuousOn
    fun _ hp ↦ pow_ne_zero 2 (n77_ak6_D_ne hp)).add
    (ContinuousOn.div (Continuous.continuousOn (by
      have h1 := n77_ak6_cont_X (z := z)
      have h2 := n77_ak6_cont_D (z := z)
      fun_prop)) ((n77_ak6_cont_D).pow 3).continuousOn
    fun _ hp ↦ pow_ne_zero 3 (n77_ak6_D_ne hp))

include hz in
lemma n77_ak6_cont_Rx :
    ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Rx z p.1 p.2) (n77_ak6_dom z) :=
  n77_ak6_cont_Wx.div (continuousOn_const.mul (n77_ak6_cont_R hz)) fun _ hp ↦
    mul_ne_zero two_ne_zero (n77_ak6_R_ne hz hp)

include hz in
lemma n77_ak6_cont_Ry :
    ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Ry z p.1 p.2) (n77_ak6_dom z) :=
  n77_ak6_cont_Wy.div (continuousOn_const.mul (n77_ak6_cont_R hz)) fun _ hp ↦
    mul_ne_zero two_ne_zero (n77_ak6_R_ne hz hp)

include hz in
lemma n77_ak6_cont_Rxx :
    ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Rxx z p.1 p.2) (n77_ak6_dom z) :=
  (n77_ak6_cont_Wxx.sub ((n77_ak6_cont_Wx.pow 2).div (continuousOn_const.mul n77_ak6_cont_W)
    fun _ hp ↦ mul_ne_zero two_ne_zero (n77_ak6_W_ne hz hp))).div
    (continuousOn_const.mul (n77_ak6_cont_R hz)) fun _ hp ↦
      mul_ne_zero two_ne_zero (n77_ak6_R_ne hz hp)

include hz in
lemma n77_ak6_cont_Rxy :
    ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Rxy z p.1 p.2) (n77_ak6_dom z) :=
  (n77_ak6_cont_Wxy.sub ((n77_ak6_cont_Wx.mul n77_ak6_cont_Wy).div
    (continuousOn_const.mul n77_ak6_cont_W)
    fun _ hp ↦ mul_ne_zero two_ne_zero (n77_ak6_W_ne hz hp))).div
    (continuousOn_const.mul (n77_ak6_cont_R hz)) fun _ hp ↦
      mul_ne_zero two_ne_zero (n77_ak6_R_ne hz hp)

end RCont

/-! ### Series `Σ φ_n(y)e^{πinx/12}` and their partial derivatives -/

/-- `S_φ(x, y) = Σ_n φ_n(y)e^{πinx/12}`. -/
def n77_ak6_S (φ : ℤ → ℝ → ℂ) (x y : ℝ) : ℂ := ∑' n : ℤ, φ n y * cexp (π * I * n * (x : ℂ) / 12)

/-- The frequency factor `πin/12` of `∂ₓ`. -/
def n77_ak6_k (n : ℤ) : ℂ := π * I * n / 12

/-- The standard majorant `‖T(n)‖|n|ᵖe^{−(πy₁/12)|n|}`. -/
def n77_ak6_b (p : ℕ) (y₁ : ℝ) (n : ℤ) : ℝ :=
  ‖n77_ak2_T n‖ * |(n : ℝ)| ^ p * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))

/-- Locally uniform bound of the coefficients by the standard majorant. -/
def n77_ak6_LB (φ : ℤ → ℝ → ℂ) (p : ℕ) : Prop :=
  ∀ y₁ : ℝ, 0 < y₁ → ∀ y₂ : ℝ, ∃ A : ℝ, ∀ n t, y₁ ≤ t → t ≤ y₂ → ‖φ n t‖ ≤ A * n77_ak6_b p y₁ n

lemma n77_ak6_b_nonneg (p : ℕ) (y₁ : ℝ) (n : ℤ) : 0 ≤ n77_ak6_b p y₁ n := by
  rw [n77_ak6_b]; positivity

lemma n77_ak6_b_summable (p : ℕ) {y₁ : ℝ} (hy : 0 < y₁) : Summable (n77_ak6_b p y₁) :=
  n77_ak5_summable p (by positivity)

lemma n77_ak6_b_mono (p : ℕ) (y₁ : ℝ) (n : ℤ) : n77_ak6_b p y₁ n ≤ n77_ak6_b (p + 1) y₁ n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [n77_ak6_b, n77_ak5_T_zero]
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  simp only [n77_ak6_b, pow_succ]
  have := norm_nonneg (n77_ak2_T n)
  have : 0 ≤ |(n : ℝ)| ^ p := by positivity
  have := Real.exp_pos (-(π * y₁ / 12 * |(n : ℝ)|))
  gcongr
  nlinarith

lemma n77_ak6_norm_k (n : ℤ) : ‖n77_ak6_k n‖ = π / 12 * |(n : ℝ)| := by
  rw [n77_ak6_k, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I,
    Complex.norm_intCast]
  simp [abs_of_pos Real.pi_pos]
  ring

lemma n77_ak6_LB_succ {φ : ℤ → ℝ → ℂ} {p : ℕ} (h : n77_ak6_LB φ p) : n77_ak6_LB φ (p + 1) := by
  intro y₁ hy₁ y₂
  obtain ⟨A, hA⟩ := h y₁ hy₁ y₂
  refine ⟨|A|, fun n t h1 h2 ↦ (hA n t h1 h2).trans ?_⟩
  exact mul_le_mul (le_abs_self A) (n77_ak6_b_mono p y₁ n) (n77_ak6_b_nonneg _ _ _)
    (abs_nonneg A)

lemma n77_ak6_LB_mul_k {φ : ℤ → ℝ → ℂ} {p : ℕ} (h : n77_ak6_LB φ p) :
    n77_ak6_LB (fun n y ↦ φ n y * n77_ak6_k n) (p + 1) := by
  intro y₁ hy₁ y₂
  obtain ⟨A, hA⟩ := h y₁ hy₁ y₂
  refine ⟨A * (π / 12), fun n t h1 h2 ↦ ?_⟩
  rw [norm_mul, n77_ak6_norm_k]
  have hb : n77_ak6_b p y₁ n * |(n : ℝ)| = n77_ak6_b (p + 1) y₁ n := by
    simp only [n77_ak6_b, pow_succ]; ring
  calc ‖φ n t‖ * (π / 12 * |(n : ℝ)|) ≤ A * n77_ak6_b p y₁ n * (π / 12 * |(n : ℝ)|) := by
        gcongr; exact hA n t h1 h2
    _ = A * (π / 12) * n77_ak6_b (p + 1) y₁ n := by rw [← hb]; ring

lemma n77_ak6_LB_add {φ ψ : ℤ → ℝ → ℂ} {p : ℕ} (hφ : n77_ak6_LB φ p) (hψ : n77_ak6_LB ψ p) :
    n77_ak6_LB (fun n y ↦ φ n y + ψ n y) p := by
  intro y₁ hy₁ y₂
  obtain ⟨A, hA⟩ := hφ y₁ hy₁ y₂
  obtain ⟨B, hB⟩ := hψ y₁ hy₁ y₂
  exact ⟨A + B, fun n t h1 h2 ↦ (norm_add_le _ _).trans
    ((add_le_add (hA n t h1 h2) (hB n t h1 h2)).trans_eq (by ring))⟩

lemma n77_ak6_norm_e (n : ℤ) (x : ℝ) : ‖cexp (π * I * n * (x : ℂ) / 12)‖ = 1 :=
  n77_ak5_norm_e n x

lemma n77_ak6_S_summable {φ : ℤ → ℝ → ℂ} {p : ℕ} (h : n77_ak6_LB φ p) (x : ℝ) {y : ℝ}
    (hy : 0 < y) : Summable fun n ↦ φ n y * cexp (π * I * n * (x : ℂ) / 12) := by
  obtain ⟨A, hA⟩ := h y hy y
  refine Summable.of_norm_bounded ((n77_ak6_b_summable p hy).mul_left A) fun n ↦ ?_
  rw [norm_mul, n77_ak6_norm_e, mul_one]
  exact hA n y le_rfl le_rfl

/-- `∂ₓS_φ = S_{φ·πin/12}`. -/
lemma n77_ak6_S_hasDerivAt_x {φ : ℤ → ℝ → ℂ} {p : ℕ} (h : n77_ak6_LB φ p) (x : ℝ) {y : ℝ}
    (hy : 0 < y) :
    HasDerivAt (fun x ↦ n77_ak6_S φ x y) (n77_ak6_S (fun n y ↦ φ n y * n77_ak6_k n) x y) x := by
  obtain ⟨A, hA⟩ := n77_ak6_LB_mul_k h y hy y
  have hterm : ∀ (n : ℤ) (t : ℝ), HasDerivAt (fun t : ℝ ↦ φ n y * cexp (π * I * n * (t : ℂ) / 12))
      (φ n y * n77_ak6_k n * cexp (π * I * n * (t : ℂ) / 12)) t := by
    intro n t
    have h2 := (((n77_ak5_hasDerivAt_ofReal t).const_mul (π * I * n)).div_const 12).cexp
    refine (h2.const_mul (φ n y)).congr_deriv ?_
    simp only [n77_ak6_k]; ring
  refine hasDerivAt_tsum ((n77_ak6_b_summable (p + 1) hy).mul_left A) hterm (fun n t ↦ ?_)
    (n77_ak6_S_summable h 0 hy) x
  rw [norm_mul, n77_ak6_norm_e, mul_one]
  exact hA n y le_rfl le_rfl

/-- `∂_yS_φ = S_ψ` when `∂_yφ_n = ψ_n`. -/
lemma n77_ak6_S_hasDerivAt_y {φ ψ : ℤ → ℝ → ℂ} {p q : ℕ} (hφ : n77_ak6_LB φ p)
    (hψ : n77_ak6_LB ψ q) (hd : ∀ n t, 0 < t → HasDerivAt (φ n) (ψ n t) t) (x : ℝ) {y : ℝ}
    (hy : 0 < y) : HasDerivAt (fun y ↦ n77_ak6_S φ x y) (n77_ak6_S ψ x y) y := by
  obtain ⟨A, hA⟩ := hψ (y / 2) (half_pos hy) (2 * y)
  have hmem : ∀ t ∈ Ioo (y / 2) (2 * y), y / 2 ≤ t ∧ t ≤ 2 * y := fun t ht ↦ ⟨ht.1.le, ht.2.le⟩
  have hy0 : y ∈ Ioo (y / 2) (2 * y) := ⟨by linarith, by linarith⟩
  refine hasDerivAt_tsum_of_isPreconnected (g := fun n y ↦ φ n y * cexp (π * I * n * (x : ℂ) / 12))
    (g' := fun n y ↦ ψ n y * cexp (π * I * n * (x : ℂ) / 12))
    ((n77_ak6_b_summable q (half_pos hy)).mul_left A)
    isOpen_Ioo isPreconnected_Ioo (fun n t ht ↦ ?_) (fun n t ht ↦ ?_) hy0
    (n77_ak6_S_summable hφ x hy) hy0
  · exact (hd n t (by linarith [ht.1])).mul_const _
  · rw [norm_mul, n77_ak6_norm_e, mul_one]
    exact hA n t (hmem t ht).1 (hmem t ht).2

/-- `S_φ` is continuous on `ℍ` (as a function of `(x, y)`). -/
lemma n77_ak6_S_continuousOn {φ : ℤ → ℝ → ℂ} {p : ℕ} (h : n77_ak6_LB φ p)
    (hc : ∀ n, ContinuousOn (φ n) (Ioi 0)) :
    ContinuousOn (fun q : ℝ × ℝ ↦ n77_ak6_S φ q.1 q.2) {q | 0 < q.2} := by
  intro q hq
  have hq2 : 0 < q.2 := hq
  set V := {q' : ℝ × ℝ | q.2 / 2 < q'.2 ∧ q'.2 < 2 * q.2}
  have hV : IsOpen V := (isOpen_lt continuous_const continuous_snd).inter
    (isOpen_lt continuous_snd continuous_const)
  have hqV : q ∈ V := ⟨by linarith, by linarith⟩
  obtain ⟨A, hA⟩ := h (q.2 / 2) (half_pos hq2) (2 * q.2)
  have hcont : ContinuousOn (fun q' : ℝ × ℝ ↦ n77_ak6_S φ q'.1 q'.2) V := by
    refine continuousOn_tsum (fun n ↦ ?_) ((n77_ak6_b_summable p (half_pos hq2)).mul_left A)
      (fun n q' hq' ↦ ?_)
    · refine ContinuousOn.mul ?_ (Continuous.continuousOn (by fun_prop))
      exact (hc n).comp continuous_snd.continuousOn fun q' hq' ↦
        (show 0 < q'.2 by linarith [hq'.1])
    · rw [norm_mul, n77_ak6_norm_e, mul_one]
      exact hA n q'.2 hq'.1.le hq'.2.le
  exact (hcont.continuousAt (hV.mem_nhds hqV)).continuousWithinAt

/-! ### The coefficients of `u` and of its partial derivatives -/

/-- `T(n)√y K₀(α_n y)` (`u`). -/
def n77_ak6_c0 (n : ℤ) (y : ℝ) : ℂ := n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ)
/-- `∂ₓ` coefficient. -/
def n77_ak6_c1 (n : ℤ) (y : ℝ) : ℂ := n77_ak6_c0 n y * n77_ak6_k n
/-- `∂ₓ²` coefficient. -/
def n77_ak6_c2 (n : ℤ) (y : ℝ) : ℂ := n77_ak6_c1 n y * n77_ak6_k n
/-- `∂_y` coefficient. -/
def n77_ak6_d0 (n : ℤ) (y : ℝ) : ℂ := n77_ak2_T n * (sqrtK0D (n77_ak5_al n) y : ℂ)
/-- `∂ₓ∂_y` coefficient. -/
def n77_ak6_d1 (n : ℤ) (y : ℝ) : ℂ := n77_ak6_d0 n y * n77_ak6_k n
/-- `∂_y²` coefficient (Bessel's equation). -/
def n77_ak6_d2 (n : ℤ) (y : ℝ) : ℂ :=
  n77_ak2_T n * (((n77_ak5_al n ^ 2 - 1 / (4 * y ^ 2)) * sqrtK0 (n77_ak5_al n) y : ℝ) : ℂ)

lemma n77_ak6_LB_c0 : n77_ak6_LB n77_ak6_c0 0 := by
  intro y₁ hy₁ y₂
  refine ⟨√y₂ * (Real.exp (π / 12 * y₁) * coshMoment 0 (π / 12 * y₁)), fun n t h1 h2 ↦ ?_⟩
  rw [n77_ak6_c0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact n77_ak5_sqrtK0_bound hy₁ h1 h2 n

lemma n77_ak6_LB_d0 : n77_ak6_LB n77_ak6_d0 1 := by
  intro y₁ hy₁ y₂
  set A := (2 * √y₁)⁻¹ * (Real.exp (π / 12 * y₁) * coshMoment 0 (π / 12 * y₁))
  set B := π / 12 * √y₂ * (Real.exp (π / 12 * y₁) * coshMoment 1 (π / 12 * y₁))
  have hA : 0 ≤ A := by have := coshMoment_nonneg 0 (π / 12 * y₁); positivity
  refine ⟨A + B, fun n t h1 h2 ↦ ?_⟩
  rw [n77_ak6_d0, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hb : ‖n77_ak2_T n‖ * |sqrtK0D (n77_ak5_al n) t| ≤
      A * n77_ak6_b 0 y₁ n + B * n77_ak6_b 1 y₁ n := n77_ak5_sqrtK0D_bound hy₁ h1 h2 n
  have := mul_le_mul_of_nonneg_left (n77_ak6_b_mono 0 y₁ n) hA
  rw [zero_add] at this
  linarith

lemma n77_ak6_LB_d2 : n77_ak6_LB n77_ak6_d2 2 := by
  intro y₁ hy₁ y₂
  set C := √y₂ * (Real.exp (π / 12 * y₁) * coshMoment 0 (π / 12 * y₁))
  have hC : 0 ≤ C := by have := coshMoment_nonneg 0 (π / 12 * y₁); positivity
  refine ⟨C * (π / 12) ^ 2 + C * (1 / (4 * y₁ ^ 2)), fun n t h1 h2 ↦ ?_⟩
  have ht : 0 < t := hy₁.trans_le h1
  rw [n77_ak6_d2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hb := n77_ak5_sqrtK0_bound hy₁ h1 h2 n
  have hal : |n77_ak5_al n ^ 2 - 1 / (4 * t ^ 2)| ≤ (π / 12) ^ 2 * |(n : ℝ)| ^ 2 +
      1 / (4 * y₁ ^ 2) := by
    refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) ?_)
    · rw [n77_ak5_al, abs_of_nonneg (by positivity)]; ring
    · rw [abs_of_pos (by positivity)]
      gcongr
  have h0 := n77_ak6_b_mono 0 y₁ n
  have h1' := n77_ak6_b_mono 1 y₁ n
  have hb0 := n77_ak6_b_nonneg 0 y₁ n
  simp only [n77_ak6_b, zero_add, pow_zero, mul_one] at hb h0 h1' hb0 ⊢
  have hT := norm_nonneg (n77_ak2_T n)
  have hS := abs_nonneg (sqrtK0 (n77_ak5_al n) t)
  have hE := Real.exp_pos (-(π * y₁ / 12 * |(n : ℝ)|))
  have e2 : ‖n77_ak2_T n‖ * |(n : ℝ)| ^ 2 * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|)) =
      ‖n77_ak2_T n‖ * |(n : ℝ)| ^ (1 + 1) * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|)) := by
    norm_num
  calc ‖n77_ak2_T n‖ * (|n77_ak5_al n ^ 2 - 1 / (4 * t ^ 2)| * |sqrtK0 (n77_ak5_al n) t|)
      ≤ ‖n77_ak2_T n‖ * (((π / 12) ^ 2 * |(n : ℝ)| ^ 2 + 1 / (4 * y₁ ^ 2)) *
          |sqrtK0 (n77_ak5_al n) t|) := by gcongr
    _ = ((π / 12) ^ 2 * |(n : ℝ)| ^ 2 + 1 / (4 * y₁ ^ 2)) *
          (‖n77_ak2_T n‖ * |sqrtK0 (n77_ak5_al n) t|) := by ring
    _ ≤ ((π / 12) ^ 2 * |(n : ℝ)| ^ 2 + 1 / (4 * y₁ ^ 2)) *
          (C * (‖n77_ak2_T n‖ * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|)))) := by gcongr
    _ = C * (π / 12) ^ 2 * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 2 *
          Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) + C * (1 / (4 * y₁ ^ 2)) *
          (‖n77_ak2_T n‖ * Real.exp (-(π * y₁ / 12 * |(n : ℝ)|))) := by ring
    _ ≤ _ := by
        have : 0 ≤ C * (1 / (4 * y₁ ^ 2)) := by positivity
        rw [e2] at *
        nlinarith

lemma n77_ak6_LB_c1 : n77_ak6_LB n77_ak6_c1 1 := n77_ak6_LB_mul_k n77_ak6_LB_c0
lemma n77_ak6_LB_c2 : n77_ak6_LB n77_ak6_c2 2 := n77_ak6_LB_mul_k n77_ak6_LB_c1
lemma n77_ak6_LB_d1 : n77_ak6_LB n77_ak6_d1 2 := n77_ak6_LB_mul_k n77_ak6_LB_d0

lemma n77_ak6_hasDerivAt_c0 (n : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (n77_ak6_c0 n) (n77_ak6_d0 n t) t := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : n77_ak6_c0 0 = fun _ ↦ 0 := by funext _; simp [n77_ak6_c0, n77_ak5_T_zero]
    rw [h0]; simpa [n77_ak6_d0, n77_ak5_T_zero] using hasDerivAt_const t (0 : ℂ)
  exact (hasDerivAt_sqrtK0 (n77_ak5_al_pos hn) ht).ofReal_comp.const_mul _

lemma n77_ak6_hasDerivAt_c1 (n : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (n77_ak6_c1 n) (n77_ak6_d1 n t) t :=
  (n77_ak6_hasDerivAt_c0 n ht).mul_const _

lemma n77_ak6_hasDerivAt_d0 (n : ℤ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (n77_ak6_d0 n) (n77_ak6_d2 n t) t := by
  rcases eq_or_ne n 0 with rfl | hn
  · have h0 : n77_ak6_d0 0 = fun _ ↦ 0 := by funext _; simp [n77_ak6_d0, n77_ak5_T_zero]
    rw [h0]; simpa [n77_ak6_d2, n77_ak5_T_zero] using hasDerivAt_const t (0 : ℂ)
  exact (hasDerivAt_sqrtK0D (n77_ak5_al_pos hn) ht).ofReal_comp.const_mul _

lemma n77_ak6_cont_c0 (n : ℤ) : ContinuousOn (n77_ak6_c0 n) (Ioi 0) := fun _ ht ↦
  (n77_ak6_hasDerivAt_c0 n ht).continuousAt.continuousWithinAt

lemma n77_ak6_cont_c1 (n : ℤ) : ContinuousOn (n77_ak6_c1 n) (Ioi 0) := fun _ ht ↦
  (n77_ak6_hasDerivAt_c1 n ht).continuousAt.continuousWithinAt

lemma n77_ak6_cont_c2 (n : ℤ) : ContinuousOn (n77_ak6_c2 n) (Ioi 0) :=
  (n77_ak6_cont_c1 n).mul continuousOn_const

lemma n77_ak6_cont_d0 (n : ℤ) : ContinuousOn (n77_ak6_d0 n) (Ioi 0) := fun _ ht ↦
  (n77_ak6_hasDerivAt_d0 n ht).continuousAt.continuousWithinAt

lemma n77_ak6_cont_d1 (n : ℤ) : ContinuousOn (n77_ak6_d1 n) (Ioi 0) :=
  (n77_ak6_cont_d0 n).mul continuousOn_const

/-- **`Δ₀u = −u/(4y²)`** termwise, i.e. `Δu = u/4`. -/
lemma n77_ak6_u_laplace (x : ℝ) {y : ℝ} (hy : 0 < y) :
    n77_ak6_S n77_ak6_c2 x y + n77_ak6_S n77_ak6_d2 x y =
      -1 / (4 * (y : ℂ) ^ 2) * n77_ak6_S n77_ak6_c0 x y := by
  rw [n77_ak6_S, n77_ak6_S, n77_ak6_S, ← (n77_ak6_S_summable n77_ak6_LB_c2 x hy).tsum_add
    (n77_ak6_S_summable (n77_ak6_LB_succ n77_ak6_LB_d2) x hy |>.congr fun _ ↦ rfl),
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hk : n77_ak6_k n * n77_ak6_k n = -((n77_ak5_al n : ℝ) : ℂ) ^ 2 := by
    have h2 : (n77_ak5_al n) ^ 2 = (π * n / 12) ^ 2 := by
      rw [n77_ak5_al, div_pow, mul_pow, sq_abs, div_pow, mul_pow]
    rw [← ofReal_pow, h2, n77_ak6_k]
    have hI : I * I = -1 := I_mul_I
    push_cast
    linear_combination ((π : ℂ) * n / 12) ^ 2 * hI
  have hy' : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hy.ne'
  simp only [n77_ak6_c2, n77_ak6_c1, n77_ak6_c0, n77_ak6_d2]
  push_cast
  linear_combination (n77_ak2_T n * (sqrtK0 (n77_ak5_al n) y : ℂ) *
    cexp (π * I * n * (x : ℂ) / 12)) * hk

/-! ### From the coordinate functions to `n77_ak5_dx`, `n77_ak5_dy` -/

lemma n77_ak6_dx_eq {F : ℂ → ℂ} {G : ℝ → ℝ → ℂ} (hFG : ∀ x y : ℝ, F ((x : ℂ) + y * I) = G x y)
    {x y : ℝ} {d : ℂ} (h : HasDerivAt (fun x ↦ G x y) d x) :
    n77_ak5_dx F ((x : ℂ) + y * I) = d := by
  have e : (fun t : ℝ ↦ F ((x : ℂ) + y * I + t)) = fun t ↦ G (x + t) y := funext fun t ↦ by
    rw [← hFG]; congr 1; push_cast; ring
  rw [n77_ak5_dx, e]
  exact (HasDerivAt.comp_const_add x 0 (by rwa [add_zero])).deriv

lemma n77_ak6_dy_eq {F : ℂ → ℂ} {G : ℝ → ℝ → ℂ} (hFG : ∀ x y : ℝ, F ((x : ℂ) + y * I) = G x y)
    {x y : ℝ} {d : ℂ} (h : HasDerivAt (fun y ↦ G x y) d y) :
    n77_ak5_dy F ((x : ℂ) + y * I) = d := by
  have e : (fun t : ℝ ↦ F ((x : ℂ) + y * I + t * I)) = fun t ↦ G x (y + t) := funext fun t ↦ by
    rw [← hFG]; congr 1; push_cast; ring
  rw [n77_ak5_dy, e]
  exact (HasDerivAt.comp_const_add y 0 (f := fun y ↦ G x y) (by rwa [add_zero])).deriv

lemma n77_ak6_u_eq (x y : ℝ) : n77_ak5_u ((x : ℂ) + y * I) = n77_ak6_S n77_ak6_c0 x y := by
  rw [n77_ak5_u_val]; rfl

lemma n77_ak6_dx_u {x y : ℝ} (hy : 0 < y) :
    n77_ak5_dx n77_ak5_u ((x : ℂ) + y * I) = n77_ak6_S n77_ak6_c1 x y :=
  n77_ak6_dx_eq n77_ak6_u_eq (n77_ak6_S_hasDerivAt_x n77_ak6_LB_c0 x hy)

lemma n77_ak6_dy_u {x y : ℝ} (hy : 0 < y) :
    n77_ak5_dy n77_ak5_u ((x : ℂ) + y * I) = n77_ak6_S n77_ak6_d0 x y :=
  n77_ak6_dy_eq n77_ak6_u_eq (n77_ak6_S_hasDerivAt_y n77_ak6_LB_c0 n77_ak6_LB_d0
    (fun n _ ht ↦ n77_ak6_hasDerivAt_c0 n ht) x hy)

lemma n77_ak6_dx_r {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) :
    n77_ak5_dx (n77_ak5_r z) ((x : ℂ) + y * I) = n77_ak6_Rx z x y :=
  n77_ak6_dx_eq (n77_ak6_r_eq z) (n77_ak6_hasDerivAt_R_x hz hp)

lemma n77_ak6_dy_r {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) :
    n77_ak5_dy (n77_ak5_r z) ((x : ℂ) + y * I) = n77_ak6_Ry z x y :=
  n77_ak6_dy_eq (n77_ak6_r_eq z) (n77_ak6_hasDerivAt_R_y hz hp)

/-- The Green's-form integrand `[u, r_z](v)` at `w` in terms of the coordinate functions. -/
lemma n77_ak6_integrand_upper {z : ℂ} (hz : z.im ≠ 0) {w : ℂ}
    (hw : (w.re, w.im) ∈ n77_ak6_dom z) (v : ℂ) :
    n77_ak5_dt n77_ak5_u w * n77_ak5_r z w * v +
        n77_ak5_u w * n77_ak5_dtb (n77_ak5_r z) w * conj v =
      (v.re : ℂ) * greenP (n77_ak6_S n77_ak6_c0 w.re w.im) (n77_ak6_S n77_ak6_c1 w.re w.im)
        (n77_ak6_S n77_ak6_d0 w.re w.im) (n77_ak6_R z w.re w.im) (n77_ak6_Rx z w.re w.im)
        (n77_ak6_Ry z w.re w.im) +
      (v.im : ℂ) * greenQ (n77_ak6_S n77_ak6_c0 w.re w.im) (n77_ak6_S n77_ak6_c1 w.re w.im)
        (n77_ak6_S n77_ak6_d0 w.re w.im) (n77_ak6_R z w.re w.im) (n77_ak6_Rx z w.re w.im)
        (n77_ak6_Ry z w.re w.im) := by
  rw [← greenP_greenQ_apply]
  have hw' : w = (w.re : ℂ) + w.im * I := (re_add_im w).symm
  simp only [n77_ak5_dt, n77_ak5_dtb]
  rw [hw', n77_ak6_dx_u hw.1, n77_ak6_dy_u hw.1, n77_ak6_u_eq, n77_ak6_r_eq,
    n77_ak6_dx_r hz hw, n77_ak6_dy_r hz hw]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]

/-- The Green's-form integrand `[r_z, u](v)` at `w` in terms of the coordinate functions. -/
lemma n77_ak6_integrand_lower {z : ℂ} (hz : z.im ≠ 0) {w : ℂ}
    (hw : (w.re, w.im) ∈ n77_ak6_dom z) (v : ℂ) :
    n77_ak5_dt (n77_ak5_r z) w * n77_ak5_u w * v +
        n77_ak5_r z w * n77_ak5_dtb n77_ak5_u w * conj v =
      (v.re : ℂ) * greenP (n77_ak6_R z w.re w.im) (n77_ak6_Rx z w.re w.im)
        (n77_ak6_Ry z w.re w.im) (n77_ak6_S n77_ak6_c0 w.re w.im) (n77_ak6_S n77_ak6_c1 w.re w.im)
        (n77_ak6_S n77_ak6_d0 w.re w.im) +
      (v.im : ℂ) * greenQ (n77_ak6_R z w.re w.im) (n77_ak6_Rx z w.re w.im)
        (n77_ak6_Ry z w.re w.im) (n77_ak6_S n77_ak6_c0 w.re w.im) (n77_ak6_S n77_ak6_c1 w.re w.im)
        (n77_ak6_S n77_ak6_d0 w.re w.im) := by
  rw [← greenP_greenQ_apply]
  have hw' : w = (w.re : ℂ) + w.im * I := (re_add_im w).symm
  simp only [n77_ak5_dt, n77_ak5_dtb]
  rw [hw', n77_ak6_dx_u hw.1, n77_ak6_dy_u hw.1, n77_ak6_u_eq, n77_ak6_r_eq,
    n77_ak6_dx_r hz hw, n77_ak6_dy_r hz hw]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]

/-! ### Decay of `u`, `∂ₓu`, `∂_yu` as `y → ∞`, uniformly in `x` -/

lemma n77_ak6_S_norm_le {φ : ℤ → ℝ → ℂ} {v : ℤ → ℝ} (hv : Summable v) {t : ℝ}
    (h : ∀ n, ‖φ n t‖ ≤ v n) (x : ℝ) : ‖n77_ak6_S φ x t‖ ≤ ∑' n, v n := by
  have hs : Summable fun n ↦ ‖φ n t * cexp (π * I * n * (x : ℂ) / 12)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ by
      rw [norm_mul, n77_ak6_norm_e, mul_one]; exact h n) hv
  refine (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n ↦ ?_) hv)
  rw [norm_mul, n77_ak6_norm_e, mul_one]; exact h n

lemma n77_ak6_K_decay (j : ℕ) (n : ℤ) {t : ℝ} (ht : 1 ≤ t) :
    ‖n77_ak2_T n‖ * coshMoment j (n77_ak5_al n * t) ≤
      Real.exp (π / 12) * coshMoment j (π / 12) * Real.exp (-(π * t / 24)) *
        n77_ak6_b 0 (1 / 2) n := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [n77_ak5_T_zero, norm_zero, zero_mul]
    have := n77_ak6_b_nonneg 0 (1 / 2) 0
    have := coshMoment_nonneg j (π / 12)
    positivity
  have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  have hal : n77_ak5_al n * t = π / 12 * (|(n : ℝ)| * t) := by rw [n77_ak5_al]; ring
  have hs : 0 < π / 12 := by positivity
  have hst : π / 12 ≤ n77_ak5_al n * t := by
    rw [hal]; have : 1 ≤ |(n : ℝ)| * t := by nlinarith
    nlinarith
  have h := coshMoment_le_exp j hs hst
  have hexp : Real.exp (-(n77_ak5_al n * t - π / 12)) ≤
      Real.exp (π / 12) * Real.exp (-(π * t / 24)) *
        Real.exp (-(π * (1 / 2) / 12 * |(n : ℝ)|)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    rw [hal]
    have : (|(n : ℝ)| + t) / 2 ≤ |(n : ℝ)| * t := by nlinarith
    nlinarith [Real.pi_pos]
  have hT := norm_nonneg (n77_ak2_T n)
  have hK := coshMoment_nonneg j (π / 12)
  calc ‖n77_ak2_T n‖ * coshMoment j (n77_ak5_al n * t)
      ≤ ‖n77_ak2_T n‖ * (Real.exp (-(n77_ak5_al n * t - π / 12)) * coshMoment j (π / 12)) := by
        gcongr
    _ ≤ ‖n77_ak2_T n‖ * ((Real.exp (π / 12) * Real.exp (-(π * t / 24)) *
          Real.exp (-(π * (1 / 2) / 12 * |(n : ℝ)|))) * coshMoment j (π / 12)) := by gcongr
    _ = _ := by simp only [n77_ak6_b, pow_zero, mul_one]; ring

/-- `‖u‖ + ‖∂ₓu‖ + ‖∂_yu‖ → 0` as `y → ∞`, uniformly in `x`. -/
lemma n77_ak6_u_decay (ε : ℝ) (hε : 0 < ε) : ∃ Y, 1 ≤ Y ∧ ∀ x y : ℝ, Y ≤ y →
    ‖n77_ak6_S n77_ak6_c0 x y‖ + ‖n77_ak6_S n77_ak6_c1 x y‖ + ‖n77_ak6_S n77_ak6_d0 x y‖ ≤ ε := by
  set K0 := Real.exp (π / 12) * coshMoment 0 (π / 12)
  set K1 := Real.exp (π / 12) * coshMoment 1 (π / 12)
  have hK0 : 0 ≤ K0 := by have := coshMoment_nonneg 0 (π / 12); positivity
  have hK1 : 0 ≤ K1 := by have := coshMoment_nonneg 1 (π / 12); positivity
  set v : ℤ → ℝ := fun n ↦ (K0 + K0 * (π / 12) + K0 / 2) * n77_ak6_b 1 (1 / 2) n +
    K1 * (π / 12) * n77_ak6_b 1 (1 / 2) n
  have hv : Summable v := (((n77_ak6_b_summable 1 (by norm_num)).mul_left _)).add
    ((n77_ak6_b_summable 1 (by norm_num)).mul_left _)
  set M := ∑' n, v n
  have hlim := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) (π / 24) (by positivity)
  obtain ⟨Y₀, hY₀⟩ := (Metric.tendsto_atTop.1 hlim) (ε / (|M| + 1)) (by positivity)
  refine ⟨max Y₀ 1, le_max_right _ _, fun x y hy ↦ ?_⟩
  have hy1 : 1 ≤ y := le_trans (le_max_right _ _) hy
  have hy0 : 0 < y := by linarith
  set h := y ^ (1 / 2 : ℝ) * Real.exp (-(π / 24) * y)
  have hh0 : 0 ≤ h := by positivity
  have hhε : h * (|M| + 1) ≤ ε := by
    have := hY₀ y (le_trans (le_max_left _ _) hy)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hh0] at this
    rw [lt_div_iff₀ (by positivity)] at this
    exact this.le
  have hsq : √y = y ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow y
  have hexp : Real.exp (-(π * y / 24)) = Real.exp (-(π / 24) * y) := by ring_nf
  have hb1 : ∀ n : ℤ, n77_ak6_b 0 (1 / 2) n * |(n : ℝ)| = n77_ak6_b 1 (1 / 2) n := fun n ↦ by
    simp only [n77_ak6_b]; ring
  -- termwise bounds
  have hc0 : ∀ n, ‖n77_ak6_c0 n y‖ ≤ h * (K0 * n77_ak6_b 0 (1 / 2) n) := fun n ↦ by
    rw [n77_ak6_c0, norm_mul, Complex.norm_real, Real.norm_eq_abs, sqrtK0, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _), abs_of_nonneg (coshMoment_nonneg _ _)]
    have := n77_ak6_K_decay 0 n hy1
    calc ‖n77_ak2_T n‖ * (√y * coshMoment 0 (n77_ak5_al n * y))
        = √y * (‖n77_ak2_T n‖ * coshMoment 0 (n77_ak5_al n * y)) := by ring
      _ ≤ √y * (K0 * Real.exp (-(π * y / 24)) * n77_ak6_b 0 (1 / 2) n) := by gcongr
      _ = _ := by rw [hsq, hexp]; ring
  have hc1 : ∀ n, ‖n77_ak6_c1 n y‖ ≤ h * (K0 * (π / 12) * n77_ak6_b 1 (1 / 2) n) := fun n ↦ by
    rw [n77_ak6_c1, norm_mul, n77_ak6_norm_k, ← hb1]
    calc ‖n77_ak6_c0 n y‖ * (π / 12 * |(n : ℝ)|)
        ≤ h * (K0 * n77_ak6_b 0 (1 / 2) n) * (π / 12 * |(n : ℝ)|) := by gcongr; exact hc0 n
      _ = _ := by ring
  have hd0 : ∀ n, ‖n77_ak6_d0 n y‖ ≤ h * (K0 / 2 * n77_ak6_b 1 (1 / 2) n +
      K1 * (π / 12) * n77_ak6_b 1 (1 / 2) n) := fun n ↦ by
    rw [n77_ak6_d0, norm_mul, Complex.norm_real, Real.norm_eq_abs, sqrtK0D]
    have k0 := n77_ak6_K_decay 0 n hy1
    have k1 := n77_ak6_K_decay 1 n hy1
    have hs1 : 1 ≤ √y := by rw [Real.one_le_sqrt]; exact hy1
    have hinv : (2 * √y)⁻¹ ≤ √y / 2 := by
      rw [inv_le_iff_one_le_mul₀ (by positivity)]; nlinarith
    have hal : n77_ak5_al n = π / 12 * |(n : ℝ)| := by rw [n77_ak5_al]; ring
    have hb01 := n77_ak6_b_mono 0 (1 / 2) n
    rw [zero_add] at hb01
    have hT := norm_nonneg (n77_ak2_T n)
    have hC0 := coshMoment_nonneg 0 (n77_ak5_al n * y)
    have hC1 := coshMoment_nonneg 1 (n77_ak5_al n * y)
    calc ‖n77_ak2_T n‖ * |(2 * √y)⁻¹ * coshMoment 0 (n77_ak5_al n * y) -
          n77_ak5_al n * √y * coshMoment 1 (n77_ak5_al n * y)|
        ≤ ‖n77_ak2_T n‖ * ((2 * √y)⁻¹ * coshMoment 0 (n77_ak5_al n * y) +
          n77_ak5_al n * √y * coshMoment 1 (n77_ak5_al n * y)) := by
          gcongr
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_of_nonneg (by positivity), abs_of_nonneg (by
            have := n77_ak5_al_nonneg n; positivity)]
      _ ≤ √y / 2 * (‖n77_ak2_T n‖ * coshMoment 0 (n77_ak5_al n * y)) +
          π / 12 * |(n : ℝ)| * √y * (‖n77_ak2_T n‖ * coshMoment 1 (n77_ak5_al n * y)) := by
          rw [hal]
          have := coshMoment_nonneg 0 (π / 12 * |(n : ℝ)| * y)
          have : (2 * √y)⁻¹ * (‖n77_ak2_T n‖ * coshMoment 0 (π / 12 * |(n : ℝ)| * y)) ≤
              √y / 2 * (‖n77_ak2_T n‖ * coshMoment 0 (π / 12 * |(n : ℝ)| * y)) := by
            gcongr
          nlinarith
      _ ≤ √y / 2 * (K0 * Real.exp (-(π * y / 24)) * n77_ak6_b 0 (1 / 2) n) +
          π / 12 * |(n : ℝ)| * √y * (K1 * Real.exp (-(π * y / 24)) *
            n77_ak6_b 0 (1 / 2) n) := by gcongr
      _ = h * (K0 / 2 * n77_ak6_b 0 (1 / 2) n + K1 * (π / 12) *
            (n77_ak6_b 0 (1 / 2) n * |(n : ℝ)|)) := by rw [hsq, hexp]; ring
      _ ≤ _ := by
          rw [hb1]
          have : 0 ≤ K0 / 2 := by positivity
          gcongr
  have s0 : Summable fun n ↦ h * (K0 * n77_ak6_b 0 (1 / 2) n) :=
    ((n77_ak6_b_summable 0 (by norm_num)).mul_left K0).mul_left h
  have s1 : Summable fun n ↦ h * (K0 * (π / 12) * n77_ak6_b 1 (1 / 2) n) :=
    ((n77_ak6_b_summable 1 (by norm_num)).mul_left _).mul_left h
  have s2 : Summable fun n ↦ h * (K0 / 2 * n77_ak6_b 1 (1 / 2) n +
      K1 * (π / 12) * n77_ak6_b 1 (1 / 2) n) :=
    ((((n77_ak6_b_summable 1 (by norm_num)).mul_left _)).add
      ((n77_ak6_b_summable 1 (by norm_num)).mul_left _)).mul_left h
  have e0 := n77_ak6_S_norm_le s0 hc0 x
  have e1 := n77_ak6_S_norm_le s1 hc1 x
  have e2 := n77_ak6_S_norm_le s2 hd0 x
  have hle : ∀ n, h * (K0 * n77_ak6_b 0 (1 / 2) n) + h * (K0 * (π / 12) * n77_ak6_b 1 (1 / 2) n) +
      h * (K0 / 2 * n77_ak6_b 1 (1 / 2) n + K1 * (π / 12) * n77_ak6_b 1 (1 / 2) n) ≤
      h * v n := by
    intro n
    have hb01 := n77_ak6_b_mono 0 (1 / 2) n
    rw [zero_add] at hb01
    have : h * (K0 * n77_ak6_b 0 (1 / 2) n) ≤ h * (K0 * n77_ak6_b 1 (1 / 2) n) := by gcongr
    simp only [v]
    nlinarith
  have htot : (∑' n, h * (K0 * n77_ak6_b 0 (1 / 2) n)) +
      (∑' n, h * (K0 * (π / 12) * n77_ak6_b 1 (1 / 2) n)) +
      (∑' n, h * (K0 / 2 * n77_ak6_b 1 (1 / 2) n + K1 * (π / 12) * n77_ak6_b 1 (1 / 2) n)) ≤
      h * M := by
    rw [← s0.tsum_add s1, ← (s0.add s1).tsum_add s2, ← tsum_mul_left]
    exact ((s0.add s1).add s2).tsum_le_tsum hle (hv.mul_left h)
  have hM : h * M ≤ h * (|M| + 1) := by
    gcongr; linarith [le_abs_self M]
  linarith

/-! ### Bounds for `r_z` -/

lemma n77_ak6_norm_W (z : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    ‖n77_ak6_W z x y‖ = y / (‖n77_ak6_A z x y‖ * ‖n77_ak6_B z x y‖) := by
  rw [n77_ak6_W, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]

lemma n77_ak6_AB_ge (z : ℂ) (x : ℝ) {y : ℝ} (hy : 0 < y) :
    |(y - |z.im|)| * (y + |z.im|) ≤ ‖n77_ak6_A z x y‖ * ‖n77_ak6_B z x y‖ := by
  have h1 := n77_ak6_norm_A z x y
  have h2 := n77_ak6_norm_B z x y
  have e : |(y - |z.im|)| * (y + |z.im|) = |y - z.im| * |y + z.im| := by
    rw [← abs_of_pos (by positivity : 0 < y + |z.im|), ← abs_mul, ← abs_mul]
    congr 1
    have : |z.im| ^ 2 = z.im ^ 2 := sq_abs _
    nlinarith
  rw [e]
  exact mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)

lemma n77_ak6_norm_W_le {z : ℂ} {x y : ℝ} (hy : 0 < y) (hyb : y ≠ |z.im|) :
    ‖n77_ak6_W z x y‖ ≤ |(y - |z.im|)|⁻¹ := by
  rw [n77_ak6_norm_W z x hy]
  have hpos : 0 < |(y - |z.im|)| := abs_pos.2 (sub_ne_zero.2 hyb)
  have hb := abs_nonneg z.im
  calc y / (‖n77_ak6_A z x y‖ * ‖n77_ak6_B z x y‖) ≤ y / (|(y - |z.im|)| * (y + |z.im|)) :=
        div_le_div_of_nonneg_left hy.le (by positivity) (n77_ak6_AB_ge z x hy)
    _ ≤ |(y - |z.im|)|⁻¹ := by
        rw [div_le_iff₀ (by positivity), inv_mul_eq_div, le_div_iff₀ hpos]
        nlinarith

lemma n77_ak6_norm_R (z : ℂ) (x y : ℝ) :
    ‖n77_ak6_R z x y‖ = ‖n77_ak6_W z x y‖ ^ (1 / 2 : ℝ) := by
  rw [n77_ak6_R, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, norm_cpow_real]

lemma n77_ak6_norm_R_le {z : ℂ} {x y : ℝ} (hy : 0 < y) (hyb : y ≠ |z.im|) :
    ‖n77_ak6_R z x y‖ ≤ |(y - |z.im|)| ^ (-(1 / 2) : ℝ) := by
  rw [n77_ak6_norm_R, Real.rpow_neg (abs_nonneg _), ← Real.inv_rpow (abs_nonneg _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (n77_ak6_norm_W_le hy hyb) (by norm_num)

lemma n77_ak6_Wx_add (z : ℂ) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) :
    n77_ak6_Wx z x y + I * n77_ak6_Wy z x y =
      n77_ak6_W z x y * (I / y - 2 / n77_ak6_B z x y) := by
  have hA := n77_ak6_A_ne hp
  have hB := n77_ak6_B_ne hp
  have hy : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.1.ne'
  have hAB := n77_ak6_AB_sub z x y
  have hX : n77_ak6_X z x = n77_ak6_A z x y + n77_ak6_B z x y := by
    simp only [n77_ak6_X, n77_ak6_A, n77_ak6_B]; ring
  simp only [n77_ak6_Wx, n77_ak6_Wy, n77_ak6_W_eq, n77_ak6_D, hX]
  generalize n77_ak6_A z x y = A at *
  generalize n77_ak6_B z x y = B at *
  field_simp
  linear_combination (y : ℂ) * hAB

lemma n77_ak6_Wx_sub (z : ℂ) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) :
    n77_ak6_Wx z x y - I * n77_ak6_Wy z x y =
      n77_ak6_W z x y * (-I / y - 2 / n77_ak6_A z x y) := by
  have hA := n77_ak6_A_ne hp
  have hB := n77_ak6_B_ne hp
  have hy : (y : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.1.ne'
  have hAB := n77_ak6_AB_sub z x y
  have hX : n77_ak6_X z x = n77_ak6_A z x y + n77_ak6_B z x y := by
    simp only [n77_ak6_X, n77_ak6_A, n77_ak6_B]; ring
  simp only [n77_ak6_Wx, n77_ak6_Wy, n77_ak6_W_eq, n77_ak6_D, hX]
  generalize n77_ak6_A z x y = A at *
  generalize n77_ak6_B z x y = B at *
  field_simp
  linear_combination (-(y : ℂ)) * hAB

lemma n77_ak6_dtb_R {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) :
    (n77_ak6_Rx z x y + I * n77_ak6_Ry z x y) / 2 =
      n77_ak6_R z x y * (I / y - 2 / n77_ak6_B z x y) / 4 := by
  have hR := n77_ak6_R_ne hz hp
  simp only [n77_ak6_Rx, n77_ak6_Ry]
  rw [show n77_ak6_Wx z x y / (2 * n77_ak6_R z x y) + I * (n77_ak6_Wy z x y /
    (2 * n77_ak6_R z x y)) = (n77_ak6_Wx z x y + I * n77_ak6_Wy z x y) / (2 * n77_ak6_R z x y)
    by ring, n77_ak6_Wx_add z hp, ← n77_ak6_RR hz hp]
  field_simp
  ring

lemma n77_ak6_dt_R {z : ℂ} (hz : z.im ≠ 0) {x y : ℝ} (hp : (x, y) ∈ n77_ak6_dom z) :
    (n77_ak6_Rx z x y - I * n77_ak6_Ry z x y) / 2 =
      n77_ak6_R z x y * (-I / y - 2 / n77_ak6_A z x y) / 4 := by
  have hR := n77_ak6_R_ne hz hp
  simp only [n77_ak6_Rx, n77_ak6_Ry]
  rw [show n77_ak6_Wx z x y / (2 * n77_ak6_R z x y) - I * (n77_ak6_Wy z x y /
    (2 * n77_ak6_R z x y)) = (n77_ak6_Wx z x y - I * n77_ak6_Wy z x y) / (2 * n77_ak6_R z x y)
    by ring, n77_ak6_Wx_sub z hp, ← n77_ak6_RR hz hp]
  field_simp
  ring

lemma n77_ak6_norm_aux (R V : ℂ) {y m : ℝ} (hy : 0 < y) (hm : 0 < m) (hV : m ≤ ‖V‖) (c : ℂ)
    (hc : ‖c‖ = 1) : ‖R * (c / y - 2 / V) / 4‖ ≤ ‖R‖ * (1 / y + 2 / m) / 4 := by
  rw [norm_div, norm_mul, show ‖(4 : ℂ)‖ = 4 by norm_num]
  gcongr
  refine (norm_sub_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_div, hc, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hy]
  · rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    gcongr

lemma n77_ak6_norm_greenQ_le (f fx fy g gx gy : ℂ) :
    ‖greenQ f fx fy g gx gy‖ ≤ ‖(fx - I * fy) / 2‖ * ‖g‖ + ‖f‖ * ‖(gx + I * gy) / 2‖ := by
  rw [greenQ, norm_mul, Complex.norm_I, one_mul]
  refine (norm_sub_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul]

lemma n77_ak6_norm_greenP_le (f fx fy g gx gy : ℂ) :
    ‖greenP f fx fy g gx gy‖ ≤ ‖(fx - I * fy) / 2‖ * ‖g‖ + ‖f‖ * ‖(gx + I * gy) / 2‖ := by
  rw [greenP]
  refine (norm_add_le _ _).trans (le_of_eq ?_)
  rw [norm_mul, norm_mul]

lemma n77_ak6_norm_half (u v : ℂ) (s : ℂ) (hs : ‖s‖ = 1) : ‖(u + s * v) / 2‖ ≤ ‖u‖ + ‖v‖ := by
  rw [norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
  have := norm_add_le u (s * v)
  rw [norm_mul, hs, one_mul] at this
  have := norm_nonneg u; have := norm_nonneg v
  linarith

lemma n77_ak6_norm_half_sub (u v : ℂ) : ‖(u - I * v) / 2‖ ≤ ‖u‖ + ‖v‖ := by
  rw [sub_eq_add_neg, ← neg_mul]
  exact n77_ak6_norm_half u v (-I) (by simp)

/-- Bound on `u`, `∂ₓu`, `∂_yu` on a compact box in `ℍ`. -/
lemma n77_ak6_u_box (a : ℝ) {y₁ y₂ ρ : ℝ} (hy₁ : 0 < y₁) : ∃ M, ∀ x y, |x - a| ≤ ρ → y₁ ≤ y →
    y ≤ y₂ → ‖n77_ak6_S n77_ak6_c0 x y‖ + ‖n77_ak6_S n77_ak6_c1 x y‖ +
      ‖n77_ak6_S n77_ak6_d0 x y‖ ≤ M := by
  have hK : IsCompact (Icc (a - ρ) (a + ρ) ×ˢ Icc y₁ y₂) := isCompact_Icc.prod isCompact_Icc
  have hsub : Icc (a - ρ) (a + ρ) ×ˢ Icc y₁ y₂ ⊆ {q : ℝ × ℝ | 0 < q.2} :=
    fun q hq ↦ hy₁.trans_le hq.2.1
  have hc := (((n77_ak6_S_continuousOn n77_ak6_LB_c0 n77_ak6_cont_c0).norm.add
    (n77_ak6_S_continuousOn n77_ak6_LB_c1 n77_ak6_cont_c1).norm).add
    (n77_ak6_S_continuousOn n77_ak6_LB_d0 n77_ak6_cont_d0).norm).mono hsub
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨M, fun x y hx h1 h2 ↦ ?_⟩
  have := hM (x, y) ⟨⟨by linarith [neg_abs_le (x - a)], by linarith [le_abs_self (x - a)]⟩,
    h1, h2⟩
  rw [Real.norm_eq_abs] at this
  exact (le_abs_self _).trans this

/-! ### The hypotheses of the path-independence theorem: tip and decay bounds -/

lemma n77_ak6_AB_tip {z : ℂ} {x y : ℝ} (hy : 0 < y) :
    |z.im| ≤ ‖n77_ak6_B z x y‖ ∨ |z.im| ≤ ‖n77_ak6_A z x y‖ := by
  rcases le_or_gt 0 z.im with hc | hc
  · left
    have := n77_ak6_norm_B z x y
    rw [abs_of_nonneg hc, abs_of_pos (by linarith)] at *
    linarith
  · right
    have := n77_ak6_norm_A z x y
    rw [abs_of_neg hc, abs_of_pos (by linarith)] at *
    linarith

lemma n77_ak6_B_ge {z : ℂ} (hz : 0 < z.im) {x y : ℝ} (hy : 0 < y) :
    |z.im| ≤ ‖n77_ak6_B z x y‖ := by
  have := n77_ak6_norm_B z x y
  rw [abs_of_pos hz, abs_of_pos (by linarith)] at *
  linarith

lemma n77_ak6_A_ge {z : ℂ} (hz : z.im < 0) {x y : ℝ} (hy : 0 < y) :
    |z.im| ≤ ‖n77_ak6_A z x y‖ := by
  have := n77_ak6_norm_A z x y
  rw [abs_of_neg hz, abs_of_pos (by linarith)] at *
  linarith

lemma n77_ak6_AB_far (z : ℂ) {x y : ℝ} (hy : 2 * |z.im| + 1 ≤ y) :
    1 ≤ ‖n77_ak6_A z x y‖ ∧ 1 ≤ ‖n77_ak6_B z x y‖ := by
  have h1 := n77_ak6_norm_A z x y
  have h2 := n77_ak6_norm_B z x y
  have h3 := le_abs_self z.im
  have h4 := neg_abs_le z.im
  constructor
  · rw [abs_of_pos (by linarith)] at h1; linarith
  · rw [abs_of_pos (by linarith)] at h2; linarith

/-- Near the tip `Re z + i|Im z|`: `‖r_z‖, ‖∂r_z‖ = O(|y − |Im z||^{−1/2})` for the derivative
`∂_τ̄r_z` (`z ∈ ℍ`) or `∂_τr_z` (`z ∈ ℍ₋`) that enters the Green's form. -/
lemma n77_ak6_sing (z : ℂ) (hz : z.im ≠ 0) : ∃ C ρ, 0 < ρ ∧ ∀ x y : ℝ,
    (x, y) ∈ n77_ak6_dom z → |x - z.re| < ρ → |(y - |z.im|)| < ρ → y ≠ |z.im| →
    ‖n77_ak6_R z x y‖ ≤ |(y - |z.im|)| ^ (-(1 / 2) : ℝ) ∧
    (‖n77_ak6_S n77_ak6_c0 x y‖ + ‖n77_ak6_S n77_ak6_c1 x y‖ + ‖n77_ak6_S n77_ak6_d0 x y‖) ≤ C ∧
    (0 < z.im → ‖(n77_ak6_Rx z x y + I * n77_ak6_Ry z x y) / 2‖ ≤
      ‖n77_ak6_R z x y‖ / |z.im|) ∧
    (z.im < 0 → ‖(n77_ak6_Rx z x y - I * n77_ak6_Ry z x y) / 2‖ ≤
      ‖n77_ak6_R z x y‖ / |z.im|) := by
  set b := |z.im|
  have hb : 0 < b := abs_pos.2 hz
  obtain ⟨M, hM⟩ := n77_ak6_u_box z.re (y₁ := b / 2) (y₂ := 3 * b / 2) (ρ := b / 2) (by positivity)
  refine ⟨M, b / 2, half_pos hb, fun x y hp hx hy hyb ↦ ?_⟩
  obtain ⟨hy1, hy2⟩ := abs_lt.1 hy
  have hy0 : 0 < y := hp.1
  have hyb2 : 1 / y ≤ 2 / b := by rw [div_le_div_iff₀ hy0 hb]; linarith
  have hR := n77_ak6_norm_R_le (x := x) hy0 hyb
  have hRn := norm_nonneg (n77_ak6_R z x y)
  have key : ∀ m : ℝ, b ≤ m → ‖n77_ak6_R z x y‖ * (1 / y + 2 / m) / 4 ≤
      ‖n77_ak6_R z x y‖ / b := by
    intro m hm
    have : 2 / m ≤ 2 / b := div_le_div_of_nonneg_left (by norm_num) hb hm
    rw [div_le_div_iff₀ (by norm_num) hb]
    have : (1 / y + 2 / m) * b ≤ 4 := by
      have := mul_le_mul_of_nonneg_right (add_le_add hyb2 this) hb.le
      rw [show (2 / b + 2 / b) * b = 4 by field_simp; ring] at this
      exact this
    nlinarith
  refine ⟨hR, hM x y (by linarith) (by linarith) (by linarith), fun hc ↦ ?_, fun hc ↦ ?_⟩
  · rw [n77_ak6_dtb_R hz hp]
    exact (n77_ak6_norm_aux _ _ hy0 hb (n77_ak6_B_ge hc hy0) I norm_I).trans (key b le_rfl)
  · rw [n77_ak6_dt_R hz hp, neg_div]
    rw [show -(I / (y : ℂ)) = (-I) / y by ring]
    exact (n77_ak6_norm_aux _ _ hy0 hb (n77_ak6_A_ge hc hy0) (-I) (by simp)).trans
      (key b le_rfl)

/-- Far up: `‖r_z‖ ≤ 1` and `‖∂_τr_z‖, ‖∂_τ̄r_z‖ ≤ 1` for `y ≥ 2|Im z| + 1`. -/
lemma n77_ak6_far (z : ℂ) (hz : z.im ≠ 0) {x y : ℝ} (hy : 2 * |z.im| + 1 ≤ y) :
    ‖n77_ak6_R z x y‖ ≤ 1 ∧ ‖(n77_ak6_Rx z x y + I * n77_ak6_Ry z x y) / 2‖ ≤ 1 ∧
      ‖(n77_ak6_Rx z x y - I * n77_ak6_Ry z x y) / 2‖ ≤ 1 := by
  have hb := abs_nonneg z.im
  have hy0 : 0 < y := by linarith
  have hp : (x, y) ∈ n77_ak6_dom z := ⟨hy0, fun _ ↦ by linarith⟩
  have hyb : y ≠ |z.im| := by intro h; linarith
  have h1 : 1 ≤ |(y - |z.im|)| := by rw [abs_of_pos (by linarith)]; linarith
  have hR : ‖n77_ak6_R z x y‖ ≤ 1 := (n77_ak6_norm_R_le hy0 hyb).trans
    (Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num))
  obtain ⟨hA, hB⟩ := n77_ak6_AB_far z (x := x) hy
  have hy1 : 1 / y ≤ 1 := by rw [div_le_one hy0]; linarith
  have hRn := norm_nonneg (n77_ak6_R z x y)
  have key : ‖n77_ak6_R z x y‖ * (1 / y + 2 / 1) / 4 ≤ 1 := by
    have : 1 / y + 2 / 1 ≤ 3 := by linarith
    have : ‖n77_ak6_R z x y‖ * (1 / y + 2 / 1) ≤ 1 * 3 := by
      apply mul_le_mul hR this (by positivity) (by norm_num)
    linarith
  refine ⟨hR, ?_, ?_⟩
  · rw [n77_ak6_dtb_R hz hp]
    exact (n77_ak6_norm_aux _ _ hy0 one_pos hB I norm_I).trans key
  · rw [n77_ak6_dt_R hz hp, show -I / (y : ℂ) = (-I) / y by ring]
    exact (n77_ak6_norm_aux _ _ hy0 one_pos hA (-I) (by simp)).trans key

/-! ### Integrability of the Green's form along the vertical ray -/

lemma n77_ak6_integrable_tsum {F : ℤ → ℝ → ℂ} {s : Set ℝ} (hF : ∀ n, IntegrableOn (F n) s)
    (hsum : Summable fun n ↦ ∫ y in s, ‖F n y‖)
    (hm : AEStronglyMeasurable (fun y ↦ ∑' n, F n y) (volume.restrict s)) :
    IntegrableOn (fun y ↦ ∑' n, F n y) s := by
  have hmeas : ∀ n, AEMeasurable (fun y ↦ ‖F n y‖ₑ) (volume.restrict s) :=
    fun n ↦ (hF n).1.eNorm
  have hfin : ∑' n, ∫⁻ y in s, ‖F n y‖ₑ ≠ ⊤ := by
    have e : ∀ n, ∫⁻ y in s, ‖F n y‖ₑ = ENNReal.ofReal (∫ y in s, ‖F n y‖) :=
      fun n ↦ (ofReal_integral_norm_eq_lintegral_eNorm (hF n)).symm
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
    exact ENNReal.ofReal_ne_top
  have hlt : ∫⁻ y in s, ∑' n, ‖F n y‖ₑ ≠ ⊤ := by rwa [lintegral_tsum hmeas]
  have hae := ae_lt_top' (AEMeasurable.tsum hmeas) hlt
  have hg := integrable_toReal_of_lintegral_ne_top (AEMeasurable.tsum hmeas) hlt
  refine hg.mono' hm ?_
  filter_upwards [hae] with y hy
  have hs : Summable fun n ↦ ‖F n y‖ := by
    have := ENNReal.summable_toReal hy.ne
    simpa only [toReal_eNorm] using this
  refine (norm_tsum_le_tsum_norm hs).trans (le_of_eq ?_)
  rw [ENNReal.tsum_toReal_eq (fun n ↦ eNorm_ne_top)]
  simp only [toReal_eNorm]

/-- Integrability of the vertical modes with summable integral norms (as in `n77_ak5`). -/
lemma n77_ak6_modes (x : ℝ) {a : ℝ} (ha : 0 < a) (s : ℤ → ℝ) (hs : ∀ n, |s n| ≤ n77_ak5_al n) :
    (∀ n : ℤ, IntegrableOn (fun y ↦ n77_ak5_Q x (s n) a y n) (Ioi a)) ∧
    Summable fun n : ℤ ↦ ∫ y in Ioi a, ‖n77_ak5_Q x (s n) a y n‖ := by
  set α₀ := π / 12
  have hα₀ : 0 < α₀ := by positivity
  set C₀ := ∫ w in Ioi (0 : ℝ), (coshMoment 0 (α₀ * √(w ^ 2 + a ^ 2)) +
    coshMoment 1 (α₀ * √(w ^ 2 + a ^ 2)))
  have hC₀ : 0 ≤ C₀ := setIntegral_nonneg measurableSet_Ioi fun w _ ↦
    add_nonneg (coshMoment_nonneg _ _) (coshMoment_nonneg _ _)
  have hal : ∀ n : ℤ, n ≠ 0 → α₀ ≤ n77_ak5_al n := fun n hn ↦ by
    have h1 : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
    rw [n77_ak5_al]
    have := Real.pi_pos
    simp only [α₀]
    nlinarith
  have hint : ∀ n : ℤ, IntegrableOn (fun y ↦ n77_ak5_Q x (s n) a y n) (Ioi a) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp only [n77_ak5_Q, n77_ak5_T_zero, zero_mul]
      exact integrable_zero _ _ _
    · exact ((integral_besselKMode (s n) (hα₀.trans_le (hal n hn)) ha).1.ofReal).const_mul _
  refine ⟨hint, ?_⟩
  have hle : ∀ n : ℤ, ∫ y in Ioi a, ‖n77_ak5_Q x (s n) a y n‖ ≤
      2 * α₀ * Real.exp (α₀ * a) * C₀ * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 1 *
        Real.exp (-(α₀ * a * |(n : ℝ)|))) +
      1 / a * Real.exp (α₀ * a) * C₀ * (‖n77_ak2_T n‖ * |(n : ℝ)| ^ 0 *
        Real.exp (-(α₀ * a * |(n : ℝ)|))) := by
    intro n
    simp_rw [n77_ak5_norm_Q]
    rw [integral_const_mul]
    rcases eq_or_ne n 0 with rfl | hn
    · simp [n77_ak5_T_zero]
    have hb := integral_norm_besselKMode_le (s n) hα₀ (hal n hn) ha
    have hT := norm_nonneg (n77_ak2_T n)
    have hsn := hs n
    have e1 : Real.exp (-((n77_ak5_al n - α₀) * a)) =
        Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|)) := by
      rw [← Real.exp_add]; congr 1; rw [n77_ak5_al]; simp only [α₀]; ring
    rw [e1] at hb
    have hE : 0 ≤ Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|)) := by positivity
    have hal' : n77_ak5_al n = α₀ * |(n : ℝ)| := by rw [n77_ak5_al]; simp only [α₀]; ring
    calc ‖n77_ak2_T n‖ * ∫ y in Ioi a, ‖besselKMode (s n) (n77_ak5_al n) a y‖
        ≤ ‖n77_ak2_T n‖ * ((|s n| + n77_ak5_al n + 1 / a) *
          (Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|))) * C₀) :=
          mul_le_mul_of_nonneg_left hb hT
      _ ≤ ‖n77_ak2_T n‖ * ((2 * n77_ak5_al n + 1 / a) *
          (Real.exp (α₀ * a) * Real.exp (-(α₀ * a * |(n : ℝ)|))) * C₀) := by
          gcongr; linarith
      _ = _ := by rw [hal']; ring
  refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hle ?_
  exact ((n77_ak5_summable 1 (by positivity)).mul_left _).add
    ((n77_ak5_summable 0 (by positivity)).mul_left _)

/-! ### The regularity hypotheses -/

lemma n77_ak6_cont_u (F : ℝ → ℝ → ℂ)
    (hF : F ∈ [n77_ak6_S n77_ak6_c0, n77_ak6_S n77_ak6_c1, n77_ak6_S n77_ak6_d0,
      n77_ak6_S n77_ak6_c2, n77_ak6_S n77_ak6_d1]) (z : ℂ) :
    ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (n77_ak6_dom z) := by
  have hsub : n77_ak6_dom z ⊆ {q : ℝ × ℝ | 0 < q.2} := fun q hq ↦ hq.1
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact (n77_ak6_S_continuousOn n77_ak6_LB_c0 n77_ak6_cont_c0).mono hsub
  · exact (n77_ak6_S_continuousOn n77_ak6_LB_c1 n77_ak6_cont_c1).mono hsub
  · exact (n77_ak6_S_continuousOn n77_ak6_LB_d0 n77_ak6_cont_d0).mono hsub
  · exact (n77_ak6_S_continuousOn n77_ak6_LB_c2 n77_ak6_cont_c2).mono hsub
  · exact (n77_ak6_S_continuousOn n77_ak6_LB_d1 n77_ak6_cont_d1).mono hsub

lemma n77_ak6_cont_r {z : ℂ} (hz : z.im ≠ 0) (F : ℝ → ℝ → ℂ)
    (hF : F ∈ [n77_ak6_R z, n77_ak6_Rx z, n77_ak6_Ry z, n77_ak6_Rxx z, n77_ak6_Rxy z]) :
    ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (n77_ak6_dom z) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · exact n77_ak6_cont_R hz
  · exact n77_ak6_cont_Rx hz
  · exact n77_ak6_cont_Ry hz
  · exact n77_ak6_cont_Rxx hz
  · exact n77_ak6_cont_Rxy hz

lemma n77_ak6_derivs_u {p : ℝ × ℝ} (hy : 0 < p.2) :
    HasDerivAt (fun x ↦ n77_ak6_S n77_ak6_c0 x p.2) (n77_ak6_S n77_ak6_c1 p.1 p.2) p.1 ∧
    HasDerivAt (n77_ak6_S n77_ak6_c0 p.1) (n77_ak6_S n77_ak6_d0 p.1 p.2) p.2 ∧
    HasDerivAt (fun x ↦ n77_ak6_S n77_ak6_c1 x p.2) (n77_ak6_S n77_ak6_c2 p.1 p.2) p.1 ∧
    HasDerivAt (n77_ak6_S n77_ak6_c1 p.1) (n77_ak6_S n77_ak6_d1 p.1 p.2) p.2 ∧
    HasDerivAt (fun x ↦ n77_ak6_S n77_ak6_d0 x p.2) (n77_ak6_S n77_ak6_d1 p.1 p.2) p.1 ∧
    HasDerivAt (n77_ak6_S n77_ak6_d0 p.1) (n77_ak6_S n77_ak6_d2 p.1 p.2) p.2 :=
  ⟨n77_ak6_S_hasDerivAt_x n77_ak6_LB_c0 p.1 hy,
    n77_ak6_S_hasDerivAt_y n77_ak6_LB_c0 n77_ak6_LB_d0 (fun n _ ht ↦ n77_ak6_hasDerivAt_c0 n ht)
      p.1 hy,
    n77_ak6_S_hasDerivAt_x n77_ak6_LB_c1 p.1 hy,
    n77_ak6_S_hasDerivAt_y n77_ak6_LB_c1 n77_ak6_LB_d1 (fun n _ ht ↦ n77_ak6_hasDerivAt_c1 n ht)
      p.1 hy,
    n77_ak6_S_hasDerivAt_x n77_ak6_LB_d0 p.1 hy,
    n77_ak6_S_hasDerivAt_y n77_ak6_LB_d0 n77_ak6_LB_d2 (fun n _ ht ↦ n77_ak6_hasDerivAt_d0 n ht)
      p.1 hy⟩

lemma n77_ak6_derivs_r {z : ℂ} (hz : z.im ≠ 0) {p : ℝ × ℝ} (hp : p ∈ n77_ak6_dom z) :
    HasDerivAt (fun x ↦ n77_ak6_R z x p.2) (n77_ak6_Rx z p.1 p.2) p.1 ∧
    HasDerivAt (n77_ak6_R z p.1) (n77_ak6_Ry z p.1 p.2) p.2 ∧
    HasDerivAt (fun x ↦ n77_ak6_Rx z x p.2) (n77_ak6_Rxx z p.1 p.2) p.1 ∧
    HasDerivAt (n77_ak6_Rx z p.1) (n77_ak6_Rxy z p.1 p.2) p.2 ∧
    HasDerivAt (fun x ↦ n77_ak6_Ry z x p.2) (n77_ak6_Rxy z p.1 p.2) p.1 ∧
    HasDerivAt (n77_ak6_Ry z p.1) (n77_ak6_Ryy z p.1 p.2) p.2 :=
  ⟨n77_ak6_hasDerivAt_R_x hz hp, n77_ak6_hasDerivAt_R_y hz hp, n77_ak6_hasDerivAt_Rx_x hz hp,
    n77_ak6_hasDerivAt_Rx_y hz hp, n77_ak6_hasDerivAt_Ry_x hz hp, n77_ak6_hasDerivAt_Ry_y hz hp⟩

/-! ### Lemma P410 (1) along arbitrary paths -/

/-- The vertical Green's integrand at `Re z + iy` is the `dy`-coefficient. -/
lemma n77_ak6_vert (P Q : ℂ) (x y : ℝ) :
    (((deriv (fun y : ℝ ↦ (x : ℂ) + y * I) y)).re : ℂ) * P +
      ((deriv (fun y : ℝ ↦ (x : ℂ) + y * I) y).im : ℂ) * Q = Q := by
  rw [n77_ak5_deriv_path]; simp

lemma n77_ak6_mem_dom {z : ℂ} {w : ℂ} (h : 0 < w.im ∧ (w.re = z.re → |z.im| < w.im)) :
    (w.re, w.im) ∈ n77_ak6_dom z := h

/-- The `dx`-coefficient of `[u, r_z]`. -/
noncomputable def n77_ak6_Pu (z : ℂ) (x y : ℝ) : ℂ :=
  greenP (n77_ak6_S n77_ak6_c0 x y) (n77_ak6_S n77_ak6_c1 x y)
    (n77_ak6_S n77_ak6_d0 x y) (n77_ak6_R z x y) (n77_ak6_Rx z x y) (n77_ak6_Ry z x y)

/-- The `dx`-coefficient of `[r_z, u]`. -/
noncomputable def n77_ak6_Pl (z : ℂ) (x y : ℝ) : ℂ :=
  greenP (n77_ak6_R z x y) (n77_ak6_Rx z x y) (n77_ak6_Ry z x y)
    (n77_ak6_S n77_ak6_c0 x y) (n77_ak6_S n77_ak6_c1 x y) (n77_ak6_S n77_ak6_d0 x y)

/-- The `dy`-coefficient of `[r_z, u]`. -/
noncomputable def n77_ak6_Ql (z : ℂ) (x y : ℝ) : ℂ :=
  greenQ (n77_ak6_R z x y) (n77_ak6_Rx z x y) (n77_ak6_Ry z x y)
    (n77_ak6_S n77_ak6_c0 x y) (n77_ak6_S n77_ak6_c1 x y) (n77_ak6_S n77_ak6_d0 x y)

/-- The `dy`-coefficient of `[u, r_z]`. -/
noncomputable def n77_ak6_Qu (z : ℂ) (x y : ℝ) : ℂ :=
  greenQ (n77_ak6_S n77_ak6_c0 x y) (n77_ak6_S n77_ak6_c1 x y)
    (n77_ak6_S n77_ak6_d0 x y) (n77_ak6_R z x y) (n77_ak6_Rx z x y) (n77_ak6_Ry z x y)

/-- **Lemma P410 (1) on `ℍ` along an arbitrary path**: for `z ∈ ℍ` and every path `γ` in `ℍ`
avoiding the cut `{Re z + it : 0 < t ≤ Im z}`, continuous and differentiable off a countable set
on `(t₀, t₁)`, starting at `z` and ending at `i∞` (`Im γ → ∞` with `Re γ` bounded), with
integrable Green's-form integrand, `f(z) = −(2/π)∫_γ [u, r_z]`. -/
theorem n77_ak6_P410_one_upper {z : ℂ} (hz : 0 < z.im) {γ : ℝ → ℂ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγc : ContinuousOn γ (Ioo t₀ t₁))
    (hγD : ∀ t ∈ Ioo t₀ t₁, 0 < (γ t).im ∧ ((γ t).re = z.re → z.im < (γ t).im))
    {S : Set ℝ} (hS : S.Countable) (hγd : ∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t)
    (h₀ : Tendsto γ (𝓝[>] t₀) (𝓝 z)) (h₁ : Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop)
    (hR : ∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re| ≤ R)
    (hi : IntegrableOn (fun t ↦ n77_ak5_dt n77_ak5_u (γ t) * n77_ak5_r z (γ t) * deriv γ t +
      n77_ak5_u (γ t) * n77_ak5_dtb (n77_ak5_r z) (γ t) * conj (deriv γ t)) (Ioo t₀ t₁)) :
    n77_ak2_f z = -(2 / π) * n77_ak5_green n77_ak5_u (n77_ak5_r z) γ (Ioo t₀ t₁) := by
  have hz0 : z.im ≠ 0 := hz.ne'
  have hb : |z.im| = z.im := abs_of_pos hz
  have hbpos : 0 < |z.im| := abs_pos.2 hz0
  have hγD' : ∀ t ∈ Ioo t₀ t₁, ((γ t).re, (γ t).im) ∈ n77_ak6_dom z := fun t ht ↦
    n77_ak6_mem_dom (by rw [hb]; exact hγD t ht)
  have hEq : EqOn (fun t ↦ n77_ak5_dt n77_ak5_u (γ t) * n77_ak5_r z (γ t) * deriv γ t +
      n77_ak5_u (γ t) * n77_ak5_dtb (n77_ak5_r z) (γ t) * conj (deriv γ t))
      (fun t ↦ ((deriv γ t).re : ℂ) * n77_ak6_Pu z (γ t).re (γ t).im +
        ((deriv γ t).im : ℂ) * n77_ak6_Qu z (γ t).re (γ t).im) (Ioo t₀ t₁) := fun t ht ↦
    n77_ak6_integrand_upper hz0 (hγD' t ht) (deriv γ t)
  -- continuity of `Q` along the vertical ray
  have hcu := fun F hF ↦ n77_ak6_cont_u F hF z
  have hcr := n77_ak6_cont_r hz0
  have hQc : ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Qu z p.1 p.2) (n77_ak6_dom z) := by
    have c1 := hcu _ (by simp : n77_ak6_S n77_ak6_c0 ∈ _)
    have c2 := hcu _ (by simp : n77_ak6_S n77_ak6_c1 ∈ _)
    have c3 := hcu _ (by simp : n77_ak6_S n77_ak6_d0 ∈ _)
    have c4 := hcr _ (by simp : n77_ak6_R z ∈ _)
    have c5 := hcr _ (by simp : n77_ak6_Rx z ∈ _)
    have c6 := hcr _ (by simp : n77_ak6_Ry z ∈ _)
    simp only [n77_ak6_Qu, greenQ]
    fun_prop
  have hvert : ∀ y ∈ Ioi |z.im|,
      n77_ak6_Qu z z.re y = ∑' n : ℤ, n77_ak5_Q z.re (π * n / 12) z.im y n := by
    intro y hy
    rw [mem_Ioi, hb] at hy
    have h1 := n77_ak5_integrand_upper hz hy
    have hw : (((z.re : ℂ) + y * I).re, ((z.re : ℂ) + y * I).im) ∈ n77_ak6_dom z := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact ⟨hz.trans hy, fun _ ↦ by rw [hb]; exact hy⟩
    rw [n77_ak6_integrand_upper hz0 hw] at h1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h1
    rw [← h1, n77_ak6_vert, n77_ak6_Qu]
  have hint : IntegrableOn (fun s ↦ n77_ak6_Qu z z.re s) (Ioi |z.im|) := by
    obtain ⟨hm1, hm2⟩ := n77_ak6_modes z.re (a := z.im) hz (fun n ↦ π * n / 12) n77_ak5_abs_s
    have hmaps : MapsTo (fun s : ℝ ↦ (z.re, s)) (Ioi |z.im|) (n77_ak6_dom z) :=
      fun s hs ↦ show 0 < s ∧ (z.re = z.re → |z.im| < s) from ⟨hbpos.trans hs, fun _ ↦ hs⟩
    have hc : Continuous fun s : ℝ ↦ ((z.re, s) : ℝ × ℝ) := by fun_prop
    have hcQ := hQc.comp hc.continuousOn hmaps
    simp only [Function.comp_def] at hcQ
    rw [hb] at hcQ hvert ⊢
    refine (n77_ak6_integrable_tsum hm1 hm2 ?_).congr_fun (fun y hy ↦ (hvert y hy).symm)
      measurableSet_Ioi
    exact (hcQ.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hvert))
  -- the tip bound
  have hsing : ∃ C ρ, 0 < ρ ∧ ∀ x y, (x, y) ∈ slitDom z.re |z.im| → |x - z.re| < ρ →
      |(y - |z.im|)| < ρ → y ≠ |z.im| →
      ‖n77_ak6_Qu z x y‖ ≤ C * |(y - |z.im|)| ^ (-(1 / 2) : ℝ) := by
    obtain ⟨C, ρ, hρ, hC⟩ := n77_ak6_sing z hz0
    refine ⟨C * (1 + 1 / |z.im|), ρ, hρ, fun x y hp hx hy hyb ↦ ?_⟩
    obtain ⟨hR1, hu, hd, -⟩ := hC x y hp hx hy hyb
    have hd := hd hz
    have hRn := norm_nonneg (n77_ak6_R z x y)
    have h0 := norm_nonneg (n77_ak6_S n77_ak6_c0 x y)
    have h1 := norm_nonneg (n77_ak6_S n77_ak6_c1 x y)
    have h2 := norm_nonneg (n77_ak6_S n77_ak6_d0 x y)
    have hC0 : 0 ≤ C := by linarith
    refine (n77_ak6_norm_greenQ_le _ _ _ _ _ _).trans ?_
    have e1 := n77_ak6_norm_half_sub (n77_ak6_S n77_ak6_c1 x y) (n77_ak6_S n77_ak6_d0 x y)
    calc _ ≤ (‖n77_ak6_S n77_ak6_c1 x y‖ + ‖n77_ak6_S n77_ak6_d0 x y‖) * ‖n77_ak6_R z x y‖ +
          ‖n77_ak6_S n77_ak6_c0 x y‖ * (‖n77_ak6_R z x y‖ / |z.im|) := by gcongr
      _ ≤ C * ‖n77_ak6_R z x y‖ + C * (‖n77_ak6_R z x y‖ / |z.im|) := by
          gcongr <;> linarith
      _ = C * (1 + 1 / |z.im|) * ‖n77_ak6_R z x y‖ := by ring
      _ ≤ _ := by gcongr
  -- decay at `i∞`
  have hdecay : ∀ R ε : ℝ, 0 < ε → ∃ Y, ∀ x y, Y ≤ y → |x - z.re| ≤ R → ‖n77_ak6_Pu z x y‖ ≤ ε := by
    intro R ε hε
    obtain ⟨Y₁, -, hY₁⟩ := n77_ak6_u_decay ε hε
    refine ⟨max Y₁ (2 * |z.im| + 1), fun x y hy _ ↦ ?_⟩
    obtain ⟨hR1, hR2, -⟩ := n77_ak6_far z hz0 (x := x) (le_trans (le_max_right _ _) hy)
    have hu := hY₁ x y (le_trans (le_max_left _ _) hy)
    refine (n77_ak6_norm_greenP_le _ _ _ _ _ _).trans ?_
    have e1 := n77_ak6_norm_half_sub (n77_ak6_S n77_ak6_c1 x y) (n77_ak6_S n77_ak6_d0 x y)
    have h0 := norm_nonneg (n77_ak6_S n77_ak6_c0 x y)
    have h1 := norm_nonneg (n77_ak6_S n77_ak6_c1 x y)
    have h2 := norm_nonneg (n77_ak6_S n77_ak6_d0 x y)
    calc _ ≤ (‖n77_ak6_S n77_ak6_c1 x y‖ + ‖n77_ak6_S n77_ak6_d0 x y‖) * 1 +
          ‖n77_ak6_S n77_ak6_c0 x y‖ * 1 := by gcongr
      _ ≤ ε := by linarith
  have h₀' : Tendsto γ (𝓝[>] t₀) (𝓝 ((z.re : ℂ) + (|z.im| : ℝ) * I)) := by
    rw [hb, re_add_im]; exact h₀
  have hR' : ∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re - z.re| ≤ R := by
    obtain ⟨R, hR⟩ := hR
    exact ⟨R + |z.re|, fun t ht ↦ (abs_sub _ _).trans (by linarith [hR t ht])⟩
  have key := greenForm_slit_path_integral hbpos (k := fun _ y ↦ -1 / (4 * (y : ℂ) ^ 2))
    (fun F hF ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcu _ (by simp), hcu _ (by simp), hcu _ (by simp), hcu _ (by simp),
        hcu _ (by simp), hcr _ (by simp), hcr _ (by simp), hcr _ (by simp), hcr _ (by simp),
        hcr _ (by simp)])
    (fun p hp ↦ n77_ak6_derivs_u hp.1) (fun p hp ↦ n77_ak6_derivs_r hz0 hp)
    (fun p hp ↦ ⟨n77_ak6_u_laplace p.1 hp.1, n77_ak6_R_laplace hz0 hp⟩)
    hsing hint hdecay ht hγc hγD' hS hγd h₀' h₁ hR' (hi.congr_fun hEq measurableSet_Ioo)
  rw [n77_ak5_P410_one_upper hz, n77_ak5_green, n77_ak5_green,
    setIntegral_congr_fun measurableSet_Ioo hEq]
  have key' : (∫ t in Ioo t₀ t₁, ((deriv γ t).re : ℂ) * n77_ak6_Pu z (γ t).re (γ t).im +
      ((deriv γ t).im : ℂ) * n77_ak6_Qu z (γ t).re (γ t).im) =
      ∫ s in Ioi |z.im|, n77_ak6_Qu z z.re s := key
  rw [key', hb]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : z.im < y) ↦ ?_
  have hw : (((z.re : ℂ) + y * I).re, ((z.re : ℂ) + y * I).im) ∈ n77_ak6_dom z := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨hz.trans hy, fun _ ↦ by rw [hb]; exact hy⟩
  rw [n77_ak6_integrand_upper hz0 hw]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [n77_ak6_vert, n77_ak6_Qu]

/-- **Lemma P410 (1) on `ℍ₋` along an arbitrary path**: for `z ∈ ℍ₋` and every path `γ` in `ℍ`
avoiding the cut `{Re z + it : 0 < t ≤ −Im z}`, continuous and differentiable off a countable set
on `(t₀, t₁)`, starting at `z̄` and ending at `i∞` (`Im γ → ∞` with `Re γ` bounded), with
integrable Green's-form integrand, `f(z) = (2/π)∫_γ [r_z, u]`. -/
theorem n77_ak6_P410_one_lower {z : ℂ} (hz : z.im < 0) {γ : ℝ → ℂ} {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (hγc : ContinuousOn γ (Ioo t₀ t₁))
    (hγD : ∀ t ∈ Ioo t₀ t₁, 0 < (γ t).im ∧ ((γ t).re = z.re → -z.im < (γ t).im))
    {S : Set ℝ} (hS : S.Countable) (hγd : ∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t)
    (h₀ : Tendsto γ (𝓝[>] t₀) (𝓝 (conj z))) (h₁ : Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop)
    (hR : ∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re| ≤ R)
    (hi : IntegrableOn (fun t ↦ n77_ak5_dt (n77_ak5_r z) (γ t) * n77_ak5_u (γ t) * deriv γ t +
      n77_ak5_r z (γ t) * n77_ak5_dtb n77_ak5_u (γ t) * conj (deriv γ t)) (Ioo t₀ t₁)) :
    n77_ak2_f z = (2 / π) * n77_ak5_green (n77_ak5_r z) n77_ak5_u γ (Ioo t₀ t₁) := by
  have hz0 : z.im ≠ 0 := hz.ne
  have hb : |z.im| = -z.im := abs_of_neg hz
  have hbpos : 0 < |z.im| := abs_pos.2 hz0
  have hγD' : ∀ t ∈ Ioo t₀ t₁, ((γ t).re, (γ t).im) ∈ n77_ak6_dom z := fun t ht ↦
    n77_ak6_mem_dom (by rw [hb]; exact hγD t ht)
  have hEq : EqOn (fun t ↦ n77_ak5_dt (n77_ak5_r z) (γ t) * n77_ak5_u (γ t) * deriv γ t +
      n77_ak5_r z (γ t) * n77_ak5_dtb n77_ak5_u (γ t) * conj (deriv γ t))
      (fun t ↦ ((deriv γ t).re : ℂ) * n77_ak6_Pl z (γ t).re (γ t).im +
        ((deriv γ t).im : ℂ) * n77_ak6_Ql z (γ t).re (γ t).im) (Ioo t₀ t₁) := fun t ht ↦
    n77_ak6_integrand_lower hz0 (hγD' t ht) (deriv γ t)
  -- continuity of `Q` along the vertical ray
  have hcu := fun F hF ↦ n77_ak6_cont_u F hF z
  have hcr := n77_ak6_cont_r hz0
  have hQc : ContinuousOn (fun p : ℝ × ℝ ↦ n77_ak6_Ql z p.1 p.2) (n77_ak6_dom z) := by
    have c1 := hcu _ (by simp : n77_ak6_S n77_ak6_c0 ∈ _)
    have c2 := hcu _ (by simp : n77_ak6_S n77_ak6_c1 ∈ _)
    have c3 := hcu _ (by simp : n77_ak6_S n77_ak6_d0 ∈ _)
    have c4 := hcr _ (by simp : n77_ak6_R z ∈ _)
    have c5 := hcr _ (by simp : n77_ak6_Rx z ∈ _)
    have c6 := hcr _ (by simp : n77_ak6_Ry z ∈ _)
    simp only [n77_ak6_Ql, greenQ]
    fun_prop
  have hvert : ∀ y ∈ Ioi |z.im|,
      n77_ak6_Ql z z.re y = ∑' n : ℤ, n77_ak5_Q z.re (-(π * n / 12)) (-z.im) y n := by
    intro y hy
    rw [mem_Ioi, hb] at hy
    have h1 := n77_ak5_integrand_lower hz hy
    have hw : (((z.re : ℂ) + y * I).re, ((z.re : ℂ) + y * I).im) ∈ n77_ak6_dom z := by
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add]
      exact ⟨(neg_pos.2 hz).trans hy, fun _ ↦ by rw [hb]; exact hy⟩
    rw [n77_ak6_integrand_lower hz0 hw] at h1
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add] at h1
    rw [← h1, n77_ak6_vert, n77_ak6_Ql]
  have hint : IntegrableOn (fun s ↦ n77_ak6_Ql z z.re s) (Ioi |z.im|) := by
    obtain ⟨hm1, hm2⟩ := n77_ak6_modes z.re (a := -z.im) (neg_pos.2 hz) (fun n ↦ -(π * n / 12))
      n77_ak5_abs_s_neg
    have hmaps : MapsTo (fun s : ℝ ↦ (z.re, s)) (Ioi |z.im|) (n77_ak6_dom z) :=
      fun s hs ↦ show 0 < s ∧ (z.re = z.re → |z.im| < s) from ⟨hbpos.trans hs, fun _ ↦ hs⟩
    have hc : Continuous fun s : ℝ ↦ ((z.re, s) : ℝ × ℝ) := by fun_prop
    have hcQ := hQc.comp hc.continuousOn hmaps
    simp only [Function.comp_def] at hcQ
    rw [hb] at hcQ hvert ⊢
    refine (n77_ak6_integrable_tsum hm1 hm2 ?_).congr_fun (fun y hy ↦ (hvert y hy).symm)
      measurableSet_Ioi
    exact (hcQ.aestronglyMeasurable measurableSet_Ioi).congr
      ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall hvert))
  -- the tip bound
  have hsing : ∃ C ρ, 0 < ρ ∧ ∀ x y, (x, y) ∈ slitDom z.re |z.im| → |x - z.re| < ρ →
      |(y - |z.im|)| < ρ → y ≠ |z.im| →
      ‖n77_ak6_Ql z x y‖ ≤ C * |(y - |z.im|)| ^ (-(1 / 2) : ℝ) := by
    obtain ⟨C, ρ, hρ, hC⟩ := n77_ak6_sing z hz0
    refine ⟨C * (1 + 1 / |z.im|), ρ, hρ, fun x y hp hx hy hyb ↦ ?_⟩
    obtain ⟨hR1, hu, -, hd⟩ := hC x y hp hx hy hyb
    have hd := hd hz
    have hRn := norm_nonneg (n77_ak6_R z x y)
    have h0 := norm_nonneg (n77_ak6_S n77_ak6_c0 x y)
    have h1 := norm_nonneg (n77_ak6_S n77_ak6_c1 x y)
    have h2 := norm_nonneg (n77_ak6_S n77_ak6_d0 x y)
    have hC0 : 0 ≤ C := by linarith
    refine (n77_ak6_norm_greenQ_le _ _ _ _ _ _).trans ?_
    have e1 := n77_ak6_norm_half (n77_ak6_S n77_ak6_c1 x y) (n77_ak6_S n77_ak6_d0 x y) I norm_I
    calc _ ≤ (‖n77_ak6_R z x y‖ / |z.im|) * ‖n77_ak6_S n77_ak6_c0 x y‖ +
          ‖n77_ak6_R z x y‖ * (‖n77_ak6_S n77_ak6_c1 x y‖ + ‖n77_ak6_S n77_ak6_d0 x y‖) := by
          gcongr
      _ ≤ (‖n77_ak6_R z x y‖ / |z.im|) * C + ‖n77_ak6_R z x y‖ * C := by
          gcongr <;> linarith
      _ = C * ‖n77_ak6_R z x y‖ + C * (‖n77_ak6_R z x y‖ / |z.im|) := by ring
      _ = C * (1 + 1 / |z.im|) * ‖n77_ak6_R z x y‖ := by ring
      _ ≤ _ := by gcongr
  -- decay at `i∞`
  have hdecay : ∀ R ε : ℝ, 0 < ε → ∃ Y, ∀ x y, Y ≤ y → |x - z.re| ≤ R →
      ‖n77_ak6_Pl z x y‖ ≤ ε := by
    intro R ε hε
    obtain ⟨Y₁, -, hY₁⟩ := n77_ak6_u_decay ε hε
    refine ⟨max Y₁ (2 * |z.im| + 1), fun x y hy _ ↦ ?_⟩
    obtain ⟨hR1, -, hR2⟩ := n77_ak6_far z hz0 (x := x) (le_trans (le_max_right _ _) hy)
    have hu := hY₁ x y (le_trans (le_max_left _ _) hy)
    refine (n77_ak6_norm_greenP_le _ _ _ _ _ _).trans ?_
    have e1 := n77_ak6_norm_half (n77_ak6_S n77_ak6_c1 x y) (n77_ak6_S n77_ak6_d0 x y) I norm_I
    have h0 := norm_nonneg (n77_ak6_S n77_ak6_c0 x y)
    have h1 := norm_nonneg (n77_ak6_S n77_ak6_c1 x y)
    have h2 := norm_nonneg (n77_ak6_S n77_ak6_d0 x y)
    calc _ ≤ 1 * ‖n77_ak6_S n77_ak6_c0 x y‖ +
          1 * (‖n77_ak6_S n77_ak6_c1 x y‖ + ‖n77_ak6_S n77_ak6_d0 x y‖) := by gcongr
      _ ≤ ε := by linarith
  have h₀' : Tendsto γ (𝓝[>] t₀) (𝓝 ((z.re : ℂ) + (|z.im| : ℝ) * I)) := by
    convert h₀ using 2
    apply Complex.ext <;> simp [hb]
  have hR' : ∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re - z.re| ≤ R := by
    obtain ⟨R, hR⟩ := hR
    exact ⟨R + |z.re|, fun t ht ↦ (abs_sub _ _).trans (by linarith [hR t ht])⟩
  have key := greenForm_slit_path_integral hbpos (k := fun _ y ↦ -1 / (4 * (y : ℂ) ^ 2))
    (fun F hF ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
      rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [hcr _ (by simp), hcr _ (by simp), hcr _ (by simp), hcr _ (by simp),
        hcr _ (by simp), hcu _ (by simp), hcu _ (by simp), hcu _ (by simp), hcu _ (by simp),
        hcu _ (by simp)])
    (fun p hp ↦ n77_ak6_derivs_r hz0 hp) (fun p hp ↦ n77_ak6_derivs_u hp.1)
    (fun p hp ↦ ⟨n77_ak6_R_laplace hz0 hp, n77_ak6_u_laplace p.1 hp.1⟩)
    hsing hint hdecay ht hγc hγD' hS hγd h₀' h₁ hR' (hi.congr_fun hEq measurableSet_Ioo)
  rw [n77_ak5_P410_one_lower hz, n77_ak5_green, n77_ak5_green,
    setIntegral_congr_fun measurableSet_Ioo hEq]
  have key' : (∫ t in Ioo t₀ t₁, ((deriv γ t).re : ℂ) * n77_ak6_Pl z (γ t).re (γ t).im +
      ((deriv γ t).im : ℂ) * n77_ak6_Ql z (γ t).re (γ t).im) =
      ∫ s in Ioi |z.im|, n77_ak6_Ql z z.re s := key
  rw [key', hb]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun y (hy : -z.im < y) ↦ ?_
  have hw : (((z.re : ℂ) + y * I).re, ((z.re : ℂ) + y * I).im) ∈ n77_ak6_dom z := by
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
      add_zero, add_im, mul_im, zero_add]
    exact ⟨(neg_pos.2 hz).trans hy, fun _ ↦ by rw [hb]; exact hy⟩
  rw [n77_ak6_integrand_lower hz0 hw]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero, add_im, mul_im, zero_add]
  rw [n77_ak6_vert, n77_ak6_Ql]

/-- **Lemma P410 (1)**: for `z ∈ ℍ`, `f(z) = −(2/π)∫_z^{i∞}[u, r_z]`, and for `z ∈ ℍ₋`,
`f(z) = (2/π)∫_{z̄}^{i∞}[r_z, u]`, along any path in `ℍ` from `z` (resp. `z̄`) to `i∞` that does
not cross the branch cut of `r_z`.

Scope: `u`, `f`, `r_z` and `[F, G]` as in `n77_ak5_P410_one` (`r_z` the principal square root,
whose cut in `ℍ` is the segment from `Re z` to `Re z + i|Im z|`). A path is `γ` on an open
interval `(t₀, t₁)`, continuous, differentiable off a countable set, with `γ → z` (resp. `z̄`) at
`t₀`, `Im γ → ∞` with `Re γ` bounded at `t₁`, and Lebesgue-integrable integrand (a hypothesis).
The proof is the text's: `[F, G]` is closed for solutions of `Δ₀F = −F/(4y²)`, so it has a
primitive on the slit half-plane, which is compared with the vertical-ray case.
[formalises: v289 Lemma P410 (1)] -/
theorem n77_ak6_P410_one :
    (∀ z : ℂ, 0 < z.im → ∀ (γ : ℝ → ℂ) (t₀ t₁ : ℝ) (S : Set ℝ), t₀ < t₁ →
      ContinuousOn γ (Ioo t₀ t₁) →
      (∀ t ∈ Ioo t₀ t₁, 0 < (γ t).im ∧ ((γ t).re = z.re → z.im < (γ t).im)) →
      S.Countable → (∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t) →
      Tendsto γ (𝓝[>] t₀) (𝓝 z) → Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop →
      (∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re| ≤ R) →
      IntegrableOn (fun t ↦ n77_ak5_dt n77_ak5_u (γ t) * n77_ak5_r z (γ t) * deriv γ t +
        n77_ak5_u (γ t) * n77_ak5_dtb (n77_ak5_r z) (γ t) * conj (deriv γ t)) (Ioo t₀ t₁) →
      n77_ak2_f z = -(2 / π) * n77_ak5_green n77_ak5_u (n77_ak5_r z) γ (Ioo t₀ t₁)) ∧
    ∀ z : ℂ, z.im < 0 → ∀ (γ : ℝ → ℂ) (t₀ t₁ : ℝ) (S : Set ℝ), t₀ < t₁ →
      ContinuousOn γ (Ioo t₀ t₁) →
      (∀ t ∈ Ioo t₀ t₁, 0 < (γ t).im ∧ ((γ t).re = z.re → -z.im < (γ t).im)) →
      S.Countable → (∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t) →
      Tendsto γ (𝓝[>] t₀) (𝓝 (conj z)) → Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop →
      (∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re| ≤ R) →
      IntegrableOn (fun t ↦ n77_ak5_dt (n77_ak5_r z) (γ t) * n77_ak5_u (γ t) * deriv γ t +
        n77_ak5_r z (γ t) * n77_ak5_dtb n77_ak5_u (γ t) * conj (deriv γ t)) (Ioo t₀ t₁) →
      n77_ak2_f z = (2 / π) * n77_ak5_green (n77_ak5_r z) n77_ak5_u γ (Ioo t₀ t₁) :=
  ⟨fun _ hz _ _ _ _ ht hc hD hS hd h₀ h₁ hR hi ↦
      n77_ak6_P410_one_upper hz ht hc hD hS hd h₀ h₁ hR hi,
    fun _ hz _ _ _ _ ht hc hD hS hd h₀ h₁ hR hi ↦
      n77_ak6_P410_one_lower hz ht hc hD hS hd h₀ h₁ hR hi⟩

/-- **Lemma P410** (given Cohen's symmetry): (1) the Green's-form integrals along arbitrary paths
not crossing the branch cut, (2) the exact Fricke law `f(−1/(2z)) + √2z·f(−z) = H_{W₂}(z)` with
the text's integral `H_{W₂}` (`n77_ak4_Hint`), holomorphic on `Re z > 0`, and (3) its value at
rational `x > 0`.

Scope: as in `n77_ak6_P410_one`, `n77_ak4_P410_two` and `n77_ak3_P410_three`; Cohen's symmetry
enters on the imaginary axis (`n77_ak2_Cohen`, a hypothesis) for (2) and (3); paths in (1) are
piecewise differentiable with integrable integrand; (2) is proved through the Lewis–Zagier period
function rather than from (1) by the `W₂` substitution.
[formalises: v289 Lemma P410 (given Cohen 1988 symmetry)] -/
theorem n77_ak6_P410 (h : n77_ak2_Cohen) :
    ((∀ z : ℂ, 0 < z.im → ∀ (γ : ℝ → ℂ) (t₀ t₁ : ℝ) (S : Set ℝ), t₀ < t₁ →
      ContinuousOn γ (Ioo t₀ t₁) →
      (∀ t ∈ Ioo t₀ t₁, 0 < (γ t).im ∧ ((γ t).re = z.re → z.im < (γ t).im)) →
      S.Countable → (∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t) →
      Tendsto γ (𝓝[>] t₀) (𝓝 z) → Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop →
      (∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re| ≤ R) →
      IntegrableOn (fun t ↦ n77_ak5_dt n77_ak5_u (γ t) * n77_ak5_r z (γ t) * deriv γ t +
        n77_ak5_u (γ t) * n77_ak5_dtb (n77_ak5_r z) (γ t) * conj (deriv γ t)) (Ioo t₀ t₁) →
      n77_ak2_f z = -(2 / π) * n77_ak5_green n77_ak5_u (n77_ak5_r z) γ (Ioo t₀ t₁)) ∧
    ∀ z : ℂ, z.im < 0 → ∀ (γ : ℝ → ℂ) (t₀ t₁ : ℝ) (S : Set ℝ), t₀ < t₁ →
      ContinuousOn γ (Ioo t₀ t₁) →
      (∀ t ∈ Ioo t₀ t₁, 0 < (γ t).im ∧ ((γ t).re = z.re → -z.im < (γ t).im)) →
      S.Countable → (∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t) →
      Tendsto γ (𝓝[>] t₀) (𝓝 (conj z)) → Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop →
      (∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re| ≤ R) →
      IntegrableOn (fun t ↦ n77_ak5_dt (n77_ak5_r z) (γ t) * n77_ak5_u (γ t) * deriv γ t +
        n77_ak5_r z (γ t) * n77_ak5_dtb n77_ak5_u (γ t) * conj (deriv γ t)) (Ioo t₀ t₁) →
      n77_ak2_f z = (2 / π) * n77_ak5_green (n77_ak5_r z) n77_ak5_u γ (Ioo t₀ t₁)) ∧
    (DifferentiableOn ℂ n77_ak4_Hint {z : ℂ | 0 < z.re} ∧ ∀ z : ℂ, 0 < z.re → z.im ≠ 0 →
      n77_ak2_f (-1 / (2 * z)) + (√2 * z) * n77_ak2_f (-z) = n77_ak4_Hint z) ∧
    ∀ x : ℚ, 0 < x → n77_ae1_H x = n77_ak4_Hint (x : ℂ) :=
  ⟨n77_ak6_P410_one, n77_ak4_P410_two h, n77_ak4_P410_three h⟩

end MockTheta.N77
