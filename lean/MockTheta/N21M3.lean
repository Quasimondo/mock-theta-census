module

public import MockTheta.N21M1
public import MockTheta.N21M2
public import QSeries.Modular.RogersRamanujanHalf
import Mathlib.Tactic

/-!
# v24, Proposition M: the series `D(u)` at `u = 0, 1/b, b, b + 1/b`

For `Im x > 0`, `q = e(x)`, `p = e(−1/(2x))`, `r = p^{1/2}`, with `H(y; q)` (`n21_H x y`), its even
and odd parts `H_e`, `H_o` in `y`, and `H(y; p²)` (`n21_H (-1 / x) y`), the four values of
`D(u) = H_e(ζ; q)·H(−ζ̃p; p²) + H_o(ζ; q)·H(ζ̃p; p²)` of Step 4 of the proof of Proposition M:

* `n21_m_D0` (`u = 0`): `(2√2/√5)·sin(2π/5)·q^{1/40}·p^{−1/20}`;
* `n21_m_D1` (`u = 1/b`): `(2√2/√5)·sin(π/5)·q^{1/40}·p^{1/20}`;
* `n21_m_Db` (`u = b`): `(2√2/√5)·sin(π/5)·q^{−1/40}·p^{−1/20}`;
* `n21_m_Db1` (`u = b + 1/b`): `(2√2/√5)·sin(2π/5)·q^{−1/40}·p^{1/20}`.

Proof (Steps 1–4 of the text). By `N21M1`, `(q; q²)_∞` times `H_e(1)`, `H_o(1)`, `H_e(q^{1/2})`,
`H_o(q^{1/2})` is `G(q⁴)`, `q^{1/4}H(−q)`, `G(−q)`, `q^{3/4}H(q⁴)`, and `(−r²; r²)_∞` times
`H(±1; p²)`, `H(±p; p²)` is `G(±r)`, `H(±r)`. The modular laws of
`QSeries.Modular.RogersRamanujanHalf` express the first four by `G(±r)`, `H(±r)` (`n21_m_hE1`,
`n21_m_hO1`, `n21_m_hEb`, `n21_m_hOb`); in each bilinear form the terms with equal letters cancel
and the rest is a multiple of the Casoratian `H(1)H(−p) + H(−1)H(p) = 2` (`n21_m_collapse`, pure
algebra in the monomials `X = e(x/120)`, `Y = e(−1/(240x))`, `κ = e(1/120)`). The products are
removed by `(−p; p)_∞(p; p²)_∞ = 1` and the `η`-identity `n21_m_eta`.
-/

@[expose] public section

open Complex
open scoped QTheory Real

noncomputable section

namespace MockTheta.N21

open MockTheta.Z9 QSeries.Modular QSeries.Analytic

/-! ### The algebra of the collapse -/

/-- Step 3 of the proof of Proposition M as an identity between complex numbers. -/
lemma n21_m_collapse {P M Pp He1 Ho1 Heb Hob Ht1 Htm1 Htp Htmp g h g' h' A B X Y κ s : ℂ}
    (hX : X ≠ 0) (hY : Y ≠ 0) (hκ : κ ≠ 0) (hs : s ^ 2 = 2)
    (hE1 : P * He1 = X ^ 8 * (A * g + B * h))
    (hO1 : κ ^ 11 * (P * Ho1) = X ^ 8 * (A * κ ^ 12 * g' - B * h'))
    (hEb : κ ^ 11 * (P * Heb) = X ^ 2 * (B * κ ^ 12 * g' + A * h'))
    (hOb : P * Hob = X ^ 2 * (B * g - A * h))
    (h1 : M * Ht1 = Y * g) (hm1 : M * Htm1 = Y * κ * g')
    (hp : Y ^ 11 * (M * Htp) = h) (hmp : Y ^ 11 * κ ^ 11 * (M * Htmp) = h')
    (hC : Ht1 * Htmp + Htm1 * Htp = 2) (hM : M * Pp = 1) (hη : P * Pp = s * X ^ 5 * Y ^ 5) :
    Y ^ 6 * (He1 * Htmp + Ho1 * Htp) = s * A * X ^ 3 ∧
    He1 * Htm1 - Ho1 * Ht1 = s * B * X ^ 3 * Y ^ 6 ∧
    X ^ 3 * Y ^ 6 * (Heb * Htp + Hob * Htmp) = s * B ∧
    X ^ 3 * (Heb * Ht1 - Hob * Htm1) = s * A * Y ^ 6 := by
  have hM0 : M ≠ 0 := left_ne_zero_of_mul (hM ▸ one_ne_zero)
  have hs0 : s ≠ 0 := fun h0 ↦ by rw [h0] at hs; norm_num at hs
  have hK1 : κ ^ 11 * Y ^ 11 * M ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ hκ) (pow_ne_zero _ hY)) hM0
  have hK2 : κ ^ 11 * M ≠ 0 := mul_ne_zero (pow_ne_zero _ hκ) hM0
  -- the Casoratian in terms of `g, h, g', h'`
  have s2 : Y ^ 11 * κ ^ 11 * 2 * M ^ 2 = Y * (g * h' + κ ^ 12 * g' * h) := by
    linear_combination (-(Y ^ 11 * κ ^ 11 * M ^ 2)) * hC + (Y ^ 11 * κ ^ 11 * M * Htmp) * h1 +
      Y * g * hmp + κ ^ 11 * (Y ^ 11 * M * Htp) * hm1 + κ ^ 11 * Y * κ * g' * hp
  refine ⟨?_, ?_, ?_, ?_⟩
  · have s1 : κ ^ 11 * Y ^ 11 * (P * M * (He1 * Htmp + Ho1 * Htp)) =
        X ^ 8 * A * (g * h' + κ ^ 12 * g' * h) := by
      linear_combination (κ ^ 11 * Y ^ 11 * M * Htmp) * hE1 + X ^ 8 * (A * g + B * h) * hmp +
        (Y ^ 11 * M * Htp) * hO1 + X ^ 8 * (A * κ ^ 12 * g' - B * h') * hp
    have s3 : Y * P * (He1 * Htmp + Ho1 * Htp) = 2 * X ^ 8 * A * M :=
      mul_left_cancel₀ hK1 (by linear_combination Y * s1 - X ^ 8 * A * s2)
    have s4 : s * X ^ 5 * Y ^ 6 * (He1 * Htmp + Ho1 * Htp) = 2 * X ^ 8 * A := by
      linear_combination Pp * s3 - Y * (He1 * Htmp + Ho1 * Htp) * hη + 2 * X ^ 8 * A * hM
    exact mul_left_cancel₀ (mul_ne_zero hs0 (pow_ne_zero 5 hX))
      (by linear_combination s4 - A * X ^ 8 * hs)
  · have s1 : κ ^ 11 * (P * M * (He1 * Htm1 - Ho1 * Ht1)) =
        X ^ 8 * Y * B * (g * h' + κ ^ 12 * g' * h) := by
      linear_combination (κ ^ 11 * M * Htm1) * hE1 + κ ^ 11 * X ^ 8 * (A * g + B * h) * hm1 -
        (M * Ht1) * hO1 - X ^ 8 * (A * κ ^ 12 * g' - B * h') * h1
    have s3 : P * (He1 * Htm1 - Ho1 * Ht1) = 2 * X ^ 8 * B * Y ^ 11 * M :=
      mul_left_cancel₀ hK2 (by linear_combination s1 - X ^ 8 * B * s2)
    have s4 : s * X ^ 5 * Y ^ 5 * (He1 * Htm1 - Ho1 * Ht1) = 2 * X ^ 8 * B * Y ^ 11 := by
      linear_combination Pp * s3 - (He1 * Htm1 - Ho1 * Ht1) * hη + 2 * X ^ 8 * B * Y ^ 11 * hM
    exact mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hs0 (pow_ne_zero 5 hX)) (pow_ne_zero 5 hY))
      (by linear_combination s4 - B * X ^ 8 * Y ^ 11 * hs)
  · have s1 : κ ^ 11 * Y ^ 11 * (P * M * (Heb * Htp + Hob * Htmp)) =
        X ^ 2 * B * (g * h' + κ ^ 12 * g' * h) := by
      linear_combination (Y ^ 11 * M * Htp) * hEb + X ^ 2 * (B * κ ^ 12 * g' + A * h') * hp +
        (κ ^ 11 * Y ^ 11 * M * Htmp) * hOb + X ^ 2 * (B * g - A * h) * hmp
    have s3 : Y * P * (Heb * Htp + Hob * Htmp) = 2 * X ^ 2 * B * M :=
      mul_left_cancel₀ hK1 (by linear_combination Y * s1 - X ^ 2 * B * s2)
    have s4 : s * X ^ 5 * Y ^ 6 * (Heb * Htp + Hob * Htmp) = 2 * X ^ 2 * B := by
      linear_combination Pp * s3 - Y * (Heb * Htp + Hob * Htmp) * hη + 2 * X ^ 2 * B * hM
    exact mul_left_cancel₀ (mul_ne_zero hs0 (pow_ne_zero 2 hX))
      (by linear_combination s4 - B * X ^ 2 * hs)
  · have s1 : κ ^ 11 * (P * M * (Heb * Ht1 - Hob * Htm1)) =
        X ^ 2 * Y * A * (g * h' + κ ^ 12 * g' * h) := by
      linear_combination (M * Ht1) * hEb + X ^ 2 * (B * κ ^ 12 * g' + A * h') * h1 -
        κ ^ 11 * (M * Htm1) * hOb - κ ^ 11 * X ^ 2 * (B * g - A * h) * hm1
    have s3 : P * (Heb * Ht1 - Hob * Htm1) = 2 * X ^ 2 * A * Y ^ 11 * M :=
      mul_left_cancel₀ hK2 (by linear_combination s1 - X ^ 2 * A * s2)
    have s4 : s * X ^ 5 * Y ^ 5 * (Heb * Ht1 - Hob * Htm1) = 2 * X ^ 2 * A * Y ^ 11 := by
      linear_combination Pp * s3 - (Heb * Ht1 - Hob * Htm1) * hη + 2 * X ^ 2 * A * Y ^ 11 * hM
    exact mul_left_cancel₀
      (mul_ne_zero (mul_ne_zero hs0 (pow_ne_zero 2 hX)) (pow_ne_zero 5 hY))
      (by linear_combination s4 - A * X ^ 2 * Y ^ 11 * hs)

/-! ### The Rogers–Ramanujan sums and `rrG`, `rrH` -/

lemma n21_m_rG_qOf (y : ℂ) : n21_m_rG (qOf y) = cexp (2 * π * I * y / 60) * rrG y := by
  rw [rrG, ← mul_assoc, ← Complex.exp_add, n21_m_rG,
    show 2 * π * I * y / 60 + -(2 * π * I * y / 60) = 0 by ring, Complex.exp_zero, one_mul]

lemma n21_m_rH_qOf (y : ℂ) :
    n21_m_rH (qOf y) = cexp (-(2 * π * I * (11 * y) / 60)) * rrH y := by
  rw [rrH, ← mul_assoc, ← Complex.exp_add, n21_m_rH,
    show -(2 * π * I * (11 * y) / 60) + 2 * π * I * (11 * y) / 60 = 0 by ring,
    Complex.exp_zero, one_mul]

lemma n21_m_neg_qOf (y : ℂ) : -qOf y = qOf (y + 1 / 2) := by
  have h : qOf (1 / 2) = -1 := by
    rw [qOf, ← Complex.exp_pi_mul_I]; congr 1; ring
  rw [qOf_add, h]; ring

/-- `X = e(x/120)`. -/
def n21_m_X (x : ℂ) : ℂ := cexp (2 * π * I * x / 120)

/-- `Y = e(σ/60)`, `σ = −1/(4x)`. -/
def n21_m_Y (x : ℂ) : ℂ := cexp (2 * π * I * (-1 / (4 * x)) / 60)

/-- `κ = e(1/120)`. -/
def n21_m_kap : ℂ := cexp (2 * π * I / 120)

/-! ### The four series in `q` -/

/-- `(q; q²)_∞·H_e(1; q) = G(q⁴) = q^{1/15}(A g(σ) + B h(σ))` ((S3), (T1)). -/
lemma n21_m_hE1 {x : ℂ} (hx : 0 < x.im) :
    (qOf x; qOf x ^ 2)_∞ * n21_He x 1 =
      n21_m_X x ^ 8 * (rrCosA * rrG (-1 / (4 * x)) + rrCosB * rrH (-1 / (4 * x))) := by
  have h := n21_m_he_one (n21_m_norm_lt hx)
  rw [n21_m_qOf_four, qOf_pow x 4, n21_m_rG_qOf, show ((4 : ℕ) : ℂ) * x = 4 * x by norm_num,
    rrG_four_mul hx] at h
  rw [n21_He, n21_m_H_eq, n21_m_H_eq, h, n21_m_X, ← Complex.exp_nat_mul]
  congr 2; push_cast; ring

/-- `(q; q²)_∞·H_o(1; q) = q^{1/4}H(−q)` in terms of `g(σ + ½)`, `h(σ + ½)` ((S4), (T4)). -/
lemma n21_m_hO1 {x : ℂ} (hx : 0 < x.im) :
    n21_m_kap ^ 11 * ((qOf x; qOf x ^ 2)_∞ * n21_Ho x 1) =
      n21_m_X x ^ 8 * (rrCosA * n21_m_kap ^ 12 * rrG (-1 / (4 * x) + 1 / 2) -
        rrCosB * rrH (-1 / (4 * x) + 1 / 2)) := by
  have h := n21_m_ho_one (n21_m_norm_lt hx)
  rw [n21_m_qOf_four, n21_m_neg_qOf x, n21_m_rH_qOf, rrH_add_half hx] at h
  have e1 : n21_m_kap ^ 11 * (qOf (x / 4) * cexp (-(2 * π * I * (11 * (x + 1 / 2)) / 60))) =
      n21_m_X x ^ 8 := by
    rw [n21_m_kap, n21_m_X, qOf, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 : cexp (π * I / 5) = n21_m_kap ^ 12 := by
    rw [n21_m_kap, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  rw [n21_Ho, n21_m_H_eq, n21_m_H_eq, h, e2, ← e1]
  ring

/-- `(q; q²)_∞·H_e(q^{1/2}; q) = G(−q)` in terms of `g(σ + ½)`, `h(σ + ½)` ((S5), (T3)). -/
lemma n21_m_hEb {x : ℂ} (hx : 0 < x.im) :
    n21_m_kap ^ 11 * ((qOf x; qOf x ^ 2)_∞ * n21_He x (qOf (x / 2))) =
      n21_m_X x ^ 2 * (rrCosB * n21_m_kap ^ 12 * rrG (-1 / (4 * x) + 1 / 2) +
        rrCosA * rrH (-1 / (4 * x) + 1 / 2)) := by
  have h := n21_m_he_sq (n21_m_norm_lt hx)
  rw [n21_m_qOf_four, n21_m_qOf_half, n21_m_neg_qOf x, n21_m_rG_qOf, rrG_add_half hx] at h
  have e1 : n21_m_kap ^ 11 * cexp (2 * π * I * (x + 1 / 2) / 60) =
      n21_m_X x ^ 2 * n21_m_kap ^ 12 := by
    rw [n21_m_kap, n21_m_X, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul,
      ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; push_cast; ring
  have e2 : n21_m_kap ^ 12 * cexp (-(π * I / 5)) = 1 := by
    rw [n21_m_kap, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast; ring
  rw [n21_He, n21_m_H_eq, n21_m_H_eq, h]
  linear_combination (rrCosB * rrG (-1 / (4 * x) + 1 / 2) +
    rrCosA * cexp (-(π * I / 5)) * rrH (-1 / (4 * x) + 1 / 2)) * e1 +
    n21_m_X x ^ 2 * rrCosA * rrH (-1 / (4 * x) + 1 / 2) * e2

/-- `(q; q²)_∞·H_o(q^{1/2}; q) = q^{3/4}H(q⁴) = q^{1/60}(B g(σ) − A h(σ))` ((S6), (T2)). -/
lemma n21_m_hOb {x : ℂ} (hx : 0 < x.im) :
    (qOf x; qOf x ^ 2)_∞ * n21_Ho x (qOf (x / 2)) =
      n21_m_X x ^ 2 * (rrCosB * rrG (-1 / (4 * x)) - rrCosA * rrH (-1 / (4 * x))) := by
  have h := n21_m_ho_sq (n21_m_norm_lt hx)
  rw [n21_m_qOf_four, n21_m_qOf_half, qOf_pow x 4, n21_m_rH_qOf,
    show ((4 : ℕ) : ℂ) * x = 4 * x by norm_num, rrH_four_mul hx] at h
  have e1 : qOf (x / 4) ^ 3 * cexp (-(2 * π * I * (11 * (4 * x)) / 60)) = n21_m_X x ^ 2 := by
    rw [n21_m_X, qOf, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  rw [n21_Ho, n21_m_H_eq, n21_m_H_eq, h, ← e1]
  ring

/-! ### The four series in `p²` -/

/-- `(−r²; r²)_∞·H(1; r⁴) = G(r) = r^{1/60}g`, at `r = e(z/4)` ((S1)). -/
lemma n21_m_h1 {z : ℂ} (hz : 0 < z.im) :
    (-qOf (z / 4) ^ 2; qOf (z / 4) ^ 2)_∞ * n21_H z 1 =
      cexp (2 * π * I * (z / 4) / 60) * rrG (z / 4) := by
  rw [n21_m_H_eq, n21_m_h_one (n21_m_norm_lt hz), n21_m_rG_qOf]

/-- `(−r²; r²)_∞·H(−1; r⁴) = G(−r)` ((S1) at `−r`). -/
lemma n21_m_hm1 {z : ℂ} (hz : 0 < z.im) :
    (-qOf (z / 4) ^ 2; qOf (z / 4) ^ 2)_∞ * n21_H z (-1) =
      cexp (2 * π * I * (z / 4 + 1 / 2) / 60) * rrG (z / 4 + 1 / 2) := by
  rw [n21_m_H_eq, n21_m_h_neg_one (n21_m_norm_lt hz), n21_m_neg_qOf, n21_m_rG_qOf]

/-- `(−r²; r²)_∞·H(r²; r⁴) = H(r)` ((S2)). -/
lemma n21_m_hp {z : ℂ} (hz : 0 < z.im) :
    (-qOf (z / 4) ^ 2; qOf (z / 4) ^ 2)_∞ * n21_H z (qOf (z / 2)) =
      cexp (-(2 * π * I * (11 * (z / 4)) / 60)) * rrH (z / 4) := by
  rw [n21_m_H_eq, ← n21_m_qOf_half, n21_m_h_sq (n21_m_norm_lt hz), n21_m_rH_qOf]

/-- `(−r²; r²)_∞·H(−r²; r⁴) = H(−r)` ((S2) at `−r`). -/
lemma n21_m_hmp {z : ℂ} (hz : 0 < z.im) :
    (-qOf (z / 4) ^ 2; qOf (z / 4) ^ 2)_∞ * n21_H z (-qOf (z / 2)) =
      cexp (-(2 * π * I * (11 * (z / 4 + 1 / 2)) / 60)) * rrH (z / 4 + 1 / 2) := by
  rw [n21_m_H_eq, ← n21_m_qOf_half, n21_m_h_neg_sq (n21_m_norm_lt hz), n21_m_neg_qOf,
    n21_m_rH_qOf]

/-! ### The collapse -/

/-- The four bilinear forms in the monomials `X = e(x/120)`, `Y = e(−1/(240x))`. -/
lemma n21_m_four {x : ℂ} (hx : 0 < x.im) :
    n21_m_Y x ^ 6 * (n21_He x 1 * n21_H (-1 / x) (-n21_p x) +
        n21_Ho x 1 * n21_H (-1 / x) (n21_p x)) = ((√2 : ℝ) : ℂ) * rrCosA * n21_m_X x ^ 3 ∧
    n21_He x 1 * n21_H (-1 / x) (-1) - n21_Ho x 1 * n21_H (-1 / x) 1 =
      ((√2 : ℝ) : ℂ) * rrCosB * n21_m_X x ^ 3 * n21_m_Y x ^ 6 ∧
    n21_m_X x ^ 3 * n21_m_Y x ^ 6 * (n21_He x (qOf (x / 2)) * n21_H (-1 / x) (n21_p x) +
        n21_Ho x (qOf (x / 2)) * n21_H (-1 / x) (-n21_p x)) = ((√2 : ℝ) : ℂ) * rrCosB ∧
    n21_m_X x ^ 3 * (n21_He x (qOf (x / 2)) * n21_H (-1 / x) 1 -
        n21_Ho x (qOf (x / 2)) * n21_H (-1 / x) (-1)) =
      ((√2 : ℝ) : ℂ) * rrCosA * n21_m_Y x ^ 6 := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hz := im_neg_one_div_pos hx
  have eσ : -1 / x / 4 = -1 / (4 * x) := by field_simp
  have h1 := n21_m_h1 hz
  have hm1 := n21_m_hm1 hz
  have hp := n21_m_hp hz
  have hmp := n21_m_hmp hz
  have hC := n21_m_h_casorati (n21_m_norm_lt hz)
  rw [← n21_m_H_eq, ← n21_m_H_eq, ← n21_m_H_eq, ← n21_m_H_eq] at hC
  have hM := n21_m_euler_prod (q := qOf (-1 / x / 4) ^ 2)
    (norm_sq_lt_one (n21_m_norm_lt hz))
  rw [n21_m_qOf_half] at h1 hm1 hp hmp hC hM
  rw [eσ] at h1 hm1 hp hmp
  have hη := n21_m_eta hx
  rw [n21_p] at hη ⊢
  have s2 : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have eX5 : qOf (x / 24) = n21_m_X x ^ 5 := by
    rw [n21_m_X, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have eY5 : qOf (-1 / (48 * x)) = n21_m_Y x ^ 5 := by
    rw [n21_m_Y, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have e1 : cexp (2 * π * I * (-1 / (4 * x) + 1 / 2) / 60) = n21_m_Y x * n21_m_kap := by
    rw [n21_m_Y, n21_m_kap, ← Complex.exp_add]; congr 1; ring
  have e2 : n21_m_Y x ^ 11 * cexp (-(2 * π * I * (11 * (-1 / (4 * x))) / 60)) = 1 := by
    rw [n21_m_Y, ← Complex.exp_nat_mul, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast; ring
  have e3 : n21_m_Y x ^ 11 * n21_m_kap ^ 11 *
      cexp (-(2 * π * I * (11 * (-1 / (4 * x) + 1 / 2)) / 60)) = 1 := by
    rw [n21_m_Y, n21_m_kap, ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add,
      ← Complex.exp_add]
    convert Complex.exp_zero using 2
    push_cast; ring
  rw [eX5, eY5] at hη
  rw [e1] at hm1
  refine n21_m_collapse (X := n21_m_X x) (Y := n21_m_Y x) (κ := n21_m_kap)
    (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) (Complex.exp_ne_zero _) s2
    (n21_m_hE1 hx) (n21_m_hO1 hx) (n21_m_hEb hx) (n21_m_hOb hx) h1 hm1 ?_ ?_ hC hM hη
  · rw [hp]; linear_combination rrH (-1 / (4 * x)) * e2
  · rw [hmp]; linear_combination rrH (-1 / (4 * x) + 1 / 2) * e3

/-! ### Proposition M, algebraic part -/

lemma n21_m_sqrt_two_mul_A :
    ((√2 : ℝ) : ℂ) * rrCosA =
      2 * ((√2 : ℝ) : ℂ) / ((√5 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) := by
  rw [rrCosA, ← Real.cos_pi_div_two_sub, show π / 2 - 2 * π / 5 = π / 10 by ring]
  push_cast; ring

lemma n21_m_sqrt_two_mul_B :
    ((√2 : ℝ) : ℂ) * rrCosB =
      2 * ((√2 : ℝ) : ℂ) / ((√5 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) := by
  rw [rrCosB, ← Real.cos_pi_div_two_sub, show π / 2 - π / 5 = 3 * π / 10 by ring]
  push_cast; ring

lemma n21_m_X_cube (x : ℂ) : n21_m_X x ^ 3 = qOf (x / 40) := by
  rw [n21_m_X, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n21_m_X_cube_mul (x : ℂ) : n21_m_X x ^ 3 * qOf (-x / 40) = 1 := by
  rw [n21_m_X, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast; ring

lemma n21_m_Y_six (x : ℂ) : n21_m_Y x ^ 6 = qOf (-1 / (40 * x)) := by
  rw [n21_m_Y, qOf, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n21_m_Y_six_mul (x : ℂ) : n21_m_Y x ^ 6 * qOf (1 / (40 * x)) = 1 := by
  rw [n21_m_Y, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]
  convert Complex.exp_zero using 2
  push_cast; ring

/-- **Proposition M of v24, `u = 0`**:
`H_e(1; q)·H(−p; p²) + H_o(1; q)·H(p; p²) = (2√2/√5)·sin(2π/5)·q^{1/40}·p^{−1/20}`. -/
theorem n21_m_D0 {x : ℂ} (hx : 0 < x.im) :
    n21_He x 1 * n21_H (-1 / x) (-n21_p x) + n21_Ho x 1 * n21_H (-1 / x) (n21_p x) =
      2 * ((√2 : ℝ) : ℂ) / ((√5 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * qOf (x / 40) *
        qOf (1 / (40 * x)) := by
  have h := (n21_m_four hx).1
  rw [← n21_m_sqrt_two_mul_A, ← n21_m_X_cube]
  linear_combination qOf (1 / (40 * x)) * h -
    (n21_He x 1 * n21_H (-1 / x) (-n21_p x) + n21_Ho x 1 * n21_H (-1 / x) (n21_p x)) *
      n21_m_Y_six_mul x

/-- **Proposition M of v24, `u = 1/b`**:
`H_e(1; q)·H(−1; p²) − H_o(1; q)·H(1; p²) = (2√2/√5)·sin(π/5)·q^{1/40}·p^{1/20}`. -/
theorem n21_m_D1 {x : ℂ} (hx : 0 < x.im) :
    n21_He x 1 * n21_H (-1 / x) (-1) - n21_Ho x 1 * n21_H (-1 / x) 1 =
      2 * ((√2 : ℝ) : ℂ) / ((√5 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) * qOf (x / 40) *
        qOf (-1 / (40 * x)) := by
  rw [(n21_m_four hx).2.1, ← n21_m_sqrt_two_mul_B, ← n21_m_X_cube, ← n21_m_Y_six]

/-- **Proposition M of v24, `u = b`**:
`H_e(q^{1/2}; q)·H(p; p²) + H_o(q^{1/2}; q)·H(−p; p²) = (2√2/√5)·sin(π/5)·q^{−1/40}·p^{−1/20}`. -/
theorem n21_m_Db {x : ℂ} (hx : 0 < x.im) :
    n21_He x (qOf (x / 2)) * n21_H (-1 / x) (n21_p x) +
        n21_Ho x (qOf (x / 2)) * n21_H (-1 / x) (-n21_p x) =
      2 * ((√2 : ℝ) : ℂ) / ((√5 : ℝ) : ℂ) * ((Real.sin (π / 5) : ℝ) : ℂ) * qOf (-x / 40) *
        qOf (1 / (40 * x)) := by
  have h := (n21_m_four hx).2.2.1
  rw [← n21_m_sqrt_two_mul_B]
  linear_combination qOf (-x / 40) * qOf (1 / (40 * x)) * h -
    (n21_He x (qOf (x / 2)) * n21_H (-1 / x) (n21_p x) +
      n21_Ho x (qOf (x / 2)) * n21_H (-1 / x) (-n21_p x)) * n21_m_Y x ^ 6 *
      qOf (1 / (40 * x)) * n21_m_X_cube_mul x -
    (n21_He x (qOf (x / 2)) * n21_H (-1 / x) (n21_p x) +
      n21_Ho x (qOf (x / 2)) * n21_H (-1 / x) (-n21_p x)) * n21_m_Y_six_mul x

/-- **Proposition M of v24, `u = b + 1/b`**:
`H_e(q^{1/2}; q)·H(1; p²) − H_o(q^{1/2}; q)·H(−1; p²) = (2√2/√5)·sin(2π/5)·q^{−1/40}·p^{1/20}`. -/
theorem n21_m_Db1 {x : ℂ} (hx : 0 < x.im) :
    n21_He x (qOf (x / 2)) * n21_H (-1 / x) 1 - n21_Ho x (qOf (x / 2)) * n21_H (-1 / x) (-1) =
      2 * ((√2 : ℝ) : ℂ) / ((√5 : ℝ) : ℂ) * ((Real.sin (2 * π / 5) : ℝ) : ℂ) * qOf (-x / 40) *
        qOf (-1 / (40 * x)) := by
  have h := (n21_m_four hx).2.2.2
  rw [← n21_m_sqrt_two_mul_A, ← n21_m_Y_six]
  linear_combination qOf (-x / 40) * h -
    (n21_He x (qOf (x / 2)) * n21_H (-1 / x) 1 -
      n21_Ho x (qOf (x / 2)) * n21_H (-1 / x) (-1)) * n21_m_X_cube_mul x

end MockTheta.N21
