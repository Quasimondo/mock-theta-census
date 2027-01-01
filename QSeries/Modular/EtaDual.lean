module

public import QSeries.Modular.ThetaSign
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# The eta transformation for `(q; q)_∞` and `(−q; q)_∞`

For `Im x > 0`, `q = e(x)`, `q̃ = e(−1/x)` and `p = e(−1/(2x))` (so `q̃ = p²`), with
`e(z) = e^{2πiz}` (`qOf`):

* `qPochhammerInf_self_dual`:
  `q̃^{1/24}·(q̃; q̃)_∞ = (−ix)^{1/2}·q^{1/24}·(q; q)_∞` (`η(−1/x) = (−ix)^{1/2}η(x)`);
* `qPochhammerInf_neg_self_dual`:
  `(−q; q)_∞ = 2^{−1/2}·q^{−1/24}·p^{−1/24}·(p; p²)_∞`, from the first at `x` and at `2x`
  (`(−q; q)_∞ = (q²; q²)_∞/(q; q)_∞`, `(p; p²)_∞ = (p; p)_∞/(p²; p²)_∞`).

Fractional powers are written with `qOf`: `q^α = qOf (α·x)`, `p^α = qOf (α·(−1/x)/2)`.

Source: `MockTheta/N24C.lean` (the constant `c·p^{1/8} = κ/(2P)` of v12 Theorem C; v6 §2).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace QSeries.Modular

open QSeries.Analytic

/-- `q̃^{1/24}·(q̃; q̃)_∞ = (−ix)^{1/2}·q^{1/24}·(q; q)_∞`, `q = e(x)`, `q̃ = e(−1/x)`. -/
theorem qPochhammerInf_self_dual {x : ℂ} (hx : 0 < x.im) :
    qOf (-1 / x / 24) * (qOf (-1 / x); qOf (-1 / x))_∞ =
      (-I * x) ^ (1 / 2 : ℂ) * (qOf (x / 24) * (qOf x; qOf x)_∞) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hx' : 0 < (-1 / x).im := by
    rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg]
    exact div_pos hx (normSq_pos.2 hx0)
  have h := eta_neg_inv hx
  rw [eta_eq_qPochhammerInf hx', eta_eq_qPochhammerInf hx] at h
  have e1 : qOf (-1 / x / 24) = cexp (2 * π * I * (-1 / x) / 24) := by
    rw [qOf]; congr 1; ring
  have e2 : qOf (x / 24) = cexp (2 * π * I * x / 24) := by
    rw [qOf]; congr 1; ring
  rw [e1, e2, h]

/-- `(−2ix)^{1/2} = √2·(−ix)^{1/2}`. -/
lemma neg_I_mul_two_mul_cpow_half (x : ℂ) :
    (-I * (2 * x)) ^ (1 / 2 : ℂ) = (√2 : ℝ) * (-I * x) ^ (1 / 2 : ℂ) := by
  have h2 : ((2 : ℝ) : ℂ).arg + (-I * x).arg ∈ Set.Ioc (-π) π := by
    rw [Complex.arg_ofReal_of_nonneg (by norm_num), zero_add]
    exact Complex.arg_mem_Ioc _
  rw [show -I * (2 * x) = ((2 : ℝ) : ℂ) * (-I * x) by push_cast; ring, Complex.mul_cpow h2,
    Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]
  push_cast
  rfl

/-- `(−q; q)_∞ = 2^{−1/2}·q^{−1/24}·p^{−1/24}·(p; p²)_∞` for `q = e(x)`, `p = e(−1/(2x))`,
`Im x > 0`. -/
theorem qPochhammerInf_neg_self_dual {x : ℂ} (hx : 0 < x.im) :
    (-qOf x; qOf x)_∞ = qOf (-x / 24) * qOf (1 / x / 48) / (√2 : ℝ) *
      (qOf (-1 / x / 2); qOf (-1 / x / 2) ^ 2)_∞ := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h, zero_im] at hx; exact lt_irrefl _ hx
  have hx2 : 0 < (2 * x).im := by simpa using hx
  have hxd : 0 < (-1 / x / 2).im := by
    have : (-1 / x / 2).im = x.im / normSq x / 2 := by
      rw [show -1 / x / 2 = -(x⁻¹) / 2 by ring, Complex.div_im]
      simp [inv_im]
      ring
    rw [this]
    exact div_pos (div_pos hx (normSq_pos.2 hx0)) two_pos
  have hq := norm_qOf_lt_one hx
  have hp := norm_qOf_lt_one hxd
  have h1 := qPochhammerInf_self_dual hx
  have h2 := qPochhammerInf_self_dual hx2
  have eq2 : qOf (2 * x) = qOf x ^ 2 := by rw [qOf_pow]; norm_num
  have ep : qOf (-1 / (2 * x)) = qOf (-1 / x / 2) := by congr 1; ring
  have epp : qOf (-1 / x) = qOf (-1 / x / 2) ^ 2 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  rw [neg_I_mul_two_mul_cpow_half, eq2, ep] at h2
  rw [epp] at h1
  have s1 := qPochhammerInf_split_sq (qOf (-1 / x / 2)) hp
  rw [← pow_two] at s1
  have s2 := qPochhammerInf_mul_neg_sq (qOf x) hq
  have hr0 : (0 : ℝ) < √2 := by positivity
  have hr : ((√2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
  have hA := qPochhammerInf_self_ne_zero hq
  have hsq : (-I * x) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]
    exact fun h ↦ mul_ne_zero (neg_ne_zero.2 I_ne_zero) hx0 h.1
  have x1 : qOf (-x / 24) * qOf (x / 24) = 1 := by
    rw [← qOf_add, show -x / 24 + x / 24 = 0 by ring, qOf, mul_zero, Complex.exp_zero]
  have x2 : qOf (2 * x / 24) = qOf (x / 24) ^ 2 := by
    rw [qOf_pow]; congr 1; push_cast; ring
  have x3 : qOf (-1 / x / 24) = qOf (-1 / (2 * x) / 24) ^ 2 := by
    rw [qOf_pow]; congr 1; push_cast; field_simp
  have x4 : qOf (1 / x / 48) * qOf (-1 / (2 * x) / 24) = 1 := by
    rw [← qOf_add, show 1 / x / 48 + -1 / (2 * x) / 24 = 0 by field_simp; ring, qOf, mul_zero,
      Complex.exp_zero]
  rw [x2] at h2
  rw [x3] at h1
  set a := qOf (x / 24)
  set a' := qOf (-x / 24)
  set d := qOf (-1 / (2 * x) / 24)
  set d' := qOf (1 / x / 48)
  set A := (qOf x; qOf x)_∞
  set B := (-qOf x; qOf x)_∞
  set P := (qOf (-1 / x / 2); qOf (-1 / x / 2))_∞
  set C := (qOf (-1 / x / 2); qOf (-1 / x / 2) ^ 2)_∞
  set D := (qOf (-1 / x / 2) ^ 2; qOf (-1 / x / 2) ^ 2)_∞
  set S := (-I * x) ^ (1 / 2 : ℂ)
  set r := ((√2 : ℝ) : ℂ)
  have ha : a ≠ 0 := qOf_ne_zero _
  have hd : d ≠ 0 := qOf_ne_zero _
  -- h1 : d² D = S a A;  h2 : d P = r S a² (q²; q²);  s1 : P = C D;  s2 : A B = (q²; q²)
  rw [← s2, s1] at h2
  have key : C = r * a * B * d := by
    apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero hsq ha) hA) hd)
    linear_combination d ^ 2 * h2 - d * C * h1
  rw [div_mul_eq_mul_div, eq_div_iff hr]
  linear_combination (-a' * d') * key - (B * r * d' * d) * x1 - (B * r) * x4

end QSeries.Modular
