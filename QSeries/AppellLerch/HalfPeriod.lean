module

public import QSeries.AppellLerch.ZChange
public import QSeries.AppellLerch.Special
import Mathlib.Tactic

/-!
# The Appell–Lerch sum `m(1, q, z)` at the half-period `z = q^{1/2}`

Product identities in a complete normed field, `‖q‖ < 1`:

* `qPochhammerInf_mul_neg`: `(a; q)∞(−a; q)∞ = (a²; q²)∞`;
* `qPochhammerInf_even_mul_odd`: `(a; q)∞ = (a; q²)∞(aq; q²)∞`;
* `qPochhammerInf_neg_mul_odd`: Euler's `(−q; q)∞(q; q²)∞ = 1`.

For `r ∈ ℂ`, `0 < |r| < 1` (so `r = q^{1/2}` for `q = r²`):

* `hasSum_phi`: `φ(r) = Σ_{n∈ℤ} r^{n²} = j(−r; r²) = (−r; r²)∞²(r²; r²)∞`;
* `jTheta_neg_mul_neg_one_mul`: `j(−r; r²)·j(−1; r²)·j(r; r²) = 2(r²; r²)∞³`;
* `appellLerch_one_half_period`:
  `m(1, r², r) = m(1, r², −1) − φ(r)⁴/(4(r²; r²)∞³)`,
  from the change of `z`. With `appellLerch_one_sub_eq_weierP` this is
  `P(−1; q) − P(q^{1/2}; q) = φ(q^{1/2})⁴/4`, a form of Jacobi's four-squares theorem.
-/

@[expose] public section

namespace QSeries.AppellLerch

open Filter Topology Finset QSeries.Identities QSeries.Analytic

section field

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜] {q : 𝕜}

omit [CompleteSpace 𝕜] in
/-- `|q²| < 1` for `|q| < 1`. -/
theorem norm_sq_lt_one (hq : ‖q‖ < 1) : ‖q ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero

/-- `(a; q)∞(−a; q)∞ = (a²; q²)∞`. -/
theorem qPochhammerInf_mul_neg (hq : ‖q‖ < 1) (a : 𝕜) :
    qPochhammerInf a q * qPochhammerInf (-a) q = qPochhammerInf (a ^ 2) (q ^ 2) := by
  refine ((hasProd_qPochhammerInf a hq).mul (hasProd_qPochhammerInf (-a) hq)).unique ?_
  convert hasProd_qPochhammerInf (a ^ 2) (norm_sq_lt_one hq) using 2 with k
  ring

/-- `(a; q)∞ = (a; q²)∞(aq; q²)∞`. -/
theorem qPochhammerInf_even_mul_odd (hq : ‖q‖ < 1) (a : 𝕜) :
    qPochhammerInf a q = qPochhammerInf a (q ^ 2) * qPochhammerInf (a * q) (q ^ 2) := by
  have hq2 := norm_sq_lt_one hq
  refine (hasProd_qPochhammerInf a hq).unique (HasProd.even_mul_odd ?_ ?_)
  · convert hasProd_qPochhammerInf a hq2 using 2 with k; ring
  · convert hasProd_qPochhammerInf (a * q) hq2 using 2 with k; ring

/-- `(q²; q²)∞ ≠ 0`. -/
theorem qPochhammerInf_sq_ne_zero (hq : ‖q‖ < 1) : qPochhammerInf (q ^ 2) (q ^ 2) ≠ 0 :=
  qPochhammerInf_self_ne_zero (norm_sq_lt_one hq)

/-- Euler: `(−q; q)∞(q; q²)∞ = 1`. -/
theorem qPochhammerInf_neg_mul_odd (hq : ‖q‖ < 1) :
    qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) = 1 := by
  have h1 := qPochhammerInf_mul_neg hq q
  have h2 := qPochhammerInf_even_mul_odd hq q
  rw [show q * q = q ^ 2 by ring] at h2
  rw [h2] at h1
  have h0 := qPochhammerInf_sq_ne_zero hq
  have h3 : qPochhammerInf (q ^ 2) (q ^ 2) *
      (qPochhammerInf (-q) q * qPochhammerInf q (q ^ 2) - 1) = 0 := by linear_combination h1
  exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left h0)

/-- `φ(r) = Σ_{n∈ℤ} r^{n²} = j(−r; r²)`. -/
theorem hasSum_phi {r : 𝕜} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    HasSum (fun n : ℤ ↦ r ^ n.natAbs ^ 2) (jTheta (r ^ 2) (-r)) := by
  have h := hasSum_jTheta (pow_ne_zero 2 hr0) (norm_sq_lt_one hr) (neg_ne_zero.mpr hr0)
  refine h.congr_fun fun n ↦ ?_
  have h1 : ((-1 : 𝕜) ^ n) * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
  have h2 : (r ^ 2) ^ zChoose2 n * r ^ n = r ^ n.natAbs ^ 2 := by
    rw [← zpow_natCast r 2, ← zpow_mul, ← zpow_add₀ hr0, ← zpow_natCast r (n.natAbs ^ 2)]
    congr 1
    have := zChoose2_mul_two n
    push_cast
    rw [sq_abs]
    linear_combination this
  rw [neg_eq_neg_one_mul r, mul_zpow, ← h2]
  linear_combination (-((r ^ 2) ^ zChoose2 n * r ^ n)) * h1

omit [CompleteSpace 𝕜] in
/-- `j(−r; r²) = (−r; r²)∞²(r²; r²)∞`. -/
theorem jTheta_sq_neg {r : 𝕜} (hr0 : r ≠ 0) :
    jTheta (r ^ 2) (-r) = qPochhammerInf (-r) (r ^ 2) ^ 2 * qPochhammerInf (r ^ 2) (r ^ 2) := by
  rw [jTheta, show r ^ 2 / -r = -r by field_simp]; ring

omit [CompleteSpace 𝕜] in
/-- `j(r; r²) = (r; r²)∞²(r²; r²)∞`. -/
theorem jTheta_sq_self {r : 𝕜} (hr0 : r ≠ 0) :
    jTheta (r ^ 2) r = qPochhammerInf r (r ^ 2) ^ 2 * qPochhammerInf (r ^ 2) (r ^ 2) := by
  rw [jTheta, show r ^ 2 / r = r by field_simp]; ring

/-- `j(−r; r²)·j(−1; r²)·j(r; r²) = 2(r²; r²)∞³`. -/
theorem jTheta_neg_mul_neg_one_mul {r : 𝕜} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    jTheta (r ^ 2) (-r) * jTheta (r ^ 2) (-1) * jTheta (r ^ 2) r =
      2 * qPochhammerInf (r ^ 2) (r ^ 2) ^ 3 := by
  have hq := norm_sq_lt_one hr
  have h1 := qPochhammerInf_mul_neg hq r
  have h2 := qPochhammerInf_neg_mul_odd hq
  rw [jTheta_sq_neg hr0, jTheta_sq_self hr0, jTheta_neg_one hq]
  set A := qPochhammerInf r (r ^ 2)
  set B := qPochhammerInf (-r) (r ^ 2)
  set N := qPochhammerInf (-r ^ 2) (r ^ 2)
  set O := qPochhammerInf (r ^ 2) ((r ^ 2) ^ 2)
  set J := qPochhammerInf (r ^ 2) (r ^ 2)
  have h3 : A * B * N = 1 := by rw [h1]; linear_combination h2
  linear_combination (2 * J ^ 3 * (A * B * N + 1)) * h3

end field

/-- **The Appell–Lerch sum at the half-period**: for `0 < |r| < 1`, with `φ(r) = j(−r; r²)`
(`hasSum_phi`), `m(1, r², r) = m(1, r², −1) − φ(r)⁴/(4(r²; r²)∞³)`. -/
theorem appellLerch_one_half_period {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    appellLerch 1 (r ^ 2) r = appellLerch 1 (r ^ 2) (-1) -
      jTheta (r ^ 2) (-r) ^ 4 / (4 * qPochhammerInf (r ^ 2) (r ^ 2) ^ 3) := by
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq := norm_sq_lt_one hr
  have hrn := norm_pos_iff.mpr hr0
  have hrz : ∀ k : ℤ, r ≠ (r ^ 2) ^ k := fun k h ↦ by
    have h1 : ‖r‖ ^ (1 : ℤ) = ‖r‖ ^ (2 * k) := by
      rw [zpow_one, ← norm_zpow, zpow_mul, zpow_ofNat, ← h]
    have := zpow_right_injective₀ hrn hr.ne h1
    omega
  have hJ := qPochhammerInf_self_ne_zero hq
  have hj1 := jTheta_ne_zero hq0 hq (by norm_num : (-1 : ℂ) ≠ 0) (neg_one_ne_zpow two_ne_zero hq)
  have hjr := jTheta_ne_zero hq0 hq hr0 hrz
  have h := appellLerch_one_sub_neg_one hq0 hq hr0 hrz
  have hk := jTheta_neg_mul_neg_one_mul hr0 hr
  rw [sub_eq_iff_eq_add.mp h]
  set φ := jTheta (r ^ 2) (-r)
  set a := jTheta (r ^ 2) (-1)
  set b := jTheta (r ^ 2) r
  set J := qPochhammerInf (r ^ 2) (r ^ 2)
  have e : J ^ 3 * φ ^ 2 / (a ^ 2 * b ^ 2) = φ ^ 4 / (4 * J ^ 3) := by
    have h4 : (4 : ℂ) * J ^ 3 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 3 hJ)
    rw [div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 hj1) (pow_ne_zero 2 hjr)) h4]
    linear_combination (-(φ ^ 2) * (φ * a * b + 2 * J ^ 3)) * hk
  rw [e]; ring

end QSeries.AppellLerch
