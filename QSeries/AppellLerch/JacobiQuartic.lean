module

public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Tactic

/-!
# Jacobi's quartic theta identity `φ(r)⁴ − φ(−r)⁴ = 16r·ψ(r²)⁴`

For `r ∈ ℂ`, `0 < |r| < 1`, with `φ(r) = j(−r; r²)`, `φ(−r) = j(r; r²)` (`hasSum_phi`) and
`ψ(r²) = (r²; r²)∞(−r²; r²)∞²` (`hasSum_psi`, `jTheta_neg_one`):

* `jTheta_quartic`: `j(−r; r²)⁴ − j(r; r²)⁴ = 16r·(r²; r²)∞⁴(−r²; r²)∞⁸`;
* `qPochhammerInf_quartic`: `(−r; r²)∞⁸ − (r; r²)∞⁸ = 16r·(−r²; r²)∞⁸`
  (Jacobi's "aequatio identica satis abstrusa").

The proof compares two evaluations of `m(1, r², −r) − m(1, r², r)`: the half-period values
(`appellLerch_one_half_period` at `±r`) and the change of `z` (`appellLerch_sub`).
-/

@[expose] public section

namespace QSeries.AppellLerch

open QSeries.Identities QSeries.Analytic

/-- `r ∉ (r²)^ℤ` for `0 < |r| < 1`. -/
theorem ne_sq_zpow {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) (k : ℤ) : r ≠ (r ^ 2) ^ k := fun h ↦ by
  have hrn := norm_pos_iff.mpr hr0
  have h1 : ‖r‖ ^ (1 : ℤ) = ‖r‖ ^ (2 * k) := by
    rw [zpow_one, ← norm_zpow, zpow_mul, zpow_ofNat, ← h]
  have := zpow_right_injective₀ hrn hr.ne h1
  omega

/-- **Jacobi's quartic identity** in theta functions:
`j(−r; r²)⁴ − j(r; r²)⁴ = 16r·(r²; r²)∞⁴(−r²; r²)∞⁸`, that is `φ(r)⁴ − φ(−r)⁴ = 16r·ψ(r²)⁴`. -/
theorem jTheta_quartic {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    jTheta (r ^ 2) (-r) ^ 4 - jTheta (r ^ 2) r ^ 4 =
      16 * r * qPochhammerInf (r ^ 2) (r ^ 2) ^ 4 * qPochhammerInf (-r ^ 2) (r ^ 2) ^ 8 := by
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq := norm_sq_lt_one hr
  have hnr0 : -r ≠ 0 := neg_ne_zero.mpr hr0
  have hnr : ‖-r‖ < 1 := by rwa [norm_neg]
  have hz : ∀ k : ℤ, r ≠ (r ^ 2) ^ k := ne_sq_zpow hr0 hr
  have hnz : ∀ k : ℤ, -r ≠ (r ^ 2) ^ k := fun k ↦ by
    have := ne_sq_zpow hnr0 hnr k
    rwa [neg_sq] at this
  have hJ := qPochhammerInf_self_ne_zero hq
  have hj := jTheta_ne_zero hq0 hq hr0 hz
  have hjn := jTheta_ne_zero hq0 hq hnr0 hnz
  have h1 := appellLerch_one_half_period hr0 hr
  have h2 := appellLerch_one_half_period hnr0 hnr
  rw [neg_sq, neg_neg] at h2
  have h3 := appellLerch_sub hq0 hq one_ne_zero hr0 hnr0 hz hnz (by simpa using hz)
    (by simpa using hnz)
  have h4 : jTheta (r ^ 2) (1 * r * -r) = jTheta (r ^ 2) (-1) := by
    have := jTheta_mul_q hq0 hq (by norm_num : (-1 : ℂ) ≠ 0)
    rw [show 1 * r * -r = r ^ 2 * -1 by ring, this]; ring
  have h5 : -r / r = -1 := by field_simp
  have hk := jTheta_neg_mul_neg_one_mul hr0 hr
  have hE : jTheta (r ^ 2) (-1) =
      2 * qPochhammerInf (-r ^ 2) (r ^ 2) ^ 2 * qPochhammerInf (r ^ 2) (r ^ 2) := jTheta_neg_one hq
  rw [h4, h5, one_mul, one_mul, h1, h2] at h3
  generalize jTheta (r ^ 2) (-r) = φ at h3 hk hjn ⊢
  generalize jTheta (r ^ 2) r = b at h3 hk hj ⊢
  generalize qPochhammerInf (r ^ 2) (r ^ 2) = J at h3 hk hE hJ ⊢
  generalize qPochhammerInf (-r ^ 2) (r ^ 2) = E at hE ⊢
  generalize appellLerch 1 (r ^ 2) (-1) = M at h3
  generalize jTheta (r ^ 2) (-1) = a at h3 hk hE
  subst hE
  field_simp at h3
  have hφb : φ * b * E ^ 2 = J ^ 2 := by
    have : J * (φ * b * E ^ 2 - J ^ 2) = 0 := by linear_combination hk / 2
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hJ
    · linear_combination h
  have h6 : b ^ 2 * φ ^ 2 * (φ ^ 4 - b ^ 4 - 16 * r * J ^ 4 * E ^ 8) = 0 := by
    linear_combination h3 - 16 * r * J ^ 4 * E ^ 4 * (φ * b * E ^ 2 + J ^ 2) * hφb
  have h7 : b ^ 2 * φ ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hj) (pow_ne_zero 2 hjn)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h6).resolve_left h7)

/-- **Jacobi's quartic identity** in products: `(−r; r²)∞⁸ − (r; r²)∞⁸ = 16r·(−r²; r²)∞⁸`. -/
theorem qPochhammerInf_quartic {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    qPochhammerInf (-r) (r ^ 2) ^ 8 - qPochhammerInf r (r ^ 2) ^ 8 =
      16 * r * qPochhammerInf (-r ^ 2) (r ^ 2) ^ 8 := by
  have hJ := qPochhammerInf_self_ne_zero (norm_sq_lt_one hr)
  have h := jTheta_quartic hr0 hr
  rw [jTheta_sq_neg hr0, jTheta_sq_self hr0] at h
  have h4 := pow_ne_zero 4 hJ
  refine mul_right_cancel₀ h4 ?_
  linear_combination h

end QSeries.AppellLerch
