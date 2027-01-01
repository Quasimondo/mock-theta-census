module

public import MockTheta.N14AppellLerch
public import QSeries.AppellLerch.WeierstrassP
public import QSeries.AppellLerch.HalfPeriod
import Mathlib.Tactic

/-!
# Lemma P22 (v65): `m(1, q, ζ)` through the Weierstrass-type function `P`

`P(ζ; q) = −Σ_{k≥0} ζqᵏ/(1 − ζqᵏ)² − Σ_{k≥1} (qᵏ/ζ)/(1 − qᵏ/ζ)²` (v64, `n14_P`) and
`φ(r) = Σ_{n∈ℤ} r^{n²}` (`n14_phi`).

* `n14_lemmaP22`: `m(1, q, ζ) = 𝔪(q) + [P(ζ; q) − P(−1; q)]/(q; q)∞³` for `ζ ∉ q^ℤ`, and
  `m(1, q, q^{1/2}) = 𝔪(q) − φ(q^{1/2})⁴/(4(q; q)∞³)`.
* `n14_P_neg_one_sub`: the consequence `P(−1; q) − P(q^{1/2}; q) = φ(q^{1/2})⁴/4`.

The first clause is the change of `z` in `m` at `x = 1` together with the formula for
`P(ζ) − P(z₀)` as a quotient of theta functions (`QSeries.AppellLerch.weierP_sub`); the second
is the change of `z` and product identities.
-/

@[expose] public section

namespace MockTheta.N14

open Finset QSeries.AppellLerch QSeries.Identities

variable {q : ℂ}

/-- `P(ζ; q) = −Σ_{k≥0} ζqᵏ/(1 − ζqᵏ)² − Σ_{k≥1} (qᵏ/ζ)/(1 − qᵏ/ζ)²` (v64). -/
noncomputable def n14_P (ζ q : ℂ) : ℂ :=
  -(∑' k : ℕ, ζ * q ^ k / (1 - ζ * q ^ k) ^ 2) -
    ∑' k : ℕ, q ^ (k + 1) / ζ / (1 - q ^ (k + 1) / ζ) ^ 2

/-- `φ(r) = Σ_{n∈ℤ} r^{n²}`. -/
noncomputable def n14_phi (r : ℂ) : ℂ := ∑' n : ℤ, r ^ n.natAbs ^ 2

theorem n14_P_eq (hq0 : q ≠ 0) (hq : ‖q‖ < 1) {ζ : ℂ} (hζ0 : ζ ≠ 0)
    (hζ : ∀ k : ℤ, ζ ≠ q ^ k) : n14_P ζ q = weierP q ζ :=
  (weierP_eq_nat hq0 hq hζ0 hζ).symm

theorem n14_phi_eq {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) : n14_phi r = n14_j (-r) (r ^ 2) :=
  (hasSum_phi hr0 hr).tsum_eq

/-- **Lemma P22** (v65): for `ζ ∉ q^ℤ`,
`m(1, q, ζ) = 𝔪(q) + [P(ζ; q) − P(−1; q)]/(q; q)∞³`; in particular
`m(1, q, q^{1/2}) = 𝔪(q) − φ(q^{1/2})⁴/(4(q; q)∞³)`.

Scope: `q ∈ ℂ`, `0 < |q| < 1`, `ζ ≠ 0`; `𝔪(q) = m(1, q, −1)` (`n14_frakm`, with the Lambert
series `n14_frakm_eq`), `P` is `n14_P`, `φ(r) = Σ_{n∈ℤ} r^{n²}` (`n14_phi`). The second clause
is stated for `q = r²`, `0 < |r| < 1`, so both square roots `r = q^{1/2}` are covered.
[formalises: v65 Lemma P22] -/
theorem n14_lemmaP22 :
    (∀ q : ℂ, q ≠ 0 → ‖q‖ < 1 → ∀ ζ : ℂ, ζ ≠ 0 → (∀ k : ℤ, ζ ≠ q ^ k) →
      n14_m 1 q ζ = n14_frakm q + (n14_P ζ q - n14_P (-1) q) / qPochhammerInf q q ^ 3) ∧
    ∀ r : ℂ, r ≠ 0 → ‖r‖ < 1 →
      n14_m 1 (r ^ 2) r =
        n14_frakm (r ^ 2) - n14_phi r ^ 4 / (4 * qPochhammerInf (r ^ 2) (r ^ 2) ^ 3) := by
  refine ⟨fun q hq0 hq ζ hζ0 hζ ↦ ?_, fun r hr0 hr ↦ ?_⟩
  · have h1 : (-1 : ℂ) ≠ 0 := by norm_num
    have hn := neg_one_ne_zpow (q := q) two_ne_zero hq
    rw [n14_P_eq hq0 hq hζ0 hζ, n14_P_eq hq0 hq h1 hn,
      ← appellLerch_one_sub_eq_weierP hq0 hq h1 hζ0 hn hζ]
    ring
  · rw [n14_phi_eq hr0 hr]
    exact appellLerch_one_half_period hr0 hr

/-- `P(−1; q) − P(q^{1/2}; q) = φ(q^{1/2})⁴/4` (v65, a form of Jacobi's four-squares theorem),
for `q = r²`, `0 < |r| < 1`. -/
theorem n14_P_neg_one_sub {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    n14_P (-1) (r ^ 2) - n14_P r (r ^ 2) = n14_phi r ^ 4 / 4 := by
  have hq0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have hq := norm_sq_lt_one hr
  have hrn := norm_pos_iff.mpr hr0
  have hrz : ∀ k : ℤ, r ≠ (r ^ 2) ^ k := fun k h ↦ by
    have h1 : ‖r‖ ^ (1 : ℤ) = ‖r‖ ^ (2 * k) := by
      rw [zpow_one, ← norm_zpow, zpow_mul, zpow_ofNat, ← h]
    have := zpow_right_injective₀ hrn hr.ne h1
    omega
  have hJ := qPochhammerInf_self_ne_zero hq
  have h1 := n14_lemmaP22.1 (r ^ 2) hq0 hq r hr0 hrz
  have h2 := n14_lemmaP22.2 r hr0 hr
  rw [h2] at h1
  field_simp at h1
  linear_combination h1 / 4

end MockTheta.N14
