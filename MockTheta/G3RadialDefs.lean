module

public import MockTheta.G3Cor102
public import QSeries.Analytic.QPochhammerInf
public import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Tactic

/-!
# The g₃ paper, §4: the functions of the radial limits and the decomposition (4.3)

Over `ℂ`, for `‖Q‖ < 1`:

* `g3_j x Q = j(x, Q) = (x, Q/x, Q; Q)_∞`;
* `g3_g3 x Q = g₃(x, Q) = Σ_{n≥1} Q^{n(n−1)} / (x, Q/x; Q)_n`;
* `g3_gt x Q = g̃(x, Q) = Σ_{n≥1} (Q/x; Q)_{n−1} (x; Q)_n Qⁿ`;
* `g3_AL x Q Q_h = AL(x, Q)` of (4.4) and `g3_Mf x Q Q_h = M` of (4.1) in the variables
  `X = ζ_b^a q^A`, `Q = q^B`, `Q_h = ε q^{B/2}`;
* `g3_JL7`: the identity of Jang–Löbrich (arXiv:1504.05365v3, proof of Lemma 3.6, p. 8,
  combining their (2)–(5), with `(q)_∞²` as in their eq. (7)) — a cited result, used only as
  an explicit hypothesis.

`g3_decomp` is the substitution `z = XQ_h` (the algebraic part of v238 Lemma P319 (a), (4.3)).
-/

@[expose] public section

open Finset Complex QSeries.Analytic
open scoped QTheory

noncomputable section

namespace MockTheta.G3

/-- `j(x, Q) = (x; Q)_∞ (Q/x; Q)_∞ (Q; Q)_∞`. -/
def g3_j (x Q : ℂ) : ℂ := (x; Q)_∞ * (Q / x; Q)_∞ * (Q; Q)_∞

/-- `g₃(x, Q) = Σ_{n≥1} Q^{n(n−1)} / ((x; Q)_n (Q/x; Q)_n)`, over `n = i + 1`. -/
def g3_g3 (x Q : ℂ) : ℂ := ∑' i : ℕ, Q ^ ((i + 1) * i) / ((x; Q)_(i + 1) * (Q / x; Q)_(i + 1))

/-- `g̃(x, Q) = Σ_{n≥1} (Q/x; Q)_{n−1} (x; Q)_n Qⁿ`, over `n = i + 1`. -/
def g3_gt (x Q : ℂ) : ℂ := ∑' i : ℕ, (Q / x; Q)_i * (x; Q)_(i + 1) * Q ^ (i + 1)

/-- The Appell–Lerch term (4.4):
`AL = j(x, Q) / (x³ (Q; Q)_∞ j(xQ_h, Q)) · Σ_{n∈ℤ} (−x)ⁿ Q_h^{n²} / (1 − x^{−1} Q_h^{−1} Qⁿ)`. -/
def g3_AL (x Q Qh : ℂ) : ℂ :=
  g3_j x Q / (x ^ 3 * (Q; Q)_∞ * g3_j (x * Qh) Q) *
    ∑' n : ℤ, (-x) ^ n * Qh ^ (n ^ 2) / (1 - x⁻¹ * Qh⁻¹ * Q ^ n)

/-- The modular form (4.1) in the variables `x = ζ_b^a q^A`, `Q = q^B`, `Q_h = ε q^{B/2}`:
`M = (Q; Q)_∞² j(Q_h, Q)² / (x j(xQ_h, Q)² j(x, Q))`. -/
def g3_Mf (x Q Qh : ℂ) : ℂ :=
  (Q; Q)_∞ ^ 2 * g3_j Qh Q ^ 2 / (x * g3_j (x * Qh) Q ^ 2 * g3_j x Q)

/-- **Cited (Jang–Löbrich, arXiv:1504.05365v3, proof of Lemma 3.6, p. 8, (2)–(5) and (7)).**
For `‖Q‖ < 1` and `x, z` at which all denominators are nonzero,
`g₃(x, Q) = −x^{−1} + x^{−2} g̃(x, Q)
  + j(x, Q)/(x³ (Q)_∞ j(z, Q)) Σ_{n∈ℤ} (−z)ⁿ Q^{n(n−1)/2} / (1 − x^{−2} z Q^{n−1})
  + z (Q)_∞² j(x/z, Q) j(z/x, Q) / (x³ j(z, Q) j(x^{−1}, Q) j(x^{−2}z, Q))`. -/
def g3_JL7 : Prop :=
  ∀ x z Q : ℂ, ‖Q‖ < 1 → x ≠ 0 → z ≠ 0 → Q ≠ 0 → g3_j x Q ≠ 0 → g3_j z Q ≠ 0 →
    g3_j (x⁻¹ ^ 2 * z) Q ≠ 0 → (∀ n : ℤ, 1 - x⁻¹ ^ 2 * z * Q ^ (n - 1) ≠ 0) →
    g3_g3 x Q = -x⁻¹ + x⁻¹ ^ 2 * g3_gt x Q +
      g3_j x Q / (x ^ 3 * (Q; Q)_∞ * g3_j z Q) *
        ∑' n : ℤ, (-z) ^ n * Q ^ (n * (n - 1) / 2) / (1 - x⁻¹ ^ 2 * z * Q ^ (n - 1)) +
      z * (Q; Q)_∞ ^ 2 * g3_j (x / z) Q * g3_j (z / x) Q /
        (x ^ 3 * g3_j z Q * g3_j x⁻¹ Q * g3_j (x⁻¹ ^ 2 * z) Q)

/-! ### `j(x, Q)` -/

lemma g3_j_symm {Q : ℂ} (hQ0 : Q ≠ 0) (x : ℂ) : g3_j (Q / x) Q = g3_j x Q := by
  rw [g3_j, g3_j, div_div_cancel₀ hQ0]; ring

/-- `j(x^{−1}, Q) = −x^{−1} j(x, Q)`. -/
lemma g3_j_inv {Q : ℂ} (hQ : ‖Q‖ < 1) {x : ℂ} (hx : x ≠ 0) : g3_j x⁻¹ Q = -x⁻¹ * g3_j x Q := by
  unfold g3_j
  rw [qPochhammerInf_eq_one_sub_mul x⁻¹ hQ, qPochhammerInf_eq_one_sub_mul x hQ,
    show Q / x⁻¹ = x * Q by field_simp, show x⁻¹ * Q = Q / x by ring]
  field_simp
  ring

/-- `(a; Q)_∞ ≠ 0` when no factor `1 − aQⁱ` vanishes. -/
lemma g3_poch_ne_zero {a Q : ℂ} (hQ : ‖Q‖ < 1) (h : ∀ i : ℕ, 1 - a * Q ^ i ≠ 0) :
    (a; Q)_∞ ≠ 0 := by
  rw [qPochhammerInf_eq_tprod a hQ]
  have := tprod_one_add_ne_zero_of_summable (f := fun i : ℕ ↦ -(a * Q ^ i))
    (fun i ↦ by simpa [← sub_eq_add_neg] using h i)
    (by simpa using summable_norm_mul_pow a hQ)
  simpa [← sub_eq_add_neg] using this

/-- `j(x, Q) ≠ 0` unless `x = Qⁿ` for some `n ∈ ℤ`. -/
lemma g3_j_ne_zero {Q : ℂ} (hQ : ‖Q‖ < 1) (hQ0 : Q ≠ 0) {x : ℂ} (hx : x ≠ 0)
    (h : ∀ n : ℤ, x ≠ Q ^ n) : g3_j x Q ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero ?_ ?_) ?_
  · refine g3_poch_ne_zero hQ fun i hi ↦ h (-(i : ℤ)) ?_
    rw [zpow_neg, zpow_natCast]
    exact eq_inv_of_mul_eq_one_left (by linear_combination -hi)
  · refine g3_poch_ne_zero hQ fun i hi ↦ h (i + 1) ?_
    rw [zpow_add₀ hQ0, zpow_natCast, zpow_one]
    field_simp at hi
    linear_combination hi
  · refine g3_poch_ne_zero hQ fun i hi ↦ ?_
    have h1 : ‖Q * Q ^ i‖ < 1 := by
      rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hQ.le)).trans_lt hQ
    rw [show Q * Q ^ i = 1 by linear_combination -hi, norm_one] at h1
    exact lt_irrefl _ h1

/-! ### The decomposition (4.3) -/

/-- The substitution `z = xQ_h` (`Q_h² = Q`) in the cited identity `g3_JL7` gives
`g₃(x, Q) − M = −x^{−1} + x^{−2} g̃(x, Q) + AL(x, Q)`. -/
theorem g3_decomp (hJL : g3_JL7) {x Q Qh : ℂ} (hQ : ‖Q‖ < 1) (hQh : Qh ^ 2 = Q) (hx : x ≠ 0)
    (hQh0 : Qh ≠ 0) (hjx : g3_j x Q ≠ 0) (hjxQ : g3_j (x * Qh) Q ≠ 0)
    (hw : ∀ n : ℤ, 1 - x⁻¹ * Qh⁻¹ * Q ^ n ≠ 0) :
    g3_g3 x Q - g3_Mf x Q Qh = -x⁻¹ + x⁻¹ ^ 2 * g3_gt x Q + g3_AL x Q Qh := by
  have hQ0 : Q ≠ 0 := by rw [← hQh]; exact pow_ne_zero _ hQh0
  have e1 : x⁻¹ ^ 2 * (x * Qh) = Q / (x * Qh) := by rw [← hQh]; field_simp
  have hjz : g3_j (x⁻¹ ^ 2 * (x * Qh)) Q = g3_j (x * Qh) Q := by
    rw [e1, g3_j_symm hQ0 (x * Qh)]
  have ew : ∀ n : ℤ, x⁻¹ ^ 2 * (x * Qh) * Q ^ (n - 1) = x⁻¹ * Qh⁻¹ * Q ^ n := fun n ↦ by
    rw [zpow_sub₀ hQ0, zpow_one, ← hQh]; field_simp
  have h := hJL x (x * Qh) Q hQ hx (mul_ne_zero hx hQh0) hQ0 hjx hjxQ (by rwa [hjz])
    (fun n ↦ by rw [ew]; exact hw n)
  have esum : ∀ n : ℤ, (-(x * Qh)) ^ n * Q ^ (n * (n - 1) / 2) /
      (1 - x⁻¹ ^ 2 * (x * Qh) * Q ^ (n - 1)) = (-x) ^ n * Qh ^ (n ^ 2) /
        (1 - x⁻¹ * Qh⁻¹ * Q ^ n) := fun n ↦ by
    rw [ew, ← hQh, ← zpow_natCast, ← zpow_mul, Nat.cast_ofNat,
      Int.mul_ediv_cancel' (Int.even_mul_pred_self n).two_dvd,
      show -(x * Qh) = -x * Qh by ring, mul_zpow, mul_assoc, ← zpow_add₀ hQh0,
      show n + n * (n - 1) = n ^ 2 by ring]
  simp only [esum, hjz] at h
  rw [show x / (x * Qh) = Qh⁻¹ by field_simp, show x * Qh / x = Qh by field_simp,
    g3_j_inv hQ hQh0, g3_j_inv hQ hx] at h
  rw [h, g3_AL, g3_Mf]
  have hjQh : g3_j Qh Q = g3_j Qh Q := rfl
  field_simp
  ring

end MockTheta.G3
