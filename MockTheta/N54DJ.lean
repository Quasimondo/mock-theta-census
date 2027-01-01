module

public import MockTheta.N21Z
public import MockTheta.N20T80
import Mathlib.Tactic

/-!
# v43 Proposition J: the state integral at `u_k = b/2 + k/(2b)` as a `p`-series of `G(±iᵏ; q)`

Notation of v43 and `N21Defs.lean`: `Im x > 0`, `b = x^{1/2}`, `q = e^{πix}` (the nome of the
integral is `q² = e(x)`), `p = e^{−πi/x}`, `I(u)` the state integral of v12 over `e^{−iδ}ℝ`,
`c` the constant of Theorem C (`n21_c`), and `G(s; q) = Σ_m sᵐq^{m(m+1)/2}/(q²; q²)_m`
(`n20_hh q s`).

* `n54_d_term`: the term `(j, n)` of the double series `D(u_k)` of Theorem C is the product of
  `(−1)ⁿiⁿp^{n²/2+n−kn/2}/(p²; p²)_n` and the `j`-th term of `G((−1)ⁿiᵏ; q)`;
* `n54_d_propJ`: **Proposition J**: `e^{πiu_k²/2}·I(u_k)/c =
  Σ_{n≥0} (−1)ⁿiⁿp^{n²/2+n−kn/2}/(p²; p²)_n·G((−1)ⁿiᵏ; q)`.
-/

@[expose] public section

open Complex MockTheta.Z9 MockTheta.N21 MockTheta.N20 QSeries.Modular QSeries.Analytic
open scoped QTheory Real

noncomputable section

namespace MockTheta.N54

variable {x : ℂ} {δ : ℝ}

/-- The coefficient `(−1)ⁿiⁿp^{n²/2+n−kn/2}/(p²; p²)_n` of Proposition J, with
`p^α = e(α·(−1/x)/2)` and `p² = e(−1/x)`. -/
def n54_d_Jc (x : ℂ) (k : ℤ) (n : ℕ) : ℂ :=
  (-1) ^ n * I ^ n * qOf ((n ^ 2 / 2 + n - k * n / 2) * (-1 / x) / 2) /
    (qOf (-1 / x); qOf (-1 / x))_n

/-- `u_k = b/2 + k/(2b)`. -/
def n54_d_uk (x : ℂ) (k : ℤ) : ℂ := z9_b x / 2 + k / (2 * z9_b x)

lemma n54_d_c_ne (x : ℂ) : n21_c x ≠ 0 := by
  rw [n21_c]
  refine mul_ne_zero (mul_ne_zero (div_ne_zero (Complex.exp_ne_zero _) ?_) (qOf_ne_zero _))
    (qOf_ne_zero _)
  exact_mod_cast (Real.sqrt_pos.2 two_pos).ne'

lemma n54_d_I_zpow (k : ℤ) : I ^ k = cexp (k * (π / 2 * I)) := by
  rw [Complex.exp_int_mul, exp_pi_div_two_mul_I]

/-- The term `(j, n)` of `D(u_k)`. -/
lemma n54_d_term (hx : 0 < x.im) (k : ℤ) (j n : ℕ) :
    n21_Dterm x (n54_d_uk x k) j n = n54_d_Jc x k n *
      (((-1) ^ n * I ^ k) ^ j * cexp (π * I * x) ^ (j + 1).choose 2 /
        (cexp (π * I * x) ^ 2; cexp (π * I * x) ^ 2)_j) := by
  have hb := z9_b_ne_zero hx
  have hx0 := z9_ne_zero hx
  have hbb : z9_b x * z9_b x = x := by rw [← sq, z9_b_sq hx]
  have e1 : cexp (π * I * x) ^ 2 = qOf x := by
    rw [← Complex.exp_nat_mul, qOf]; congr 1; push_cast; ring
  have key : cexp (π * I * n54_d_uk x k * (j * z9_b x + n / z9_b x)) * qOf (j ^ 2 * x / 4) *
      qOf ((n ^ 2 / 2 + n) * (-1 / x) / 2) =
      I ^ n * (I ^ k) ^ j * cexp (π * I * x) ^ (j + 1).choose 2 *
        qOf ((n ^ 2 / 2 + n - k * n / 2) * (-1 / x) / 2) := by
    have hIn : I ^ n = cexp (n * (π / 2 * I)) := by
      rw [Complex.exp_nat_mul, exp_pi_div_two_mul_I]
    have hIkj : (I ^ k) ^ j = cexp (((k * j : ℤ) : ℂ) * (π / 2 * I)) := by
      rw [← zpow_natCast (I ^ k) j, ← zpow_mul, n54_d_I_zpow]
    have hc : cexp (π * I * x) ^ (j + 1).choose 2 =
        cexp (((j + 1).choose 2 : ℕ) * (π * I * x)) := (Complex.exp_nat_mul _ _).symm
    rw [hIn, hIkj, hc, qOf, qOf, qOf, ← Complex.exp_add, ← Complex.exp_add,
      ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, Nat.cast_choose_two]
    congr 1
    simp only [n54_d_uk]
    push_cast
    field_simp
    rw [z9_b_sq hx]
    ring
  have h2 : n21_Dterm x (n54_d_uk x k) j n = (-1) ^ (j * n + n) *
      (I ^ n * (I ^ k) ^ j * cexp (π * I * x) ^ (j + 1).choose 2 *
        qOf ((n ^ 2 / 2 + n - k * n / 2) * (-1 / x) / 2)) /
      ((qOf x; qOf x)_j * (qOf (-1 / x); qOf (-1 / x))_n) := by
    rw [← key, n21_Dterm]; ring
  rw [h2, n54_d_Jc, e1, pow_add (-1 : ℂ), mul_comm j n, pow_mul]
  field_simp
  ring

/-- **Proposition J** of v43. For `Im x > 0` and `k ∈ ℤ`, with `u_k = b/2 + k/(2b)`,
`q = e^{πix}`, `p = e^{−πi/x}` and `G(s; q) = Σ_m sᵐq^{m(m+1)/2}/(q²; q²)_m`:
`e^{πiu_k²/2}·I(u_k)/c = Σ_{n≥0} (−1)ⁿ·iⁿ·p^{n²/2+n−kn/2}/(p²; p²)_n·G((−1)ⁿ·iᵏ; q)`.

Scope: `I` is `n21_I x δ`, the integral over `e^{−iδ}ℝ` for any `0 < δ < π/2 − arg b`; `c` is
`n21_c x`; `G(s; q)` is `n20_hh (e^{πix}) s`; `p^α` is `e(α·(−1/x)/2)` and `(p²; p²)_n` is
`(e(−1/x); e(−1/x))_n`; the series converges (as a `HasSum`). The display in §0 item 2 of v43
(the terms `n = 0, 1`) is the start of this series and is not stated separately.
[formalises: v43 Proposition J] -/
theorem n54_d_propJ (hx : 0 < x.im) (hδ : 0 < δ) (hδ' : δ < π / 2 - arg (z9_b x)) (k : ℤ) :
    HasSum (fun n : ℕ ↦ n54_d_Jc x k n * n20_hh (cexp (π * I * x)) ((-1) ^ n * I ^ k))
      (cexp (π * I * n54_d_uk x k ^ 2 / 2) * n21_I x δ (n54_d_uk x k) / n21_c x) := by
  set u := n54_d_uk x k
  have hc := n54_d_c_ne x
  have hI : cexp (π * I * u ^ 2 / 2) * n21_I x δ u / n21_c x = n21_D x u := by
    rw [n21_thmC hx hδ hδ' u]
    have e : cexp (π * I * u ^ 2 / 2) * cexp (-(π * I * u ^ 2 / 2)) = 1 := by
      rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    rw [show cexp (π * I * u ^ 2 / 2) * (n21_c x * cexp (-(π * I * u ^ 2 / 2)) * n21_D x u) /
        n21_c x = cexp (π * I * u ^ 2 / 2) * cexp (-(π * I * u ^ 2 / 2)) * n21_D x u *
          (n21_c x / n21_c x) by ring, e, div_self hc]
    ring
  rw [hI]
  have hs := (n21_D_eq_H hx u).1
  have hs2 : Summable (Function.uncurry fun j n : ℕ ↦ n21_Dterm x u j n) := hs
  have hD : n21_D x u = ∑' n : ℕ, ∑' j : ℕ, n21_Dterm x u j n := by
    rw [n21_D, hs.tsum_prod, hs2.tsum_comm]
  have hsum : Summable fun n : ℕ ↦ ∑' j : ℕ, n21_Dterm x u j n := hs.prod_symm.prod
  rw [hD]
  convert hsum.hasSum using 1
  funext n
  rw [n20_hh, ← tsum_mul_left]
  exact tsum_congr fun j ↦ (n54_d_term hx k j n).symm

end MockTheta.N54
