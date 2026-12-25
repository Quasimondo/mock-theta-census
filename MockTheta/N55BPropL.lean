module

public import MockTheta.N27ETheorem49
public import MockTheta.N18T66
import Mathlib.Tactic

/-!
# v72 Proposition L: the law of `q^{−1/8}𝔪(q)` under `τ ↦ −1/τ`

For `Im τ > 0`, `q = e^{2πiτ}`, `X = e^{−πi/τ}`:

  `q^{−1/8}·𝔪(q) + (−iτ)^{−1/2}·X^{−1/4}·𝔐(X) = ½·∫_ℝ e^{πiτy²}/cosh(πy) dy`
  (`n55b_propositionL`).

As in v73 §4: it is the first line of Theorem 49 of v65 (`MockTheta.N27.n27_theorem49`) at
`−τ`, together with `𝔐(X) = m(1, X², X)` (`MockTheta.N18.n18_frM_eq`).
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N55

open QSeries.AppellLerch MockTheta.N14 MockTheta.N18 MockTheta.N27

/-- **Proposition L** (v72 §4, proved in v73 §4): for `Im τ > 0`, `q = e^{2πiτ}`,
`X = e^{−πi/τ}`,
`q^{−1/8}·𝔪(q) + (−iτ)^{−1/2}·X^{−1/4}·𝔐(X) = ½·∫_ℝ e^{πiτy²}/cosh(πy) dy`.

Scope: as in the text, with `q^{−1/8} = e^{−πiτ/4}`, `X^{−1/4} = e^{πi/(4τ)}`, the principal
value of `(−iτ)^{−1/2}`, `𝔪(q) = m(1, q, −1)` (`n14_frakm`) and
`𝔐(X) = −2·[Σ_{n≥0} (−1)ⁿX^{(n+1)²}/(1 − X^{2n+1})]/θ₄(X)` (`n18_frM`, the definition of v72).
Proof as in v73: Theorem 49 of v65 (first form) at `−τ` and `𝔐(X) = m(1, X², X)`.
[formalises: v72 Proposition L] -/
theorem n55b_propositionL {τ : ℂ} (hτ : 0 < τ.im) :
    cexp (-(π * I * τ / 4)) * n14_frakm (cexp (2 * π * I * τ)) +
        (-I * τ) ^ (-(1 / 2) : ℂ) * cexp (π * I / (4 * τ)) * n18_frM (cexp (-(π * I / τ))) =
      1 / 2 * ∫ y : ℝ, cexp (π * I * τ * (y : ℂ) ^ 2) / cosh (π * y) := by
  have hτ' : (-τ).im < 0 := by simpa using hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have h := (n27_theorem49 hτ').1
  have hX : n27_P (-τ) = cexp (-(π * I / τ)) := by
    rw [n27_P]; congr 1; field_simp
  have hX0 : cexp (-(π * I / τ)) ≠ 0 := Complex.exp_ne_zero _
  have hXn : ‖cexp (-(π * I / τ))‖ < 1 := by
    rw [← hX, show n27_P (-τ) = n27_e_p τ by rw [hX, n27_e_p]]
    exact n27_e_p_norm hτ
  have hR : n27_R (-τ) ^ 2 = cexp (2 * π * I * τ) := by
    rw [n27_R, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hPp : n27_Pp (-τ) (-(1 / 4)) = cexp (π * I / (4 * τ)) := by
    rw [n27_Pp]; congr 1; field_simp
  have hc : I * n27_cc (-τ) = -(-I * τ) ^ (-(1 / 2) : ℂ) := by
    have := n27_e_cpow_I_mul hτ'
    rw [show I * -τ = -I * τ by ring] at this
    rw [this]; ring
  have hmu : n27_mu (-τ) (1 / 2) =
      1 / 2 * ∫ y : ℝ, cexp (π * I * τ * (y : ℂ) ^ 2) / cosh (π * y) := by
    rw [n27_mu, neg_neg, sub_self, mordellH]
    congr 2
    funext y
    rw [mordellHKer]
    congr 2
    ring
  rw [hX, hR, hPp, hc, show π * I * -τ / 4 = -(π * I * τ / 4) by ring, hmu] at h
  rw [n18_frM_eq hX0 hXn, h]
  ring

end MockTheta.N55
