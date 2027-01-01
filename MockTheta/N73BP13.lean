module

public import MockTheta.N27GThm
public import MockTheta.N27ETheorem49
public import MockTheta.N26T48c
import Mathlib.Tactic

/-!
# v59 Lemma P13: the Mordell integral `μ(½; τ)` by McIntosh's second-order functions

Notation of v59 below the axis (as in `MockTheta.N27GConst`): `Im τ < 0`, `R = e^{−πiτ}`,
`P = e^{πi/τ}`, `R^{−1/4} = e^{πiτ/4}`, `c = e^{πi/4}τ^{−1/2}`, `μ(½; τ)` Mordell's integral
(`n27_mu τ (1/2)`), McIntosh's `μ`, `A`, `B` (`n26_t48_mu`, `n26_t48_A`, `n26_t48_B`) and the odd
part `B_o` of `B`, `B(x) = B_e(x²) + x·B_o(x²)`, so `B_o(t) = (B(r) − B(−r))/(2r)` for `r² = t`
(`n26_t48_Bo r`). Then

  `H₀(τ) = ⅛·R^{−1/4}·[μ(R²) − 4A(−R²) − 4R·B_o(R)]`   (`n73b_H0`, with `r = e^{−πiτ/2}`).

The text derives Lemma P13 from the literature formulas (L1), (L3). Here they are not used:

* `n73b_bracket`: `μ(t²) − 4A(−t²) − 4t·B_o(t) = 8𝔪(t²) − Π⁸(t²; t²)∞`, `Π = (−t; t²)∞`
  (Theorem 48 (1), (3) of v64, which rest on (K5) and Andrews' relation, both proved);
* then Theorem 49 of v65 (third form) and the `S`-laws of `η` and of Weber's `𝔣`.
-/

@[expose] public section

open Complex QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N26 MockTheta.N27

variable {τ : ℂ}

/-- `H₀(τ) = ⅛R^{−1/4}[μ(R²) − 4A(−R²) − 4R·B_o(R)]`, `B_o(R) = (B(r) − B(−r))/(2r)`,
`r = e^{−πiτ/2}` (v59). -/
def n73b_H0 (τ : ℂ) : ℂ :=
  1 / 8 * cexp (π * I * τ / 4) * (n26_t48_mu (n27_R τ ^ 2) - 4 * n26_t48_A (-n27_R τ ^ 2) -
    4 * n27_R τ * n26_t48_Bo (cexp (-(π * I * τ / 2))))

/-- `μ(t²) − 4A(−t²) − 4t·B_o(t) = 8𝔪(t²) − Π⁸(t²; t²)∞` for `t = r²`, `0 < |r| < 1`. -/
theorem n73b_bracket {r : ℂ} (hr0 : r ≠ 0) (hr : ‖r‖ < 1) :
    n26_t48_mu ((r ^ 2) ^ 2) - 4 * n26_t48_A (-(r ^ 2) ^ 2) - 4 * r ^ 2 * n26_t48_Bo r =
      8 * n14_frakm ((r ^ 2) ^ 2) - qPochhammerInf (-r ^ 2) ((r ^ 2) ^ 2) ^ 8 *
        qPochhammerInf ((r ^ 2) ^ 2) ((r ^ 2) ^ 2) := by
  have ht0 : r ^ 2 ≠ 0 := pow_ne_zero 2 hr0
  have ht := n18_norm_sq_lt hr
  have h3 := (n26_theorem48_3 hr0 hr).1
  rw [(n26_t48_W_eq_holds ht0 ht).2, n18_W_sub_Delta ht0 ht, n26_t48_Omega0] at h3
  have hP := n18_Pi_ne_zero ht
  have e4 : (r ^ 2) ^ 2 = r ^ 4 := by ring
  rw [e4] at h3 hP ⊢
  have hP2 : (-r ^ 2; r ^ 4)_∞ ^ 2 ≠ 0 := pow_ne_zero 2 hP
  field_simp at h3
  linear_combination -h3

/-- `H₀(τ) = R^{−1/4}·[𝔪(R²) − ⅛Π(R)⁸(R²; R²)∞]`. -/
lemma n73b_H0_eq (hτ : τ.im < 0) :
    n73b_H0 τ = cexp (π * I * τ / 4) * (n14_frakm (n27_R τ ^ 2) -
      (-n27_R τ; n27_R τ ^ 2)_∞ ^ 8 * (n27_R τ ^ 2; n27_R τ ^ 2)_∞ / 8) := by
  have hr := n27_g_norm_sqrt (n27_g_rR τ) (n27_g_norm_R hτ)
  have h := n73b_bracket (Complex.exp_ne_zero (-(π * I * τ / 2))) hr
  rw [n27_g_rR] at h
  rw [n73b_H0, h]
  ring

/-- **Lemma P13** (v59): for `Im τ < 0`, `μ(½; τ) = H₀(τ) − i·c(τ)·H₀(−1/τ)` with
`H₀(τ) = ⅛·R^{−1/4}·[μ(R²) − 4A(−R²) − 4R·B_o(R)]`.

Scope: `R = e^{−πiτ}`, `R^{−1/4} = e^{πiτ/4}`, `c = n27_cc τ = e^{πi/4}τ^{−1/2}`; `μ(½; τ)` is
`n27_mu τ (1/2)`; McIntosh's `μ`, `A`, `B` are the series `n26_t48_mu`, `n26_t48_A`,
`n26_t48_B`, and `B_o(R)` is `n26_t48_Bo r` with `r = e^{−πiτ/2}` (`r² = R`). The literature
formulas (L1), (L3), which the text assumes, are not used: the proof combines Theorem 49 of v65
(`n27_theorem49`), the identity `μ(t²) − 4A(−t²) − 4t·B_o(t) = 8𝔪(t²) − Π⁸(t²; t²)∞`
(`n73b_bracket`, from Theorem 48 of v64) and the `S`-laws of `η` and `𝔣`.
[formalises: v59 Lemma P13] -/
theorem n73b_lemmaP13 (hτ : τ.im < 0) :
    n27_mu τ (1 / 2) = n73b_H0 τ - I * n27_cc τ * n73b_H0 (-1 / τ) := by
  have hτ' := n27_g_neg_inv_im hτ
  have h49 := (n27_theorem49 hτ).2.2
  have hR0 := n27_g_R_ne τ
  have hR := n27_g_norm_R hτ
  have hc := n27_g_cc_ne hτ
  have hK1 := n27_g_weber_eq hτ
  have hK2 := n27_g_eta_eq hτ
  have hφ := n18_phi_eq_prod hR0 hR
  have hJR := qPochhammerInf_self_ne_zero (n18_norm_sq_lt hR)
  rw [n73b_H0_eq hτ, n73b_H0_eq hτ', n27_g_R_neg_inv, h49, hφ, hK1, hK2]
  have e : cexp (π * I * (-1 / τ) / 4) = n27_Pp τ (-(1 / 4)) := by
    rw [n27_Pp]; congr 1; ring
  rw [e, n27_g_e1, n27_g_e3 hτ, n27_g_e5, n27_g_e6 hτ]
  have ha0 : cexp (π * I * τ / 24) ≠ 0 := Complex.exp_ne_zero _
  have hd0 : cexp (π * I / (24 * τ)) ≠ 0 := Complex.exp_ne_zero _
  field_simp
  ring_nf
  simp only [I_sq]
  ring

end MockTheta.N73
