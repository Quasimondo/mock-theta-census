module

public import MockTheta.N55BPropM2
import Mathlib.Tactic

/-!
# v58 Lemma P11 (ii): `N₂(u) = c(u)·N₂(−1/u)`

`N₂(u) = √2·∫₀^∞ e^{πiuw²/2}·cosh(πw/2)/cosh(πw) dw` (`MockTheta.N55.n55b_N2`, the integral of
Lemma P11 (i), the definition of `N₂` in the notation section of v66) and `c(u) = (−iu)^{−1/2}`
(principal value). The text proves (ii) from the period integral of `g₂` (substitution
`s = 1/v` on `u = iY`); here it follows from Theorem 51 of v66 (`n55b_theorem51`) at `u` and
`−1/u`, which exchanges `R = e^{πiu}` and `P = e^{−πi/u}`, and `c(u)·c(−1/u) = 1`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N55

variable {u : ℂ}

lemma n55b_neg_inv_im (hu : 0 < u.im) : 0 < (-1 / u).im := by
  have hu0 := n55b_u_ne_zero hu
  have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu0
  rw [neg_div, Complex.neg_im, Complex.div_im]
  simp only [Complex.one_re, Complex.one_im, zero_mul, one_mul, zero_div, zero_sub,
    neg_neg]
  positivity

/-- `c(u)·c(−1/u) = 1` for `Im u > 0` (principal values). -/
lemma n55b_c_mul_c (hu : 0 < u.im) :
    (-I * u) ^ (-(1 / 2) : ℂ) * (-I * (-1 / u)) ^ (-(1 / 2) : ℂ) = 1 := by
  have hu0 := n55b_u_ne_zero hu
  have hn : 0 < Complex.normSq u := Complex.normSq_pos.2 hu0
  have ha : 0 < (-I * u).re := by simpa using hu
  have hb : 0 < (-I * (-1 / u)).re := by
    have e : -I * (-1 / u) = I / u := by ring
    rw [e, Complex.div_re]
    simp only [Complex.I_re, zero_mul, zero_div, Complex.I_im, one_mul, zero_add]
    positivity
  have ha0 : -I * u ≠ 0 := fun h ↦ by rw [h] at ha; simp at ha
  have hb0 : -I * (-1 / u) ≠ 0 := fun h ↦ by rw [h] at hb; simp at hb
  have h1 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl ha)
  have h2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl hb)
  have hab : -I * u * (-I * (-1 / u)) = 1 := by
    field_simp; rw [I_sq]; ring
  have hlog := (Complex.log_mul_eq_add_log_iff ha0 hb0).2 (by
    rw [abs_lt] at h1 h2; constructor <;> linarith [Real.pi_pos])
  rw [Complex.cpow_def_of_ne_zero ha0, Complex.cpow_def_of_ne_zero hb0, ← Complex.exp_add,
    ← add_mul, ← hlog, hab, Complex.log_one, zero_mul, Complex.exp_zero]

/-- **Lemma P11 (ii)** (v58): `N₂(u) = c(u)·N₂(−1/u)` for `Im u > 0`.

Scope: `N₂` is the integral of Lemma P11 (i) (`n55b_N2`; the period integral `k₂·Π₂` of v57,
which (i) identifies with it, is not formalised, so (i) is not covered); `c(u) = (−iu)^{−1/2}`,
principal value. (iii) (McIntosh's `K(α)`) is not covered. Proof: Theorem 51 at `u` and
`−1/u` instead of the period integral.
[formalises: v58 Lemma P11 (ii)] -/
theorem n55b_lemmaP11_ii (hu : 0 < u.im) :
    n55b_N2 u = (-I * u) ^ (-(1 / 2) : ℂ) * n55b_N2 (-1 / u) := by
  have hu0 := n55b_u_ne_zero hu
  have h1 := n55b_theorem51 hu
  have h2 := n55b_theorem51 (n55b_neg_inv_im hu)
  have hc := n55b_c_mul_c hu
  have e1 : cexp (-(π * I * (-1 / u) / 8)) = cexp (π * I / (8 * u)) := by
    congr 1; field_simp
  have e2 : cexp (π * I / (8 * (-1 / u))) = cexp (-(π * I * u / 8)) := by
    congr 1; field_simp
  have e3 : -cexp (π * I * (-1 / u)) = -cexp (-(π * I / u)) := by
    congr 2; ring
  have e4 : -cexp (-(π * I / (-1 / u))) = -cexp (π * I * u) := by
    congr 2; field_simp
  rw [e1, e2, e3, e4] at h2
  rw [← h1, ← h2]
  linear_combination (-(cexp (-(π * I * u / 8)) * N14.n14_frakm (-cexp (π * I * u)))) * hc

end MockTheta.N55
