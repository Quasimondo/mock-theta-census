module

public import MockTheta.N55BLemmaP11
public import MockTheta.N26T48c
public import QSeries.Modular.EtaDual
public import QSeries.Modular.Weber
public import QSeries.Analytic.EulerSwap
import Mathlib.Tactic

/-!
# v58 Theorem 39: the transformation of McIntosh's `A` and `μ` under `u ↦ −1/u`

Notation of v58: `Im u > 0`, `R = e^{πiu}`, `R^{−1/8} = e^{−πiu/8}`, `c(u) = (−iu)^{−1/2}`,
`a(u) = R^{−1/8}·A(R)`, `m(u) = ¼·R^{−1/8}·μ(−R)` (`n73b_a`, `n73b_m`; `A`, `μ` McIntosh's series
`N26.n26_t48_A`, `N26.n26_t48_mu`), and `N₂(u) = √2·∫₀^∞ e^{πiuw²/2}cosh(πw/2)/cosh(πw) dw`
(`N55.n55b_N2`, Lemma P11 (i)).

The text derives (I) from the literature formula (L) (Andrews 1981, as quoted by McIntosh) and
(II), (III) from (I). Here no literature formula is used:

* `n73b_m_sub_a`: `m − a = R^{−1/8}·𝔪(−R)` (Theorem 48 (1) of v64), so (III) is Theorem 51 of
  v66;
* `n73b_m_add_a`: `m + a = ¼R^{−1/8}(−R; R²)∞⁵(R²; R²)∞ = ¼·η̃(u)·𝔣(u)⁵` (Andrews' relation,
  proved in v64), with `η̃(u) = e^{πiu/12}(e(u); e(u))∞`;
* `n73b_S_law`: `m + a = c(u)·(m + a)(−1/u)` (the `S`-laws of `η` and of Weber's `𝔣`), as the
  text notes after the proof;
* (I) and (II) follow from (III) and `m + a = c·(m + a)′`.
-/

@[expose] public section

open Complex QSeries.Modular QSeries.Analytic
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N26 MockTheta.N55

variable {u : ℂ}

/-- `a(u) = R^{−1/8}·A(R)`, `R = e^{πiu}` (v58). -/
def n73b_a (u : ℂ) : ℂ := cexp (-(π * I * u / 8)) * n26_t48_A (cexp (π * I * u))

/-- `m(u) = ¼·R^{−1/8}·μ(−R)`, `R = e^{πiu}` (v58). -/
def n73b_m (u : ℂ) : ℂ := 1 / 4 * cexp (-(π * I * u / 8)) * n26_t48_mu (-cexp (π * I * u))

/-- `c(u) = (−iu)^{−1/2}`. -/
def n73b_c (u : ℂ) : ℂ := (-I * u) ^ (-(1 / 2) : ℂ)

lemma n73b_R_eq (u : ℂ) : cexp (π * I * u) = qOf (u / 2) := by
  rw [qOf]; congr 1; ring

lemma n73b_norm_R (hu : 0 < u.im) : ‖cexp (π * I * u)‖ < 1 := by
  rw [Complex.norm_exp]
  have : (π * I * u).re = -(π * u.im) := by simp [Complex.mul_re, Complex.mul_im]
  rw [this, Real.exp_lt_one_iff]
  have := Real.pi_pos
  nlinarith

/-- `m − a = R^{−1/8}·𝔪(−R)`. -/
lemma n73b_m_sub_a (hu : 0 < u.im) :
    n73b_m u - n73b_a u = cexp (-(π * I * u / 8)) * n14_frakm (-cexp (π * I * u)) := by
  have h := (n26_t48_W_eq_holds (Complex.exp_ne_zero _) (n73b_norm_R hu)).1
  rw [n73b_m, n73b_a, ← h]
  ring

/-- `η̃(u) = e^{πiu/12}·(e(u); e(u))∞`. -/
def n73b_eta (u : ℂ) : ℂ := qOf (u / 24) * (qOf u; qOf u)_∞

/-- `m + a = ¼·η̃(u)·𝔣(u)⁵` (Andrews' relation `μ(q) + 4A(−q) = (q; q)∞⁵/(q²; q²)∞⁴` at
`q = −R`). -/
lemma n73b_m_add_a (hu : 0 < u.im) :
    n73b_m u + n73b_a u = 1 / 4 * n73b_eta u * weberF u ^ 5 := by
  have hR := n73b_norm_R hu
  have hq0 : -cexp (π * I * u) ≠ 0 := neg_ne_zero.2 (Complex.exp_ne_zero _)
  have hq : ‖-cexp (π * I * u)‖ < 1 := by rwa [norm_neg]
  obtain ⟨h1, h2⟩ := n26_theorem48_1 hq0 hq
  rw [neg_neg] at h2
  have hsplit := qPochhammerInf_split_sq (-cexp (π * I * u)) hq
  have hsq : (-cexp (π * I * u)) ^ 2 = cexp (π * I * u) ^ 2 := neg_sq _
  have hmm : -cexp (π * I * u) * -cexp (π * I * u) = cexp (π * I * u) ^ 2 := by ring
  rw [hsq, hmm] at hsplit
  rw [hsq, hsplit] at h1
  have hR2 : ‖cexp (π * I * u) ^ 2‖ < 1 := by
    rw [norm_pow]; nlinarith [norm_nonneg (cexp (π * I * u))]
  have hJ := qPochhammerInf_self_ne_zero hR2
  have hA : n26_t48_mu (-cexp (π * I * u)) / 4 + n26_t48_A (cexp (π * I * u)) =
      (-cexp (π * I * u); cexp (π * I * u) ^ 2)_∞ ^ 5 *
        (cexp (π * I * u) ^ 2; cexp (π * I * u) ^ 2)_∞ / 4 := by
    have e : n26_t48_mu (-cexp (π * I * u)) / 4 + n26_t48_A (cexp (π * I * u)) =
        ((-cexp (π * I * u); cexp (π * I * u) ^ 2)_∞ *
          (cexp (π * I * u) ^ 2; cexp (π * I * u) ^ 2)_∞) ^ 5 /
          (4 * (cexp (π * I * u) ^ 2; cexp (π * I * u) ^ 2)_∞ ^ 4) := by
      linear_combination h2 - h1
    rw [e]
    field_simp
  have hexp : cexp (-(π * I * u / 8)) = qOf (u / 24) * qOf (-u / 48) ^ 5 := by
    rw [qOf_pow, ← qOf_add, qOf]; congr 1; push_cast; ring
  rw [n73b_m, n73b_a, n73b_eta, weberF, n73b_R_eq, qOf_half_sq] at *
  rw [hexp]
  linear_combination (qOf (u / 24) * qOf (-u / 48) ^ 5) * hA

/-- `c(u)·(−iu)^{1/2} = 1`. -/
lemma n73b_c_mul_sqrt (hu : 0 < u.im) : n73b_c u * (-I * u) ^ (1 / 2 : ℂ) = 1 := by
  have hu0 := n55b_u_ne_zero hu
  have h0 : (-I * u) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.2 (Or.inl (mul_ne_zero (by simp) hu0))
  rw [n73b_c, Complex.cpow_neg, inv_mul_cancel₀ h0]

/-- `m + a = c(u)·(m + a)(−1/u)`. -/
theorem n73b_S_law (hu : 0 < u.im) :
    n73b_m u + n73b_a u = n73b_c u * (n73b_m (-1 / u) + n73b_a (-1 / u)) := by
  have hu' := n55b_neg_inv_im hu
  rw [n73b_m_add_a hu, n73b_m_add_a hu', weberF_neg_inv hu]
  have hd := qPochhammerInf_self_dual hu
  have hc := n73b_c_mul_sqrt hu
  rw [n73b_eta, n73b_eta, hd]
  linear_combination (-(1 / 4 * (qOf (u / 24) * (qOf u; qOf u)_∞) * weberF u ^ 5)) * hc

/-- (III): `Ŷ = m − a` satisfies `Ŷ(u) + c(u)·Ŷ(−1/u) = N₂(u)` (Theorem 51 of v66). -/
theorem n73b_T39_III (hu : 0 < u.im) :
    (n73b_m u - n73b_a u) + n73b_c u * (n73b_m (-1 / u) - n73b_a (-1 / u)) = n55b_N2 u := by
  have hu0 := n55b_u_ne_zero hu
  rw [n73b_m_sub_a hu, n73b_m_sub_a (n55b_neg_inv_im hu), ← n55b_theorem51 hu, n73b_c]
  have e1 : cexp (-(π * I * (-1 / u) / 8)) = cexp (π * I / (8 * u)) := by
    congr 1; field_simp
  have e2 : cexp (π * I * (-1 / u)) = cexp (-(π * I / u)) := by congr 1; ring
  rw [e1, e2]
  ring

/-- **Theorem 39** (v58). For `Im u > 0`, with `a(u) = R^{−1/8}·A(R)`, `m(u) = ¼R^{−1/8}·μ(−R)`,
`c(u) = (−iu)^{−1/2}`: (I) `a(u) = c(u)·m(−1/u) − ½N₂(u)`; (II) `m(u) = c(u)·a(−1/u) + ½N₂(u)`;
(III) `Ŷ = m − a` satisfies `Ŷ(u) + c(u)·Ŷ(−1/u) = N₂(u)`.

Scope: `R = e^{πiu}`, `R^{−1/8} = e^{−πiu/8}`, `c(u)` principal; `A`, `μ` are McIntosh's series
`n26_t48_A`, `n26_t48_mu`; `N₂` is the integral `n55b_N2` (equal to the period integral by
Lemma P11 (i), `N60.n60_lemmaP11`). The literature formula (L), which the text assumes, is not
used: (III) is Theorem 51 of v66 with `m − a = R^{−1/8}𝔪(−R)` (Theorem 48 (1) of v64), and (I),
(II) follow from (III) and `m + a = c·(m + a)′` (Andrews' relation, proved in v64, and the
`S`-laws of `η` and of `𝔣`). The remark on the freedom after the theorem is not included.
[formalises: v58 Theorem 39] -/
theorem n73b_theorem39 (hu : 0 < u.im) :
    n73b_a u = n73b_c u * n73b_m (-1 / u) - 1 / 2 * n55b_N2 u ∧
      n73b_m u = n73b_c u * n73b_a (-1 / u) + 1 / 2 * n55b_N2 u ∧
      (n73b_m u - n73b_a u) + n73b_c u * (n73b_m (-1 / u) - n73b_a (-1 / u)) = n55b_N2 u := by
  have h3 := n73b_T39_III hu
  have hS := n73b_S_law hu
  refine ⟨?_, ?_, h3⟩
  · linear_combination (1 / 2 : ℂ) * hS - 1 / 2 * h3
  · linear_combination (1 / 2 : ℂ) * hS + 1 / 2 * h3

end MockTheta.N73
