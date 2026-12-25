module

public import MockTheta.N73DS3E
public import MockTheta.N73DT63b
public import MockTheta.N73DCusp
public import MockTheta.N73DXHolo
public import MockTheta.N73BP28
public import QSeries.Analytic.EvenSquare
import Mathlib.Tactic

/-!
# v72 Theorem 63 (c): the freedom `E(Z)·s^h` at the cusp `1`

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}`, `w = −x` and an entire `E`, let
`W₁ = W + E(Z)·s^h` and `G₁ = ½𝔱V₋ + ½W₁V₊` (`n73d_G1E`). Then
`𝒩 + ℳ·G₁(−P) = X₁·U₊ + Y·U₋` with `X₁ = X + E(Z)·σ^h(Q)` (`n73d_X1`), where
`σ^h = ½κ₊·s^h(−P) = −½·G(Q^{1/2})` with the function `G` of Theorem 55 (c) of v68
(`n73d_sigh_eq`), and `Z = −2^{−12}Q^{−1}(−Q; Q)^{−24}_∞`. `X₁` is holomorphic at `Q = 0` iff `E`
is constant, and then `X₁(0) = −½E`; so `W` is the only solution with `X₁(0) = 0`.

The exact form of `s^h` at the cusp (`n73d_sh_cusp`) is Lemma P28 of v67 written with the
products of `p = e^{πiw}`; the analytic part uses `n73d_X_holo` (`X` is holomorphic at `Q = 0`),
`QSeries.Analytic.differentiableOn_even_comp_sqrt` (`G` is even) and `n73d_E_const_of_bound`.
-/

@[expose] public section

open Complex Set Metric Filter Topology QSeries.Analytic QSeries.Modular
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N65

/-! ### `s^h` at the cusp `1` -/

/-- Lemma P28 (first formula) for every `Im w > 0`. -/
lemma n73d_sh_cusp_weber {w : ℂ} (hw0 : 0 < w.im) :
    n65a_sh (1 - 1 / w) = cexp (π * I * (1 - 1 / w) / 6) * cexp (-(π * I / 6)) *
      (-I * w) ^ (1 / 2 : ℂ) * (ModularForm.eta w * weberF2 w ^ 2) *
        (weberF w ^ 8 + weberF1 w ^ 8) / weberF2 w ^ 4 := by
  have hu := n65a_im_cusp_pos hw0
  rw [n65a_sh_eq_weber, jacobiTheta_eq_eta_mul_weberF_sq hu, eta_cusp_one hw0,
    weberF_cusp_one hw0, weberF1_cusp_one hw0, weberF2_cusp_one hw0]
  have hc8 : cexp (π * I / 12) ^ 8 = -cexp (-(π * I / 24)) ^ 8 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← neg_one_mul, ← Complex.exp_pi_mul_I,
      ← Complex.exp_add]
    congr 1; push_cast; ring
  have hd : cexp (π * I / 12) * cexp (-(π * I / 24)) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  have h6 : cexp (-(π * I / 6)) = cexp (-(π * I / 24)) ^ 4 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hF2 := weberF2_ne_zero hw0
  have hc0 := Complex.exp_ne_zero (-(π * I / 24))
  simp only [mul_pow]
  rw [hc8, h6]
  field_simp
  linear_combination (norm := ring_nf) ((-I * w) ^ (1 / 2 : ℂ) * ModularForm.eta w *
    (weberF w ^ 8 + weberF1 w ^ 8)) * hd

/-- `s^h(1 − 1/w) = R^{1/6}e^{−πi/6}(−iw)^{1/2}·q_w^{−5/24}·G(p)`, `p = e^{πiw}`, `q_w = p²`, with
`G(p) = (p²; p²)∞[(−p; p²)⁸∞ + (p; p²)⁸∞]/(2(−p²; p²)²∞)` (`n65a_G (−1/6) 1`). -/
lemma n73d_sh_cusp {w : ℂ} (hw0 : 0 < w.im) :
    n65a_sh (1 - 1 / w) = cexp (π * I * (1 - 1 / w) / 6) * cexp (-(π * I / 6)) *
      (-I * w) ^ (1 / 2 : ℂ) * qOf (-(5 * w / 24)) * n65a_G (-1 / 6) 1 (cexp (π * I * w)) := by
  have hs : cexp (π * I * w) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact n73b_norm_cexp hw0
  rw [n73d_sh_cusp_weber hw0, n73b_G_eq hs, eta_eq_qPochhammerInf hw0, weberF, weberF1, weberF2,
    n65a_qOf_half, ← n65a_qOf_eq_sq, n65a_P2]
  have key : qOf (-w / 48) ^ 8 = qOf (-(5 * w / 24)) * qOf (w / 24) := by
    rw [qOf, qOf, qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  have h24 : cexp (2 * π * I * w / 24) = qOf (w / 24) := by rw [qOf]; congr 1; ring
  have hq0 : qOf (w / 24) ≠ 0 := Complex.exp_ne_zero _
  have hP : qPochhammerInf (-qOf w) (qOf w) ≠ 0 := by
    have := n65a_P2_ne_zero (n65a_sq_mem hs)
    rw [n65a_P2] at this; rw [n65a_qOf_eq_sq]; exact this
  have hs2 := sqrt_two_sq
  rw [h24]
  simp only [mul_pow]
  have hs4 : ((√2 : ℝ) : ℂ) ^ 4 = 4 := by
    have : ((√2 : ℝ) : ℂ) ^ 4 = (((√2 : ℝ) : ℂ) ^ 2) ^ 2 := by ring
    rw [this, hs2]; norm_num
  rw [key, hs2]
  field_simp
  rw [hs4]
  ring

/-! ### `σ^h` and `Z` in the variable `x` -/

/-- `σ^h(x) = ½κ₊(x)·s^h(−P)`. -/
def n73d_sigh (x : ℂ) : ℂ := 1 / 2 * n27_kapP x * n18_sh (-n27_P x)

lemma n73d_negP {x : ℂ} (hx : x.im < 0) : -n27_P x = cexp (π * I * (1 - 1 / -x)) := by
  have hx0 := n27_x_ne_zero hx
  rw [n27_P, show π * I * (1 - 1 / -x) = π * I + π * I / x by field_simp; ring, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

lemma n73d_negx_im {x : ℂ} (hx : x.im < 0) : 0 < (-x).im := by simpa using hx

/-- `σ^h = −½·G(e^{−πix})`. -/
lemma n73d_sigh_eq {x : ℂ} (hx : x.im < 0) :
    n73d_sigh x = -(1 / 2) * n65a_G (-1 / 6) 1 (cexp (-(π * I * x))) := by
  have hw := n73d_negx_im hx
  have hx0 := n27_x_ne_zero hx
  have hu := n65a_im_cusp_pos hw
  rw [n73d_sigh, n73d_negP hx, n73b_sh_eq hu, n73d_sh_cusp hw, n27_kapP]
  have hIx : I * x ≠ 0 := mul_ne_zero I_ne_zero hx0
  have e1 : -I * -x = I * x := by ring
  have e2 : (I * x) ^ (-(1 / 2) : ℂ) * (I * x) ^ (1 / 2 : ℂ) = 1 := by
    rw [cpow_neg, inv_mul_cancel₀]
    rw [Ne, cpow_eq_zero_iff]; tauto
  have e3 : n27_Qp x (5 / 24) * qOf (-(5 * -x / 24)) = 1 := by
    rw [n27_Qp, qOf, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  have e4 : cexp (π * I * (1 - 1 / -x) / 6) * cexp (-(π * I / 6)) * n27_Pp x (-(1 / 6)) = 1 := by
    rw [n27_Pp, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2
    field_simp; ring
  have e5 : cexp (π * I * -x) = cexp (-(π * I * x)) := by congr 1; ring
  rw [e1, e5]
  calc _ = -(1 / 2) * n65a_G (-1 / 6) 1 (cexp (-(π * I * x))) *
        (((I * x) ^ (-(1 / 2) : ℂ) * (I * x) ^ (1 / 2 : ℂ)) *
          (n27_Qp x (5 / 24) * qOf (-(5 * -x / 24))) *
          (cexp (π * I * (1 - 1 / -x) / 6) * cexp (-(π * I / 6)) * n27_Pp x (-(1 / 6)))) := by
        ring
    _ = _ := by rw [e2, e3, e4]; ring

/-- `Z(−P) = −2^{−12}Q^{−1}(−Q; Q)^{−24}_∞`. -/
lemma n73d_Z_eq {x : ℂ} (hx : x.im < 0) :
    weberZR (-n27_P x) = -(2 ^ 12 * n27_Q x * qPochhammerInf (-n27_Q x) (n27_Q x) ^ 24)⁻¹ := by
  have hw := n73d_negx_im hx
  have hQ : qOf (-x) = n27_Q x := by rw [qOf, n27_Q]; congr 1; ring
  rw [n73d_negP hx, ← (n65a_lemmaP25).2.2.2.1, n65a_weberZ_cusp hw, hQ, n65a_P2]
  rw [one_div]; ring

/-! ### The identity for `G₁` -/

/-- `G₁ = ½𝔱V₋ + ½(W + E(Z)s^h)V₊` at the nome `t`. -/
def n73d_G1E (E : ℂ → ℂ) (t : ℂ) : ℂ × ℂ :=
  (1 / 2 * n20_frt t) • n20_Vm t + (1 / 2 * (n18_W t + E (weberZR t) * n18_sh t)) • n20_Vp t

/-- `X₁ = X(Q) + E(Z)·σ^h`. -/
def n73d_X1 (E : ℂ → ℂ) (x : ℂ) : ℂ := n18_X (n27_Q x) + E (weberZR (-n27_P x)) * n73d_sigh x

lemma n73d_G1E_identity (E : ℂ → ℂ) {x : ℂ} (hx : x.im < 0) :
    n27_calN x + n27_calM x (n73d_G1E E (-n27_P x)) =
      n73d_X1 E x • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x) := by
  have hS := n73d_observationS3 hx
  have hE := (n73d_observationE hx).1
  have hG : n73d_G1E E (-n27_P x) = n20_G (-n27_P x) +
      (1 / 2 * (E (weberZR (-n27_P x)) * n18_sh (-n27_P x))) • n20_Vp (-n27_P x) := by
    rw [n73d_G1E, n20_G]; module
  rw [n27_Psi] at hS
  rw [hG, map_add, map_smul, hE, ← add_assoc, hS, n73d_X1, n73d_sigh]
  module

/-! ### The analytic part -/

lemma n73d_Q_surj {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) : ∃ x : ℂ, x.im < 0 ∧ n27_Q x = q := by
  refine ⟨I * Complex.log q / (2 * π), ?_, ?_⟩
  · have hpi : (0 : ℝ) < 2 * π := by positivity
    have h : (I * Complex.log q / (2 * π)).im = Real.log ‖q‖ / (2 * π) := by
      have : ((2 : ℂ) * π) = ((2 * π : ℝ) : ℂ) := by push_cast; ring
      rw [this, Complex.div_ofReal_im]; simp [Complex.log_re]
    rw [h]
    exact div_neg_of_neg_of_pos (Real.log_neg (norm_pos_iff.2 hq0) hq) hpi
  · rw [n27_Q]
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
    have : -(2 * π * I * (I * Complex.log q / (2 * π))) = Complex.log q := by
      field_simp; rw [I_sq]; ring
    rw [this, Complex.exp_log hq0]

lemma n73d_Q_sq (x : ℂ) : n27_Q x = cexp (-(π * I * x)) ^ 2 := by
  rw [n27_Q, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

lemma n73d_norm_s {x : ℂ} : ‖cexp (-(π * I * x))‖ = Real.exp (π * x.im) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma n73d_s_mem {x : ℂ} (hx : x.im < 0) : cexp (-(π * I * x)) ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff, n73d_norm_s]
  exact Real.exp_lt_one_iff.2 (by nlinarith [Real.pi_pos])

lemma n73d_Q_ne {x : ℂ} : n27_Q x ≠ 0 := Complex.exp_ne_zero _

lemma n73d_Q_norm_lt {x : ℂ} (hx : x.im < 0) : ‖n27_Q x‖ < 1 := by
  rw [n73d_Q_sq, norm_pow]
  have := n73d_s_mem hx
  rw [mem_ball_zero_iff] at this
  nlinarith [norm_nonneg (cexp (-(π * I * x)))]

/-- With `E` constant, `X₁ = F(Q)` with `F` holomorphic in the disc and `F(0) = −½E`. -/
lemma n73d_X1_const {E : ℂ → ℂ} (hc : ∀ z, E z = E 0) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = -(1 / 2) * E 0 ∧
      ∀ x : ℂ, x.im < 0 → n73d_X1 E x = F (n27_Q x) := by
  obtain ⟨hgd, hgv⟩ := differentiableOn_even_comp_sqrt (f := n65a_G (-1 / 6) 1) one_pos
    (n65a_differentiableOn_G _ _) fun s _ ↦ n65a_G_neg _ _ s
  obtain ⟨hXd, hX0, hXe⟩ := n73d_X_holo
  rw [one_pow] at hgd
  refine ⟨fun q ↦ n73d_XR q + -(1 / 2) * E 0 * n65a_G (-1 / 6) 1 (q ^ (1 / 2 : ℂ)),
    hXd.add ((differentiableOn_const _).mul hgd), ?_, fun x hx ↦ ?_⟩
  · simp only [hX0, zero_cpow (show (1 / 2 : ℂ) ≠ 0 by norm_num), n65a_G_zero]; ring
  · simp only
    rw [n73d_X1, hc, n73d_sigh_eq hx, hXe _ n73d_Q_ne (n73d_Q_norm_lt hx), n73d_Q_sq,
      hgv _ (n73d_s_mem hx)]
    ring

lemma n73d_exp_small {η Y : ℝ} (hη : 0 < η) (hY : Real.log (1 / η) / π + 1 ≤ Y) :
    Real.exp (-(π * Y)) < η := by
  have hpi := Real.pi_pos
  have h1 : Real.log (1 / η) < π * Y := by
    have := mul_le_mul_of_nonneg_left hY hpi.le
    rw [mul_add, mul_div_cancel₀ _ hpi.ne'] at this
    linarith
  rw [one_div, Real.log_inv] at h1
  calc Real.exp (-(π * Y)) < Real.exp (Real.log η) := Real.exp_lt_exp.2 (by linarith)
    _ = η := Real.exp_log hη

/-- If `X₁` is holomorphic at `Q = 0`, `E` is constant. -/
lemma n73d_const_of_X1 {E : ℂ → ℂ} (hE : Differentiable ℂ E) {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF : DifferentiableOn ℂ F (ball 0 r))
    (hX : ∀ x : ℂ, x.im < 0 → ‖n27_Q x‖ < r → n73d_X1 E x = F (n27_Q x)) :
    ∀ z, E z = E 0 := by
  obtain ⟨hXd, hX0, hXe⟩ := n73d_X_holo
  have hFc : ContinuousAt F 0 := (hF.differentiableAt (ball_mem_nhds 0 hr)).continuousAt
  have hXc : ContinuousAt n73d_XR 0 := (hXd.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt
  rw [Metric.continuousAt_iff] at hFc hXc
  obtain ⟨δ1, hδ1, hF1⟩ := hFc 1 one_pos
  obtain ⟨δ2, hδ2, hX1⟩ := hXc 1 one_pos
  set η := min (min δ1 δ2) (min r (1 / 22))
  have hη : 0 < η := lt_min (lt_min hδ1 hδ2) (lt_min hr (by norm_num))
  refine n73d_E_const_of_bound hE (Y₁ := max 1 (Real.log (1 / η) / π + 1))
    (K := 4 * (‖F 0‖ + 2)) fun w hw _ ↦ ?_
  have hY1 : 1 ≤ w.im := le_trans (le_max_left _ _) hw
  have hw0 : 0 < w.im := by linarith
  have hsm := n73d_exp_small hη (le_trans (le_max_right _ _) hw)
  set x := -w with hxdef
  have hx : x.im < 0 := by simp [hxdef]; linarith
  have hsn : ‖cexp (-(π * I * x))‖ < η := by
    rw [n73d_norm_s]; simpa [hxdef] using hsm
  have hQn : ‖n27_Q x‖ < η := by
    rw [n73d_Q_sq, norm_pow]
    have h1 : ‖cexp (-(π * I * x))‖ < 1 := by
      have := n73d_s_mem hx; rwa [mem_ball_zero_iff] at this
    nlinarith [norm_nonneg (cexp (-(π * I * x)))]
  have hQd1 : dist (n27_Q x) 0 < δ1 := by
    rw [dist_zero_right]; exact lt_of_lt_of_le hQn ((min_le_left _ _).trans (min_le_left _ _))
  have hQd2 : dist (n27_Q x) 0 < δ2 := by
    rw [dist_zero_right]; exact lt_of_lt_of_le hQn ((min_le_left _ _).trans (min_le_right _ _))
  have hQr : ‖n27_Q x‖ < r := lt_of_lt_of_le hQn ((min_le_right _ _).trans (min_le_left _ _))
  have hs22 : ‖cexp (-(π * I * x))‖ ≤ 1 / 22 :=
    (lt_of_lt_of_le hsn ((min_le_right _ _).trans (min_le_right _ _))).le
  have hG := n73b_G_ge hs22
  have hFb : ‖F (n27_Q x)‖ ≤ ‖F 0‖ + 1 := by
    have := hF1 hQd1; rw [dist_eq_norm] at this
    have := norm_le_norm_add_norm_sub' (F (n27_Q x)) (F 0); linarith
  have hXb : ‖n73d_XR (n27_Q x)‖ ≤ 1 := by
    have := hX1 hQd2; rw [dist_eq_norm, hX0, sub_zero] at this; exact this.le
  have hZ : weberZ (1 - 1 / w) = weberZR (-n27_P x) := by
    rw [n73d_negP hx, (n65a_lemmaP25).2.2.2.1, hxdef, neg_neg]
  have hid : E (weberZ (1 - 1 / w)) * n73d_sigh x =
      F (n27_Q x) - n73d_XR (n27_Q x) := by
    rw [← hX x hx hQr, n73d_X1, hXe _ n73d_Q_ne (n73d_Q_norm_lt hx), hZ]; ring
  have hsig : 1 / 4 ≤ ‖n73d_sigh x‖ := by
    rw [n73d_sigh_eq hx, norm_mul]; norm_num; linarith
  have hprod : ‖E (weberZ (1 - 1 / w))‖ * (1 / 4) ≤ ‖F 0‖ + 2 := by
    calc ‖E (weberZ (1 - 1 / w))‖ * (1 / 4) ≤ ‖E (weberZ (1 - 1 / w))‖ * ‖n73d_sigh x‖ :=
          mul_le_mul_of_nonneg_left hsig (norm_nonneg _)
      _ = ‖F (n27_Q x) - n73d_XR (n27_Q x)‖ := by rw [← norm_mul, hid]
      _ ≤ ‖F (n27_Q x)‖ + ‖n73d_XR (n27_Q x)‖ := norm_sub_le _ _
      _ ≤ ‖F 0‖ + 2 := by linarith
  linarith

/-- **Theorem 63 (c)** (v72). Let `Im x < 0`, `E` entire, `W₁ = W + E(Z)·s^h` (the solutions of
Theorem 53) and `G₁ = ½𝔱V₋ + ½W₁V₊`. Then `𝒩 + ℳ·G₁(−P) = X₁·U₊ + Y·U₋` with
`X₁ = X + E(Z)·σ^h(Q)`, `σ^h = −¼·(Q; Q)∞[(−Q^{1/2}; Q)⁸∞ + (Q^{1/2}; Q)⁸∞]/(−Q; Q)²∞`,
`Z = −2^{−12}Q^{−1}(−Q; Q)^{−24}_∞`. `X₁` is holomorphic at `Q = 0` iff `E` is constant, and then
`X₁(0) = −½E`; so `W` (`E = 0`) is the only solution for which `X₁` is a power series in `Q`
without constant term.

Scope: `𝒩`, `ℳ`, `U_±`, `X`, `Y`, `κ₊` as in `n73d_theorem63_a`; `G₁` is `n73d_G1E E` at
`−P`, `σ^h = ½κ₊·s^h(−P)` (`n73d_sigh`), `X₁` is `n73d_X1`; `Q^{1/2}` is `e^{−πix}`. The text's
`ψ(Q)/(−Q; Q)⁴∞` is written `(Q; Q)∞/(−Q; Q)²∞` (Gauss: `ψ(Q) = (Q; Q)∞(−Q; Q)²∞`, not used).
"`X₁` holomorphic at `Q = 0`" is: `X₁ = F(Q)` for `|Q| < r` with `F` holomorphic on `|Q| < r`;
with `E` constant `F` is holomorphic on `|Q| < 1`. No hypotheses: S3, E and Lemma P28 are
proved (`n73d_observationS3`, `n73d_observationE`, `n73d_sh_cusp`).
[formalises: v72 Theorem 63 (c)] -/
theorem n73d_theorem63_c (E : ℂ → ℂ) (hE : Differentiable ℂ E) :
    (∀ x : ℂ, x.im < 0 → n27_calN x + n27_calM x (n73d_G1E E (-n27_P x)) =
      n73d_X1 E x • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x)) ∧
    (∀ x : ℂ, x.im < 0 → n73d_sigh x = -(1 / 4) * qPochhammerInf (n27_Q x) (n27_Q x) *
      (qPochhammerInf (-cexp (-(π * I * x))) (n27_Q x) ^ 8 +
        qPochhammerInf (cexp (-(π * I * x))) (n27_Q x) ^ 8) /
          qPochhammerInf (-n27_Q x) (n27_Q x) ^ 2) ∧
    (∀ x : ℂ, x.im < 0 →
      weberZR (-n27_P x) = -(2 ^ 12 * n27_Q x * qPochhammerInf (-n27_Q x) (n27_Q x) ^ 24)⁻¹) ∧
    ((∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧
        ∀ x : ℂ, x.im < 0 → ‖n27_Q x‖ < r → n73d_X1 E x = F (n27_Q x)) ↔ ∀ z, E z = E 0) ∧
    ((∀ z, E z = E 0) → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧ F 0 = -(1 / 2) * E 0 ∧
        ∀ x : ℂ, x.im < 0 → n73d_X1 E x = F (n27_Q x)) ∧
    ((∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧ F 0 = 0 ∧
        ∀ x : ℂ, x.im < 0 → ‖n27_Q x‖ < r → n73d_X1 E x = F (n27_Q x)) ↔ E = 0) := by
  refine ⟨fun x hx ↦ n73d_G1E_identity E hx, fun x hx ↦ ?_, fun x hx ↦ n73d_Z_eq hx, ?_,
    n73d_X1_const, ?_⟩
  · rw [n73d_sigh_eq hx, n73b_G_eq (n73d_s_mem hx), n65a_P2, ← n73d_Q_sq]
    ring
  · refine ⟨fun ⟨r, hr, F, hF, hX⟩ ↦ n73d_const_of_X1 hE hr hF hX, fun hc ↦ ?_⟩
    obtain ⟨F, hF, -, hX⟩ := n73d_X1_const hc
    exact ⟨1, one_pos, F, hF, fun x hx _ ↦ hX x hx⟩
  constructor
  · rintro ⟨r, hr, F, hF, hF0, hX⟩
    have hc := n73d_const_of_X1 hE hr hF hX
    obtain ⟨F', hF', hF'0, hX'⟩ := n73d_X1_const hc
    -- `F = F'` on `0 < |q| < min r 1`, so `F(0) = F'(0)` by continuity
    have heq : F =ᶠ[𝓝[≠] 0] F' := by
      have hb : ball (0 : ℂ) (min r 1) ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 (lt_min hr one_pos)
      filter_upwards [nhdsWithin_le_nhds hb, self_mem_nhdsWithin] with q hq hq0
      rw [mem_ball_zero_iff] at hq
      obtain ⟨x, hx, rfl⟩ := n73d_Q_surj hq0 (lt_of_lt_of_le hq (min_le_right _ _))
      rw [← hX x hx (lt_of_lt_of_le hq (min_le_left _ _)), hX' x hx]
    have h1 : Tendsto F (𝓝[≠] 0) (𝓝 (F 0)) :=
      ((hF.differentiableAt (ball_mem_nhds 0 hr)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have h2 : Tendsto F' (𝓝[≠] 0) (𝓝 (F' 0)) :=
      ((hF'.differentiableAt (ball_mem_nhds 0 one_pos)).continuousAt).tendsto.mono_left
        nhdsWithin_le_nhds
    have h3 := tendsto_nhds_unique (h1.congr' heq) h2
    rw [hF0, hF'0] at h3
    have hE0 : E 0 = 0 := by linear_combination 2 * h3
    funext z; rw [hc, hE0]; rfl
  · rintro rfl
    obtain ⟨hXd, hX0, hXe⟩ := n73d_X_holo
    refine ⟨1, one_pos, n73d_XR, hXd, hX0, fun x hx _ ↦ ?_⟩
    rw [n73d_X1, hXe _ n73d_Q_ne (n73d_Q_norm_lt hx)]
    simp

/-- **Theorem 63** (v72), all parts. Let `Im x < 0` and `𝒩 = n₊·U₊ + n₋·U₋`.
(a) `X(Q) = n₊ + ½κ₊·W(−P)` and `Y(Q) = n₋ + ½κ₋·𝔱(−P)`;
(b) `n₊ = 𝔰(Q) − ½κ₊·s₀(−P) − ¼κ₊·P^{1/8}(P; P²)∞·∫_ℝ e^{πiy²/(2x)}/cosh(πy) dy`;
(c) for `E` entire and `G₁ = ½𝔱V₋ + ½(W + E(Z)s^h)V₊`: `𝒩 + ℳ·G₁(−P) = X₁·U₊ + Y·U₋` with
`X₁ = X + E(Z)·σ^h`, the formulas for `σ^h` and `Z`, `X₁` holomorphic at `Q = 0` iff `E` is
constant, then `X₁(0) = −½E`, and `X₁(0) = 0` (holomorphic) iff `E = 0`.

Scope: as in `n73d_theorem63_a`, `n73d_theorem63_b`, `n73d_theorem63_c`; no hypotheses
(Observations S3, E, Proposition L, Lemma P28 and Theorem 53 are proved in Lean).
[formalises: v72 Theorem 63] -/
theorem n73d_theorem63 {x : ℂ} (hx : x.im < 0) (np nm : ℂ)
    (h : n27_calN x = np • T5.cUp (n27_Q x) + nm • T5.cUm (n27_Q x)) :
    (n18_X (n27_Q x) = np + 1 / 2 * n27_kapP x * n18_W (-n27_P x) ∧
      n26_t75_Y (n27_Q x) = nm + 1 / 2 * n27_kapM x * n20_frt (-n27_P x)) ∧
    np = n18_frs (n27_Q x) - 1 / 2 * n27_kapP x * n18_s0 (n27_P x) -
      1 / 4 * n27_kapP x * n27_Pp x (1 / 8) * (n27_P x; n27_P x ^ 2)_∞ *
        ∫ y : ℝ, cexp (π * I * (y : ℂ) ^ 2 / (2 * x)) / cosh (π * y) ∧
    ∀ E : ℂ → ℂ, Differentiable ℂ E →
      n27_calN x + n27_calM x (n73d_G1E E (-n27_P x)) =
        n73d_X1 E x • T5.cUp (n27_Q x) + n26_t75_Y (n27_Q x) • T5.cUm (n27_Q x) ∧
      n73d_sigh x = -(1 / 4) * qPochhammerInf (n27_Q x) (n27_Q x) *
        (qPochhammerInf (-cexp (-(π * I * x))) (n27_Q x) ^ 8 +
          qPochhammerInf (cexp (-(π * I * x))) (n27_Q x) ^ 8) /
            qPochhammerInf (-n27_Q x) (n27_Q x) ^ 2 ∧
      weberZR (-n27_P x) = -(2 ^ 12 * n27_Q x * qPochhammerInf (-n27_Q x) (n27_Q x) ^ 24)⁻¹ ∧
      ((∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧
          ∀ x : ℂ, x.im < 0 → ‖n27_Q x‖ < r → n73d_X1 E x = F (n27_Q x)) ↔ ∀ z, E z = E 0) ∧
      ((∀ z, E z = E 0) → ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
          F 0 = -(1 / 2) * E 0 ∧ ∀ x : ℂ, x.im < 0 → n73d_X1 E x = F (n27_Q x)) ∧
      ((∃ r > 0, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 r) ∧ F 0 = 0 ∧
          ∀ x : ℂ, x.im < 0 → ‖n27_Q x‖ < r → n73d_X1 E x = F (n27_Q x)) ↔ E = 0) := by
  refine ⟨n73d_theorem63_a hx np nm h, n73d_theorem63_b hx np nm h, fun E hE ↦ ?_⟩
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := n73d_theorem63_c E hE
  exact ⟨c1 x hx, c2 x hx, c3 x hx, c4, c5, c6⟩

end MockTheta.N73
