module

public import MockTheta.N21Thm17
public import MockTheta.N12Watson
public import MockTheta.N73CT61
import Mathlib.Tactic

/-!
# v283 Lemma P398: the involution of the kernel integrals and their `φ`/`ψ` representation

With `t = −2πix` (`N16.n16_t`), `x′ = −1/(4x)` (so `t′ = π²/t`), the kernel integrals
`M₁ = 2iq^{11/60}PJ(1/b)`, `M₀ = 2iq^{29/60}PJ(b + 1/b)` of v24 Theorem 16 (`N21.n21_Mk x 0`,
`N21.n21_Mk x 1`, over the contour of the fixed angle `N21.n21_delta`), `s₁ = sin(π/5)`,
`s₂ = sin(2π/5)`:

* `n77_v1_chi_law`: the laws of `χ₀`, `χ₁` with the kernel integrals (the subtracted equations
  of v24 §3), from v24 Theorem 16 (`N21.n21_thm16`) and Watson's relations (R1)–(R4)
  (`N12.n12_watson_A0`, `N12.n12_watson_A1`, the definitions of `χ₀`, `χ₁`).
* `n77_v1_p398_one`: (1) `M(t) = (π/t)^{1/2}A₁M(π²/t)`.
* `n77_v1_p398_two`: (2) `M₀ = 2e^{t/60}φ₀(−e^{−2t}) − 2(π/t)^{1/2}(2/√5)(s₁q′^{−1/60}ψ₀(q′) +
  s₂q′^{11/60}ψ₁(q′))` and the same for `M₁`, `q′ = e^{−π²/t}`.
* `n77_v1_p398_three`: (3) the remainders are `O(t^{−1/2}e^{−11π²/(60t)})` as real `t → 0⁺`.
* `n77_v1_p398`: the whole lemma.
-/

@[expose] public section

open Complex Filter Topology Asymptotics MockTheta.Z9 QSeries.Modular QSeries.Analytic
  MockTheta.N6 MockTheta.N12 MockTheta.N16 MockTheta.N21 MockTheta.N73
open scoped QTheory Real

noncomputable section

namespace MockTheta.N77

variable {x : ℂ}

/-! ### The dual point -/

/-- The dual point `x′ = −1/(4x)`, at which `t′ = π²/t`, `q′² = p` and `p′ = q²`. -/
def n77_v1_xd (x : ℂ) : ℂ := -1 / (4 * x)

lemma n77_v1_xd_im (hx : 0 < x.im) : 0 < (n77_v1_xd x).im := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < Complex.normSq x := Complex.normSq_pos.2 hx0
  rw [n77_v1_xd, Complex.div_im]
  simp only [neg_re, one_re, neg_im, one_im, neg_zero, zero_mul, zero_div, Complex.mul_im,
    Complex.re_ofNat, Complex.im_ofNat, add_zero, neg_mul, one_mul, zero_sub, neg_div,
    neg_neg, Complex.normSq_mul, Complex.normSq_ofNat]
  positivity

lemma n77_v1_t_xd (hx : 0 < x.im) : n16_t (n77_v1_xd x) = π ^ 2 / n16_t x := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [n16_t, n16_t, n77_v1_xd]
  field_simp
  rw [Complex.I_sq]; ring

/-- `(π/t)^{1/2}(π/t′)^{1/2} = 1`. -/
lemma n77_v1_root_mul (hx : 0 < x.im) :
    (π / n16_t x) ^ (1 / 2 : ℂ) * (π / n16_t (n77_v1_xd x)) ^ (1 / 2 : ℂ) = 1 := by
  have ht := n16_t_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h1 : 0 < ((π : ℂ) / n16_t x).re := by
    have := n16_re_div_pos Real.pi_pos (t := n16_t x) (by rw [n16_t_re]; positivity)
    simpa using this
  have h2 : 0 < ((π : ℂ) / n16_t (n77_v1_xd x)).re := by
    have := n16_re_div_pos Real.pi_pos (t := n16_t (n77_v1_xd x))
      (by rw [n16_t_re]; have := n77_v1_xd_im hx; positivity)
    simpa using this
  rw [← n16_sqrt_mul h1 h2, n77_v1_t_xd hx]
  rw [show (π : ℂ) / n16_t x * (π / (π ^ 2 / n16_t x)) = 1 by field_simp]
  simp

/-! ### The laws of `χ₀`, `χ₁` with the kernel integrals -/

lemma n77_v1_qsq (x : ℂ) : qOf x ^ 2 = qOf (2 * x) := by
  rw [sq, ← qOf_add]; ring_nf

/-- The laws of `χ₀`, `χ₁` with the kernel integrals (v24 §3, the subtracted equations in the
proof of v283 Lemma P398 (1)): with `X(u) = (u^{−1/120}(χ₀(u) − 2), u^{71/120}χ₁(u))`,
`X(q²) = −(3/2)M − (π/t)^{1/2}A₁X(p)`; `c₋ = (π/t)^{1/2}(2/√5)s₁`, `c₊ = (π/t)^{1/2}(2/√5)s₂`. -/
theorem n77_v1_chi_law (hx : 0 < x.im) :
    qOf (-x / 60) * (n6_c101_chi0 (qOf (2 * x)) - 2) = -(3 / 2) * n21_Mk x 1 -
      n16_cM x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) -
      n16_cP x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) ∧
    qOf (71 * x / 60) * n6_c101_chi1 (qOf (2 * x)) = -(3 / 2) * n21_Mk x 0 -
      n16_cP x * (qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2)) +
      n16_cM x * (qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2))) := by
  obtain ⟨hδ, hδ'⟩ := n21_delta_spec hx
  obtain ⟨l1, p1, l0, p0⟩ := n21_thm16 hx hδ hδ'
  have hq : ‖qOf x‖ < 1 := norm_qOf_lt_one hx
  have a0 := n12_watson_A0 hq
  have a1 := n12_watson_A1 hq
  rw [n77_v1_qsq] at a0 a1
  have hq0 := qOf_ne_zero x
  have hp0 := qOf_ne_zero (-1 / x / 2)
  have hP : qOf (71 * (-1 / x) / 240) * (n6_c101_phi1 (-qOf (-1 / x / 2)) / qOf (-1 / x / 2)) =
      qOf (-49 * (-1 / x) / 240) * n6_c101_phi1 (-qOf (-1 / x / 2)) := by
    rw [show qOf (71 * (-1 / x) / 240) = qOf (-49 * (-1 / x) / 240) * qOf (-1 / x / 2) by
      rw [← qOf_add]; congr 1; ring]
    generalize qOf (-1 / x / 2) = P at hp0 ⊢
    field_simp
  have hQ : qOf (71 * x / 60) * (n6_c101_phi1 (-qOf (2 * x)) / qOf (2 * x)) =
      qOf (11 * x / 60) * (n6_c101_phi1 (-qOf (2 * x)) / qOf x) := by
    rw [show qOf (71 * x / 60) = qOf (11 * x / 60) * qOf x by rw [← qOf_add]; congr 1; ring,
      ← n77_v1_qsq]
    generalize qOf x = Q at hq0 ⊢
    field_simp
  have hQ2 : qOf (71 * x / 60) = qOf (11 * x / 60) * qOf x := by
    rw [← qOf_add]; congr 1; ring
  have hM : n21_Mk x = n21_M x (n21_delta x) := rfl
  rw [hM]
  simp only [n6_c101_chi0, n6_c101_chi1]
  constructor
  · linear_combination (1 / 2 : ℂ) * p0 - l0 + qOf (-x / 60) * a0 + n16_cP x * hP
  · linear_combination (1 / 2 : ℂ) * p1 - l1 + qOf (11 * x / 60) * a1 + hQ - n16_cM x * hP +
      (2 * n6_c101_F1 (qOf (2 * x))) * hQ2

/-! ### (1) The involution -/

lemma n77_v1_xd_args (hx : 0 < x.im) :
    2 * n77_v1_xd x = -1 / x / 2 ∧ -n77_v1_xd x / 60 = -(-1 / x) / 240 ∧
    71 * n77_v1_xd x / 60 = 71 * (-1 / x) / 240 ∧ -1 / n77_v1_xd x / 2 = 2 * x ∧
    -(-1 / n77_v1_xd x) / 240 = -x / 60 ∧ 71 * (-1 / n77_v1_xd x) / 240 = 71 * x / 60 ∧
    -49 * (-1 / n77_v1_xd x) / 240 = -49 * x / 60 := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  simp only [n77_v1_xd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> field_simp <;> ring

lemma n77_v1_cos_sq : (rrCosA : ℂ) ^ 2 + (rrCosB : ℂ) ^ 2 = 1 := by
  exact_mod_cast rrCos_sq

/-- The laws of `χ₀`, `χ₁` at the dual point `x′`, written with `q²`, `p`. -/
lemma n77_v1_chi_law_xd (hx : 0 < x.im) :
    qOf (-(-1 / x) / 240) * (n6_c101_chi0 (qOf (-1 / x / 2)) - 2) =
      -(3 / 2) * n21_Mk (n77_v1_xd x) 1 -
      n16_cM (n77_v1_xd x) * (qOf (-x / 60) * (n6_c101_chi0 (qOf (2 * x)) - 2)) -
      n16_cP (n77_v1_xd x) * (qOf (71 * x / 60) * n6_c101_chi1 (qOf (2 * x))) ∧
    qOf (71 * (-1 / x) / 240) * n6_c101_chi1 (qOf (-1 / x / 2)) =
      -(3 / 2) * n21_Mk (n77_v1_xd x) 0 -
      n16_cP (n77_v1_xd x) * (qOf (-x / 60) * (n6_c101_chi0 (qOf (2 * x)) - 2)) +
      n16_cM (n77_v1_xd x) * (qOf (71 * x / 60) * n6_c101_chi1 (qOf (2 * x))) := by
  obtain ⟨e1, e2, e3, e4, e5, e6, -⟩ := n77_v1_xd_args hx
  have h := n77_v1_chi_law (n77_v1_xd_im hx)
  rwa [e1, e2, e3, e4, e5, e6] at h

/-- **v283 Lemma P398 (1)**: `M(t) = (π/t)^{1/2}A₁M(π²/t)`, `A₁ = (2/√5)(s₁ s₂; s₂ −s₁)`,
`M = (M₀, M₁)ᵀ`.

Scope: `t = −2πix` (`N16.n16_t`, `Re t > 0` is `Im x > 0`), `M₀`, `M₁` are the kernel integrals
`N21.n21_Mk x 1`, `N21.n21_Mk x 0` of v24 Theorem 16 (contour angle `N21.n21_delta x`), and
`M(π²/t)` is `M` at `x′ = n77_v1_xd x = −1/(4x)` (`n77_v1_t_xd`: `t′ = π²/t`). Proved by the
route of the text from v24 Theorem 16 for the kernel integrals (`N21.n21_thm16`) and (R1)–(R4)
(`N12.n12_watson_A0`, `N12.n12_watson_A1`); v24 Theorem 17 is not used.
[formalises: v283 Lemma P398 (1)] -/
theorem n77_v1_p398_one (hx : 0 < x.im) :
    n21_Mk x 1 = (π / n16_t x) ^ (1 / 2 : ℂ) *
      (((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 1 +
        ((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 0) ∧
    n21_Mk x 0 = (π / n16_t x) ^ (1 / 2 : ℂ) *
      (((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 1 -
        ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 0) := by
  have hxd := n77_v1_xd_im hx
  obtain ⟨E0, E1⟩ := n77_v1_chi_law hx
  obtain ⟨F0, F1⟩ := n77_v1_chi_law_xd hx
  have hss := n77_v1_root_mul hx
  have hAB := n77_v1_cos_sq
  rw [n16_cP_eq hx, n16_cM_eq hx] at E0 E1
  rw [n16_cP_eq hxd, n16_cM_eq hxd] at F0 F1
  rw [← rrCosA_eq, ← rrCosB_eq]
  set s := (π / n16_t x) ^ (1 / 2 : ℂ)
  set s' := (π / n16_t (n77_v1_xd x)) ^ (1 / 2 : ℂ)
  set X0 := qOf (-x / 60) * (n6_c101_chi0 (qOf (2 * x)) - 2)
  set X1 := qOf (71 * x / 60) * n6_c101_chi1 (qOf (2 * x))
  set A : ℂ := (rrCosA : ℂ)
  set B : ℂ := (rrCosB : ℂ)
  constructor
  · linear_combination (2 / 3 : ℂ) * E0 - (2 / 3 : ℂ) * B * s * F0 - (2 / 3 : ℂ) * A * s * F1 +
      (2 / 3 : ℂ) * X0 * (A ^ 2 + B ^ 2) * hss + (2 / 3 : ℂ) * X0 * hAB
  · linear_combination (2 / 3 : ℂ) * E1 - (2 / 3 : ℂ) * A * s * F0 + (2 / 3 : ℂ) * B * s * F1 +
      (2 / 3 : ℂ) * X1 * (A ^ 2 + B ^ 2) * hss + (2 / 3 : ℂ) * X1 * hAB

/-! ### (2) The `φ`/`ψ` representation -/

/-- **v283 Lemma P398 (2)**: with `e^{t/60} = qOf(−x/60)`, `e^{49t/60} = qOf(−49x/60)`,
`e^{−2t} = qOf(2x)`, `q′ = qOf(x′) = e^{−π²/t}`, `q′^α = qOf(αx′)`:
`M₀ = 2e^{t/60}φ₀(−e^{−2t}) − 2(π/t)^{1/2}(2/√5)(s₁q′^{−1/60}ψ₀(q′) + s₂q′^{11/60}ψ₁(q′))`,
`M₁ = −2e^{49t/60}φ₁(−e^{−2t}) − 2(π/t)^{1/2}(2/√5)(s₂q′^{−1/60}ψ₀(q′) − s₁q′^{11/60}ψ₁(q′))`.

Scope: `t = −2πix` (`N16.n16_t`, `Re t > 0` is `Im x > 0`), `M₀`, `M₁` are the kernel integrals
`N21.n21_Mk x 1`, `N21.n21_Mk x 0` of v24 Theorem 16 (contour angle `N21.n21_delta x`), and
`M(π²/t)` is `M` at `x′ = n77_v1_xd x = −1/(4x)` (`n77_v1_t_xd`: `t′ = π²/t`). Proved by the
route of the text from v24 Theorem 16 for the kernel integrals (`N21.n21_thm16`) and (R1)–(R4)
(`N12.n12_watson_A0`, `N12.n12_watson_A1`); v24 Theorem 17 is not used.
[formalises: v283 Lemma P398 (2)] -/
theorem n77_v1_p398_two (hx : 0 < x.im) :
    n21_Mk x 1 = 2 * (qOf (-x / 60) * n6_c101_phi0 (-qOf (2 * x))) -
      2 * (π / n16_t x) ^ (1 / 2 : ℂ) * ((2 / √5 : ℝ) : ℂ) *
        ((Real.sin (π / 5) : ℂ) * (qOf (-n77_v1_xd x / 60) * n6_c101_psi0 (qOf (n77_v1_xd x))) +
          (Real.sin (2 * π / 5) : ℂ) *
            (qOf (11 * n77_v1_xd x / 60) * n6_c101_psi1 (qOf (n77_v1_xd x)))) ∧
    n21_Mk x 0 = -2 * (qOf (-49 * x / 60) * n6_c101_phi1 (-qOf (2 * x))) -
      2 * (π / n16_t x) ^ (1 / 2 : ℂ) * ((2 / √5 : ℝ) : ℂ) *
        ((Real.sin (2 * π / 5) : ℂ) *
            (qOf (-n77_v1_xd x / 60) * n6_c101_psi0 (qOf (n77_v1_xd x))) -
          (Real.sin (π / 5) : ℂ) *
            (qOf (11 * n77_v1_xd x / 60) * n6_c101_psi1 (qOf (n77_v1_xd x)))) := by
  have hxd := n77_v1_xd_im hx
  obtain ⟨I0, I1⟩ := n77_v1_p398_one hx
  obtain ⟨hδ, hδ'⟩ := n21_delta_spec hxd
  obtain ⟨-, p1, -, p0⟩ := n21_thm16 hxd hδ hδ'
  obtain ⟨-, -, -, e4, e5, -, e7⟩ := n77_v1_xd_args hx
  rw [e4, e5, e7] at p1 p0
  have hM : n21_Mk (n77_v1_xd x) = n21_M (n77_v1_xd x) (n21_delta (n77_v1_xd x)) := rfl
  rw [← hM] at p1 p0
  rw [n16_cP_eq hxd, n16_cM_eq hxd] at p1 p0
  have hss := n77_v1_root_mul hx
  have hAB := n77_v1_cos_sq
  have hA : ((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ) = (rrCosA : ℂ) := by rw [rrCosA_eq]
  have hB : ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ) = (rrCosB : ℂ) := by rw [rrCosB_eq]
  rw [hA, hB] at I0 I1
  have hA' : ((2 / √5 : ℝ) : ℂ) * (Real.sin (2 * π / 5) : ℂ) = (rrCosA : ℂ) := by
    rw [← hA]; push_cast; ring
  have hB' : ((2 / √5 : ℝ) : ℂ) * (Real.sin (π / 5) : ℂ) = (rrCosB : ℂ) := by
    rw [← hB]; push_cast; ring
  set s := (π / n16_t x) ^ (1 / 2 : ℂ)
  set s' := (π / n16_t (n77_v1_xd x)) ^ (1 / 2 : ℂ)
  set P0 := qOf (-x / 60) * n6_c101_phi0 (-qOf (2 * x))
  set P1 := qOf (-49 * x / 60) * n6_c101_phi1 (-qOf (2 * x))
  set A : ℂ := (rrCosA : ℂ)
  set B : ℂ := (rrCosB : ℂ)
  constructor
  · linear_combination I0 + s * B * p0 + s * A * p1 +
      2 * P0 * (A ^ 2 + B ^ 2) * hss + 2 * P0 * hAB +
      (2 * s * (qOf (-n77_v1_xd x / 60) * n6_c101_psi0 (qOf (n77_v1_xd x)))) * hB' +
      (2 * s * (qOf (11 * n77_v1_xd x / 60) * n6_c101_psi1 (qOf (n77_v1_xd x)))) * hA'
  · linear_combination I1 + s * A * p0 - s * B * p1 -
      2 * P1 * (A ^ 2 + B ^ 2) * hss - 2 * P1 * hAB +
      (2 * s * (qOf (-n77_v1_xd x / 60) * n6_c101_psi0 (qOf (n77_v1_xd x)))) * hA' +
      (-2 * s * (qOf (11 * n77_v1_xd x / 60) * n6_c101_psi1 (qOf (n77_v1_xd x)))) * hB'

/-! ### (3) Real `t → 0⁺` -/

/-- The point `x = it/(2π)` with `t = −2πix`. -/
def n77_v1_xt (t : ℝ) : ℂ := I * t / (2 * π)

lemma n77_v1_xt_im {t : ℝ} (ht : 0 < t) : 0 < (n77_v1_xt t).im := by
  rw [n77_v1_xt, show I * (t : ℂ) / (2 * π) = ((t / (2 * π) : ℝ) : ℂ) * I by
    push_cast; ring, Complex.mul_I_im, Complex.ofReal_re]
  positivity

lemma n77_v1_t_xt (t : ℝ) : n16_t (n77_v1_xt t) = t := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [n16_t, n77_v1_xt]
  field_simp
  rw [Complex.I_sq]; ring

lemma n77_v1_qOf_xt (c : ℂ) (t : ℝ) : qOf (c * n77_v1_xt t) = cexp (-(c * t)) := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  rw [qOf, n77_v1_xt]
  congr 1
  field_simp
  rw [Complex.I_sq]; ring

lemma n77_v1_xd_xt {t : ℝ} (ht : 0 < t) :
    n77_v1_xd (n77_v1_xt t) = ((π / (2 * t) : ℝ) : ℂ) * I := by
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have ht0 : (t : ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [n77_v1_xd, n77_v1_xt]
  push_cast
  field_simp
  rw [Complex.I_sq]; ring

lemma n77_v1_norm_qOf_xd {t : ℝ} (ht : 0 < t) (c : ℝ) :
    ‖qOf (c * n77_v1_xd (n77_v1_xt t))‖ = Real.exp (-(c * π ^ 2 / t)) := by
  rw [norm_qOf, n77_v1_xd_xt ht, ← mul_assoc, ← Complex.ofReal_mul, Complex.mul_I_im,
    Complex.ofReal_re]
  congr 1
  field_simp

/-- `‖(π/t)^{1/2}‖ = √π·t^{−1/2}` for real `t > 0`. -/
lemma n77_v1_norm_root {t : ℝ} (ht : 0 < t) :
    ‖(π / n16_t (n77_v1_xt t)) ^ (1 / 2 : ℂ)‖ = √π * t ^ (-(1 / 2 : ℝ)) := by
  rw [n77_v1_t_xt, show (π : ℂ) / t = ((π / t : ℝ) : ℂ) by push_cast; ring,
    show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow (by positivity), Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity), Real.div_rpow Real.pi_pos.le ht.le, Real.rpow_neg ht.le,
    ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- The `ψ`-remainder of Lemma P398 (2) is `O(t^{−1/2}e^{−11π²/(60t)})`. -/
lemma n77_v1_rem_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (a b : ℝ) (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    ‖2 * (π / n16_t (n77_v1_xt t)) ^ (1 / 2 : ℂ) * ((2 / √5 : ℝ) : ℂ) *
      ((a : ℂ) * (qOf (-n77_v1_xd (n77_v1_xt t) / 60) *
          n6_c101_psi0 (qOf (n77_v1_xd (n77_v1_xt t)))) +
        (b : ℂ) * (qOf (11 * n77_v1_xd (n77_v1_xt t) / 60) *
          n6_c101_psi1 (qOf (n77_v1_xd (n77_v1_xt t)))))‖ ≤
      24 * √π * (t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t))) := by
  set xd := n77_v1_xd (n77_v1_xt t)
  have hpi := Real.pi_pos
  have hq : ‖qOf xd‖ ≤ 1 / 2 := by
    have h := n77_v1_norm_qOf_xd ht 1
    rw [Complex.ofReal_one, one_mul] at h
    rw [h]
    have h1 : 1 ≤ 1 * π ^ 2 / t := by
      rw [le_div_iff₀ ht]; nlinarith [Real.pi_gt_three]
    calc Real.exp (-(1 * π ^ 2 / t)) ≤ Real.exp (-1) := Real.exp_le_exp.2 (by linarith)
      _ ≤ 1 / 2 := by
        rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
        have := Real.exp_one_gt_d9; norm_num; linarith
  have h0 : ‖qOf (-xd / 60) * n6_c101_psi0 (qOf xd)‖ ≤
      6 * Real.exp (-(11 * π ^ 2) / (60 * t)) := by
    rw [norm_mul]
    have e1 := n77_v1_norm_qOf_xd ht (-1 / 60)
    have e2 := n77_v1_norm_qOf_xd ht 1
    rw [Complex.ofReal_one, one_mul] at e2
    rw [show -xd / 60 = ((-1 / 60 : ℝ) : ℂ) * xd by push_cast; ring, e1]
    calc Real.exp (-(-1 / 60 * π ^ 2 / t)) * ‖n6_c101_psi0 (qOf xd)‖
        ≤ Real.exp (-(-1 / 60 * π ^ 2 / t)) * (6 * ‖qOf xd‖) := by
          gcongr; exact n73c_norm_psi0_le hq
      _ = 6 * Real.exp (-(59 * π ^ 2) / (60 * t)) := by
          rw [e2, mul_left_comm, ← Real.exp_add]; congr 2; field_simp; ring
      _ ≤ 6 * Real.exp (-(11 * π ^ 2) / (60 * t)) := by
          gcongr
          norm_num
  have h1 : ‖qOf (11 * xd / 60) * n6_c101_psi1 (qOf xd)‖ ≤
      6 * Real.exp (-(11 * π ^ 2) / (60 * t)) := by
    rw [norm_mul, show 11 * xd / 60 = ((11 / 60 : ℝ) : ℂ) * xd by push_cast; ring,
      n77_v1_norm_qOf_xd ht, mul_comm]
    gcongr
    · exact n73c_norm_psi1_le hq
    · apply le_of_eq; field_simp
  have h5 : ‖((2 / √5 : ℝ) : ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one
      (by positivity)]
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hab : ‖(a : ℂ) * (qOf (-xd / 60) * n6_c101_psi0 (qOf xd)) +
      (b : ℂ) * (qOf (11 * xd / 60) * n6_c101_psi1 (qOf xd))‖ ≤
      12 * Real.exp (-(11 * π ^ 2) / (60 * t)) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul (a : ℂ), norm_mul (b : ℂ), Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have := Real.exp_pos (-(11 * π ^ 2) / (60 * t))
    nlinarith [abs_nonneg a, abs_nonneg b, norm_nonneg (qOf (-xd / 60) * n6_c101_psi0 (qOf xd)),
      norm_nonneg (qOf (11 * xd / 60) * n6_c101_psi1 (qOf xd))]
  rw [norm_mul, norm_mul, norm_mul, n77_v1_norm_root ht, Complex.norm_ofNat]
  have hr : 0 ≤ t ^ (-(1 / 2 : ℝ)) := by positivity
  have := Real.exp_pos (-(11 * π ^ 2) / (60 * t))
  calc 2 * (√π * t ^ (-(1 / 2 : ℝ))) * ‖((2 / √5 : ℝ) : ℂ)‖ * ‖(a : ℂ) *
        (qOf (-xd / 60) * n6_c101_psi0 (qOf xd)) +
        (b : ℂ) * (qOf (11 * xd / 60) * n6_c101_psi1 (qOf xd))‖
      ≤ 2 * (√π * t ^ (-(1 / 2 : ℝ))) * 1 * (12 * Real.exp (-(11 * π ^ 2) / (60 * t))) := by
        gcongr
    _ = _ := by ring

/-- **v283 Lemma P398 (3)**: as real `t → 0⁺`,
`M₀(t) = 2e^{t/60}φ₀(−e^{−2t}) + O(t^{−1/2}e^{−11π²/(60t)})` and
`M₁(t) = −2e^{49t/60}φ₁(−e^{−2t}) + O(t^{−1/2}e^{−11π²/(60t)})`.

Scope: real `t > 0` is `x = it/(2π)` (`n77_v1_xt t`), `M₀`, `M₁` are `N21.n21_Mk x 1`,
`N21.n21_Mk x 0`; the text's "for every `N ≥ 1`" plays no role. From (2) with
`|ψ₀(q′)| ≤ 6|q′|`, `|ψ₁(q′)| ≤ 6` for `|q′| ≤ ½` (`N73.n73c_norm_psi0_le`,
`N73.n73c_norm_psi1_le`); the constant is `24√π`, for `0 < t ≤ 1`.
[formalises: v283 Lemma P398 (3)] -/
theorem n77_v1_p398_three :
    (fun t : ℝ ↦ n21_Mk (n77_v1_xt t) 1 -
        2 * (cexp (t / 60) * n6_c101_phi0 (-cexp (-(2 * t))))) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t))) ∧
    (fun t : ℝ ↦ n21_Mk (n77_v1_xt t) 0 +
        2 * (cexp (49 * t / 60) * n6_c101_phi1 (-cexp (-(2 * t))))) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t))) := by
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t ≤ 1 :=
    Filter.mem_of_superset (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))
      fun t ht ↦ ⟨ht.1, ht.2⟩
  have hs1 : |Real.sin (π / 5)| ≤ 1 := Real.abs_sin_le_one _
  have hs2 : |Real.sin (2 * π / 5)| ≤ 1 := Real.abs_sin_le_one _
  have hm1 : |-Real.sin (π / 5)| ≤ 1 := by rw [abs_neg]; exact hs1
  have e60 : ∀ t : ℝ, qOf (-n77_v1_xt t / 60) = cexp (t / 60) := fun t ↦ by
    rw [show -n77_v1_xt t / 60 = (-1 / 60 : ℂ) * n77_v1_xt t by ring, n77_v1_qOf_xt]
    congr 1; ring
  have e49 : ∀ t : ℝ, qOf (-49 * n77_v1_xt t / 60) = cexp (49 * t / 60) := fun t ↦ by
    rw [show -49 * n77_v1_xt t / 60 = (-49 / 60 : ℂ) * n77_v1_xt t by ring, n77_v1_qOf_xt]
    congr 1; ring
  have e2 : ∀ t : ℝ, qOf (2 * n77_v1_xt t) = cexp (-(2 * t)) := fun t ↦ by
    rw [n77_v1_qOf_xt]
  constructor
  · refine Asymptotics.IsBigO.of_bound (24 * √π) (hev.mono fun t ⟨ht, ht1⟩ ↦ ?_)
    have h := (n77_v1_p398_two (n77_v1_xt_im ht)).1
    rw [e60, e2] at h
    rw [h, sub_sub_cancel_left, norm_neg, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact n77_v1_rem_le ht ht1 _ _ hs1 hs2
  · refine Asymptotics.IsBigO.of_bound (24 * √π) (hev.mono fun t ⟨ht, ht1⟩ ↦ ?_)
    have h := (n77_v1_p398_two (n77_v1_xt_im ht)).2
    rw [e49, e2] at h
    rw [h, Real.norm_eq_abs, abs_of_nonneg (by positivity),
      show ∀ A B : ℂ, -2 * A - B + 2 * A = -B by intros; ring, norm_neg, sub_eq_add_neg,
      ← neg_mul, ← Complex.ofReal_neg]
    exact n77_v1_rem_le ht ht1 _ _ hs2 hm1

/-- **v283 Lemma P398**: (1) the involution `M(t) = (π/t)^{1/2}A₁M(π²/t)`, (2) the `φ`/`ψ`
representation of `M₀`, `M₁` on `Re t > 0`, (3) `M₀ − 2e^{t/60}φ₀(−e^{−2t})` and
`M₁ + 2e^{49t/60}φ₁(−e^{−2t})` are `O(t^{−1/2}e^{−11π²/(60t)})` as real `t → 0⁺`.

Scope: as in `n77_v1_p398_one`, `n77_v1_p398_two`, `n77_v1_p398_three` (kernel integrals
`N21.n21_Mk`, `x′ = −1/(4x)`, real `t` as `x = it/(2π)`); proved from v24 Theorem 16 and
(R1)–(R4) without v24 Theorem 17.
[formalises: v283 Lemma P398] -/
theorem n77_v1_p398 :
    (∀ x : ℂ, 0 < x.im →
      (n21_Mk x 1 = (π / n16_t x) ^ (1 / 2 : ℂ) *
        (((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 1 +
          ((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 0) ∧
      n21_Mk x 0 = (π / n16_t x) ^ (1 / 2 : ℂ) *
        (((2 / √5 * Real.sin (2 * π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 1 -
          ((2 / √5 * Real.sin (π / 5) : ℝ) : ℂ) * n21_Mk (n77_v1_xd x) 0)) ∧
      (n21_Mk x 1 = 2 * (qOf (-x / 60) * n6_c101_phi0 (-qOf (2 * x))) -
        2 * (π / n16_t x) ^ (1 / 2 : ℂ) * ((2 / √5 : ℝ) : ℂ) *
          ((Real.sin (π / 5) : ℂ) *
              (qOf (-n77_v1_xd x / 60) * n6_c101_psi0 (qOf (n77_v1_xd x))) +
            (Real.sin (2 * π / 5) : ℂ) *
              (qOf (11 * n77_v1_xd x / 60) * n6_c101_psi1 (qOf (n77_v1_xd x)))) ∧
      n21_Mk x 0 = -2 * (qOf (-49 * x / 60) * n6_c101_phi1 (-qOf (2 * x))) -
        2 * (π / n16_t x) ^ (1 / 2 : ℂ) * ((2 / √5 : ℝ) : ℂ) *
          ((Real.sin (2 * π / 5) : ℂ) *
              (qOf (-n77_v1_xd x / 60) * n6_c101_psi0 (qOf (n77_v1_xd x))) -
            (Real.sin (π / 5) : ℂ) *
              (qOf (11 * n77_v1_xd x / 60) * n6_c101_psi1 (qOf (n77_v1_xd x)))))) ∧
    ((fun t : ℝ ↦ n21_Mk (n77_v1_xt t) 1 -
        2 * (cexp (t / 60) * n6_c101_phi0 (-cexp (-(2 * t))))) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t))) ∧
    (fun t : ℝ ↦ n21_Mk (n77_v1_xt t) 0 +
        2 * (cexp (49 * t / 60) * n6_c101_phi1 (-cexp (-(2 * t))))) =O[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ)) * Real.exp (-(11 * π ^ 2) / (60 * t)))) :=
  ⟨fun _ hx ↦ ⟨n77_v1_p398_one hx, n77_v1_p398_two hx⟩, n77_v1_p398_three⟩

end MockTheta.N77
