module

public import MockTheta.N73DS3E
public import MockTheta.N55BPropL
public import MockTheta.N27H2
import Mathlib.Tactic

/-!
# v72 Theorem 63 (b): the free component of `𝒩` without mock theta functions

For `Im x < 0`, `Q = e^{−2πix}`, `P = e^{πi/x}` and `𝒩 = n₊·U₊ + n₋·U₋` (v72 §1):

  `n₊ = 𝔰(Q) − ½κ₊·s₀(−P) − ¼κ₊·P^{1/8}(P; P²)∞·∫_ℝ e^{πiy²/(2x)}/cosh(πy) dy`

(`n73d_theorem63_b`). Proof as in v72: Theorem 63 (a), `W(−P) = s₀ + (P; P²)∞·𝔪(P)`,
Proposition L at `τ = 1/(2x)` and Weber's `(P; P²)∞ = √2·P^{1/24}Q^{1/24}(−Q; Q)∞`.
-/

@[expose] public section

open Complex MeasureTheory
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18 MockTheta.N20 MockTheta.N26 MockTheta.N27 MockTheta.N55

variable {x : ℂ}

/-- `(ix)^{−1/2}·(−i/(2x))^{−1/2} = √2` for `Im x < 0` (principal powers). -/
lemma n73d_cpow_const (hx : x.im < 0) :
    (I * x) ^ (-(1 / 2) : ℂ) * (-I * (1 / (2 * x))) ^ (-(1 / 2) : ℂ) = ((√2 : ℝ) : ℂ) := by
  have hx0 : x ≠ 0 := n27_x_ne_zero hx
  set w : ℂ := I * x with hw
  have hre : 0 < w.re := by simp [hw]; linarith
  have hw0 : w ≠ 0 := fun h ↦ by simp [h] at hre
  have harg : |w.arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hre)
  have h1 : -I * (1 / (2 * x)) = (2 * w)⁻¹ := by
    rw [hw]; field_simp; ring_nf; rw [I_sq]; ring
  have h2w : (2 * w).arg ≠ π := by
    rw [show (2 : ℂ) * w = ((2 : ℝ) : ℂ) * w by norm_num,
      Complex.arg_real_mul _ (by norm_num : (0 : ℝ) < 2)]
    intro h; rw [h] at harg; rw [abs_of_pos Real.pi_pos] at harg; linarith [Real.pi_pos]
  have h3 : (2 * w) ^ (-(1 / 2) : ℂ) = (2 : ℂ) ^ (-(1 / 2) : ℂ) * w ^ (-(1 / 2) : ℂ) := by
    apply Complex.mul_cpow
    rw [show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.arg_ofReal_of_nonneg (by norm_num),
      zero_add]
    exact ⟨by linarith [(abs_lt.mp harg).1, Real.pi_pos], by linarith [(abs_lt.mp harg).2,
      Real.pi_pos]⟩
  have h4 : ((2 : ℂ) ^ (-(1 / 2) : ℂ))⁻¹ = ((√2 : ℝ) : ℂ) := by
    have e := Complex.ofReal_cpow (x := 2) (by norm_num) (1 / 2)
    push_cast at e
    rw [Complex.cpow_neg, inv_inv, ← e, Real.sqrt_eq_rpow]
  have hwp : w ^ (-(1 / 2) : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; tauto
  rw [h1, Complex.inv_cpow _ _ h2w, h3, mul_inv, ← h4]
  field_simp

/-- **Theorem 63 (b)** (v72): for `Im x < 0` and `𝒩 = n₊·U₊ + n₋·U₋`,
`n₊ = 𝔰(Q) − ½κ₊·s₀(−P) − ¼κ₊·P^{1/8}(P; P²)∞·∫_ℝ e^{πiy²/(2x)}/cosh(πy) dy`.

Scope: without hypotheses (S3, E and Proposition L are formalised); `n₊`, `n₋` are any complex
numbers with `𝒩 = n₊·U₊ + n₋·U₋`. `𝔰` is `n18_frs`; `s₀(−P)` (the sum of tails `s₀` of the
pair in the variable `R = −P`, base `p = −R = P`) is `n18_s0 P`; `P^{1/8} = e^{πi/(8x)}`.
[formalises: v72 Theorem 63 (b)] -/
theorem n73d_theorem63_b (hx : x.im < 0) (np nm : ℂ)
    (h : n27_calN x = np • T5.cUp (n27_Q x) + nm • T5.cUm (n27_Q x)) :
    np = n18_frs (n27_Q x) - 1 / 2 * n27_kapP x * n18_s0 (n27_P x) -
      1 / 4 * n27_kapP x * n27_Pp x (1 / 8) * (n27_P x; n27_P x ^ 2)_∞ *
        ∫ y : ℝ, cexp (π * I * (y : ℂ) ^ 2 / (2 * x)) / cosh (π * y) := by
  have hx0 : x ≠ 0 := n27_x_ne_zero hx
  have ha := (n73d_theorem63_a hx np nm h).1
  have hW : n18_W (-n27_P x) =
      n18_s0 (n27_P x) + (n27_P x; n27_P x ^ 2)_∞ * n14_frakm (n27_P x) := by
    rw [n18_W, neg_neg, neg_sq]
  have hτ : 0 < (1 / (2 * x)).im := by
    rw [one_div, Complex.inv_im, neg_div]
    have : 0 < Complex.normSq (2 * x) := Complex.normSq_pos.mpr (by simpa using hx0)
    simp only [Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat, zero_mul, add_zero]
    have : (2 * x.im) / Complex.normSq (2 * x) < 0 := div_neg_of_neg_of_pos (by linarith) this
    linarith
  have hL := n55b_propositionL hτ
  have e1 : cexp (2 * π * I * (1 / (2 * x))) = n27_P x := by
    rw [n27_P]; congr 1; field_simp
  have e2 : cexp (-(π * I / (1 / (2 * x)))) = n27_Q x := by
    rw [n27_Q]; congr 1; field_simp
  have e3 : cexp (-(π * I * (1 / (2 * x)) / 4)) = n27_Pp x (-(1 / 8)) := by
    rw [n27_Pp]; congr 1; field_simp; ring
  have e4 : cexp (π * I / (4 * (1 / (2 * x)))) = n27_Qp x (-(1 / 4)) := by
    rw [n27_Qp]; congr 1; field_simp
  have e5 : (∫ y : ℝ, cexp (π * I * (1 / (2 * x)) * (y : ℂ) ^ 2) / cosh (π * y)) =
      ∫ y : ℝ, cexp (π * I * (y : ℂ) ^ 2 / (2 * x)) / cosh (π * y) := by
    congr 1; funext y; congr 2; field_simp
  rw [e1, e2, e3, e4, e5] at hL
  have hc := n73d_cpow_const hx
  have hPi := n27_h_eta1 hx
  have hPP : n27_Pp x (1 / 8) * n27_Pp x (-(1 / 8)) = 1 := by
    rw [n27_Pp, n27_Pp, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  have hexpP : n27_Pp x (-(1 / 6)) * n27_Pp x (1 / 24) * n27_Pp x (1 / 8) = 1 := by
    rw [n27_Pp, n27_Pp, n27_Pp, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  have hexpQ : n27_Qp x (5 / 24) * n27_Qp x (1 / 24) * n27_Qp x (-(1 / 4)) = 1 := by
    rw [n27_Qp, n27_Qp, n27_Qp, ← Complex.exp_add, ← Complex.exp_add]
    convert Complex.exp_zero using 2; ring
  have hs2 : ((√2 : ℝ) : ℂ) * ((√2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  -- 𝔪(P) from Proposition L
  set c := (-I * (1 / (2 * x))) ^ (-(1 / 2) : ℂ)
  set M := n18_frM (n27_Q x)
  set m := n14_frakm (n27_P x)
  set H := ∫ y : ℝ, cexp (π * I * (y : ℂ) ^ 2 / (2 * x)) / cosh (π * y)
  have hm : m = n27_Pp x (1 / 8) * (1 / 2 * H - c * n27_Qp x (-(1 / 4)) * M) := by
    linear_combination n27_Pp x (1 / 8) * hL - m * hPP
  rw [n18_X, hW, hm] at ha
  rw [n27_kapP] at ha ⊢
  rw [hPi] at ha ⊢
  set EQ := n27_Qp x (5 / 24) * n27_Qp x (1 / 24) * n27_Qp x (-(1 / 4))
  set EP := n27_Pp x (-(1 / 6)) * n27_Pp x (1 / 24) * n27_Pp x (1 / 8)
  set D := (-n27_Q x; n27_Q x)_∞
  linear_combination -ha - (1 / 2 * ((√2 : ℝ) : ℂ) * EQ * EP * D * M) * hc -
    (1 / 2 * EQ * EP * D * M) * hs2 - (D * M * EQ) * hexpP - (D * M) * hexpQ

end MockTheta.N73
