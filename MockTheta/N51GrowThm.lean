module

public import MockTheta.N51GrowThm6
public import MockTheta.N51GrowHeight
public import MockTheta.N51GrowContour
import Mathlib.Tactic

/-!
# v22 Theorem 13 (a): the growing state integral at real `x`; v19 Theorem 6 (growing half)

Real `x > 0`, `b = √x`, `t = −2πix`, `I(u) = n29_FI δ x u` the state integral of v12 along
`e^{−iδ}ℝ` (`0 < δ < π/2`), with `1/Φ_b = n29_Psi x (n29_c x)` (Faddeev's integral).

* `n51_grow_thm13` (v22 Theorem 13 (a)): for `0 < a < 1` and `W² + W = e^{−2πia}`,
  `Im W > 0`: `I((a−1)/b) = M(x)·(1 + O(x))`,
  `M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`, `w₀ = Log W`,
  `V″(w₀) = −(1 + 2W)/(1 + W)`. Proof: the contour identity (`n51_grow_contour`), (L1)
  (`n51_grow_L1`), (L2) (`n51_g_E_bound`, `n51_g_E_near`), Taylor (`n51_g_taylor`), and Lemma L
  (`laplace_method_rel`), assembled in `n51_gm_main_of`;
* `n51_grow_thm13_exp`: with the factor `e^w`, `I(b + (a−1)/b) = W·M(x)·(1 + O(x))` (v26 §2);
* `n51_grow_thm6`: at `a = ½`, `I(−1/(2b)) = (t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·
  exp((−5π²/12 − i·Cl₂(π/3))/t)·(1 + O(x))` and `I(b − 1/(2b)) = e^{2πi/3}·(the same)·(1 + O(x))`
  (the growing half of v19 Theorem 6 at real `x`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N51

open MockTheta.V189 MockTheta.Z9 MockTheta.N29

section W

variable {a : ℝ} {W : ℂ}

/-- **Theorem 13 (a)** of v22: for real `x → 0⁺`, `b = √x`, `t = −2πix`, `0 < a < 1`, `W` the
root of `W² + W = e^{−2πia}` with `Im W > 0`, `w₀ = Log W`,
`V(w) = −w²/2 − 2πi(a − 1)w + Li₂(−e^w)` and `V″(w₀) = −(1 + 2W)/(1 + W)`:

  `I((a−1)/b) = (1/(2πb))·(2πt/(−V″(w₀)))^{1/2}·e^{V(w₀)/t}·(1 + O(t))`,

the root being the one whose quotient by `−i` has positive real part, i.e.
`−i·(2πt/V″(w₀))^{1/2}` with the principal root: `|I − M(x)| ≤ C·x·|M(x)|` for `0 < x ≤ x₁`.

Scope: real `x` only (part (b), `0 ≤ arg x ≤ ε(a)`, is not formalised); `I = n29_FI δ x` along
`e^{−iδ}ℝ`, any `0 < δ < π/2`, with `1/Φ_b = n29_Psi x (n29_c x)`; `Li₂ = Li2c` (on the cut the
value from below); the error `O(t)` as `C·x`. The contour is the one of v22 §2 (`n51_gGam`),
the (L1) constant is not explicit. The text's "(2πt/(−V″))^{1/2} with the root whose quotient by
`−i` has positive real part" is written as `−i·(2πt/V″)^{1/2}`, principal root.
[formalises: v22 Theorem 13 (a)] -/
theorem n51_grow_thm13 {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
        C * x * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
            Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  refine n51_gm_main_of ha0 ha1 hW hWi (n51_grow_L1 ha0 ha1 hW hWi) fun x hx _ ↦ ?_
  have h := (n51_grow_contour (c := a - 1) hx hδ hδ2 (by linarith) (by linarith)
    (Real.log ‖W‖) (arg W) hη0 hη1).2
  push_cast at h
  exact h

/-- v22 Theorem 13 (a) with the factor `e^w` (v26 §2): `I(b + (a−1)/b) = W·M(x)·(1 + O(x))`. -/
theorem n51_grow_thm13_exp {δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hW : W ^ 2 + W = cexp (-(2 * π * I * a))) (hWi : 0 < W.im) (hδ : 0 < δ)
    (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x ((a - 1 + x) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) * W‖ ≤
        C * x * ‖1 / (2 * π * z9_b x) * (-I) *
          (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
          cexp (n51_gV a (Complex.log W) / (-2 * π * I * x)) * W‖ := by
  obtain ⟨hη0, hη1⟩ := n51_gW_arg hWi
  refine n51_gm_main_exp_of ha0 ha1 hW hWi (n51_grow_L1 ha0 ha1 hW hWi) fun x hx _ hxa ↦ ?_
  have h := (n51_grow_contour (c := a - 1 + x) hx hδ hδ2 (by linarith) (by linarith)
    (Real.log ‖W‖) (arg W) hη0 hη1).2
  push_cast at h
  exact h

end W

/-- The growing half of **v19 Theorem 6** at real `x` (`a = ½`, `W = e^{2πi/3}`):
`I(−1/(2b)) = (t/2π)^{1/2}·3^{−1/4}·e^{−iπ/12}·b^{−1}·exp((−5π²/12 − i·Cl₂(π/3))/t)·(1 + O(x))`
and `I(b − 1/(2b)) = e^{2πi/3}·(the same)·(1 + O(x))`, principal roots, `t = −2πix`. -/
theorem n51_grow_thm6 {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (-1 / (2 * z9_b x)) -
          (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x))‖ ≤
        C * x * ‖(-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x))‖ ∧
      ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) *
          ((-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x)))‖ ≤
        C * x * ‖cexp (2 * π * I / 3) *
          ((-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
            cexp (-(π * I / 12)) * (1 / z9_b x) *
            cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x)))‖ := by
  obtain ⟨hW, hWi⟩ := n51_gm_half_W
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  obtain ⟨C₁, x₁, hx₁, h1⟩ := n51_grow_thm13 ha0 ha1 hW hWi hδ hδ2
  obtain ⟨C₂, x₂, hx₂, h2⟩ := n51_grow_thm13_exp ha0 ha1 hW hWi hδ hδ2
  refine ⟨max C₁ C₂, min x₁ x₂, lt_min hx₁ hx₂, fun x hx hxm ↦ ?_⟩
  have hxr : 0 < (x : ℂ).re := by simpa using hx
  have hb := n29_b_ne hxr
  have hb2 := n29_b_sq hxr
  have hM := n51_gm_half_M hx
  have hV := n51_gm_half_V
  set G := (-2 * π * I * x / (2 * π)) ^ (1 / 2 : ℂ) * ((3 : ℝ) ^ (-(1 / 4) : ℝ) : ℝ) *
    cexp (-(π * I / 12)) * (1 / z9_b x) *
    cexp ((-(5 * (π : ℂ) ^ 2 / 12) - I * (Cl2 (π / 3) : ℂ)) / (-2 * π * I * x)) with hG
  have hxn : 0 ≤ x * ‖G‖ := by positivity
  constructor
  · have h := h1 x hx (hxm.trans (min_le_left _ _))
    have e1 : ((((1 / 2 : ℝ) : ℂ) - 1) / z9_b x) = -1 / (2 * z9_b x) := by
      field_simp; push_cast; ring
    have e2 : 1 / (2 * π * z9_b x) * (-I) * (2 * π * (-2 * π * I * x) /
        (-(1 + 2 * cexp (2 * π * I / 3)) / (1 + cexp (2 * π * I / 3)))) ^ (1 / 2 : ℂ) *
        cexp ((-(Complex.log (cexp (2 * π * I / 3)) ^ 2 / 2) - 2 * π * I * (((1 / 2 : ℝ) : ℂ)
          - 1) * Complex.log (cexp (2 * π * I / 3)) +
          Li2c (-cexp (Complex.log (cexp (2 * π * I / 3))))) / (-2 * π * I * x)) = G := by
      rw [hM, show (-(Complex.log (cexp (2 * π * I / 3)) ^ 2 / 2) - 2 * π * I *
        (((1 / 2 : ℝ) : ℂ) - 1) * Complex.log (cexp (2 * π * I / 3)) +
        Li2c (-cexp (Complex.log (cexp (2 * π * I / 3))))) =
        n51_gV (1 / 2) (Complex.log (cexp (2 * π * I / 3))) from rfl, hV]
    rw [e1, e2] at h
    refine h.trans ?_
    gcongr
    exact le_max_left _ _
  · have h := h2 x hx (hxm.trans (min_le_right _ _))
    have e1 : ((((1 / 2 : ℝ) : ℂ) - 1 + x) / z9_b x) = z9_b x - 1 / (2 * z9_b x) := by
      generalize z9_b x = b at hb hb2 ⊢
      rw [← hb2]; field_simp; push_cast; ring
    have e2 : 1 / (2 * π * z9_b x) * (-I) * (2 * π * (-2 * π * I * x) /
        (-(1 + 2 * cexp (2 * π * I / 3)) / (1 + cexp (2 * π * I / 3)))) ^ (1 / 2 : ℂ) *
        cexp (n51_gV (1 / 2) (Complex.log (cexp (2 * π * I / 3))) / (-2 * π * I * x)) *
        cexp (2 * π * I / 3) = cexp (2 * π * I / 3) * G := by
      rw [hM, hV]; ring
    rw [e1, e2] at h
    refine h.trans ?_
    have := norm_nonneg (cexp (2 * π * I / 3) * G)
    gcongr
    exact le_max_right _ _

end MockTheta.N51
