module

public import MockTheta.N68BDec
public import MockTheta.N68BGrow
public import MockTheta.N63GCor2
public import MockTheta.N51DecHalf
public import MockTheta.N51GrowThm6
import Mathlib.Tactic

/-!
# v248 Theorem 271 (1) at real `x`: the `e^w`-integrals `I(b ± 1/(2b))` at `a = ½`

Notation of `N68BDec`, `N68BGrow` at `a = ½`: `W₁ = e^{−2πi/3}` (decaying), `W₀ = e^{2πi/3}`
(growing), `c_k^{int}(W; 1) = n63_g_cint1 N (Log W) k` (`N63GCoef`, amplitude `e^{w − w*}a_m(w)`).

* `n68_b_half`: `I(b + 1/(2b)) = e^{−2πi/3}·M₁(x)·(Σ_{k<N} c_k^{int}(W₁; 1)t^k + O(x^N))` and
  `I(b − 1/(2b)) = e^{2πi/3}·M₀(x)·(Σ_{k<N} c_k^{int}(W₀; 1)t^k + O(x^N))` (`n68_b_dec`,
  `n68_b_grow` at `κ = 1`);
* `n68_b_thm271_one` (tagged): v248 Theorem 271 (1) at real `x`, all three bullets.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real Nat

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N51 MockTheta.N63

/-- **The `e^w`-integrals at `a = ½` to all orders, at real `x`** (`r = 1`). -/
theorem n68_b_half {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ < π / 2) {N : ℕ} (hN : 1 ≤ N) :
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (z9_b x + 1 / (2 * z9_b x)) - cexp (-(2 * π * I / 3)) *
          n51_dM (1 / 2) (cexp (-(2 * π * I / 3))) x * ∑ k ∈ Finset.range N,
            n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) k * (-2 * π * I * x) ^ k‖ ≤
        C * x ^ N * ‖n51_dM (1 / 2) (cexp (-(2 * π * I / 3))) x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) *
          n63_g_Mgrow (1 / 2) (cexp (2 * π * I / 3)) x * ∑ k ∈ Finset.range N,
            n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) k * (-2 * π * I * x) ^ k‖ ≤
        C * x ^ N * ‖n63_g_Mgrow (1 / 2) (cexp (2 * π * I / 3)) x‖) := by
  have ha0 : (0 : ℝ) < 1 / 2 := by norm_num
  have ha1 : (1 / 2 : ℝ) < 1 := by norm_num
  constructor
  · obtain ⟨C, x₁, hx₁, h⟩ := n68_b_dec ha0 ha1 n51_dh_eq n51_dh_im zero_le_one le_rfl hδ hδ2 hN
    refine ⟨C, x₁, hx₁, fun x hx hxx ↦ ?_⟩
    have := h x hx hxx
    simp only [ofReal_one, one_mul, n68_cint_one,
      Complex.exp_log (n51_dw_ne n51_dh_im)] at this
    rw [show z9_b x + 1 / (2 * z9_b x) = z9_b x + ((1 / 2 : ℝ) : ℂ) / z9_b x by
      push_cast; ring]
    exact this
  · obtain ⟨hW, hWi⟩ := n51_gm_half_W
    obtain ⟨C, x₁, hx₁, h⟩ := n68_b_grow ha0 ha1 hW hWi zero_le_one le_rfl hδ hδ2 hN
    refine ⟨C, x₁, hx₁, fun x hx hxx ↦ ?_⟩
    have := h x hx hxx
    simp only [ofReal_one, one_mul, n68_cint_one, Complex.exp_log (n51_gW_ne hWi)] at this
    have hxr : 0 < (x : ℂ).re := by simpa using hx
    have hb := n29_b_ne hxr
    have hb2 := n29_b_sq hxr
    rw [show z9_b x - 1 / (2 * z9_b x) = (((1 / 2 : ℝ) : ℂ) - 1 + x) / z9_b x by
      push_cast
      generalize z9_b (x : ℂ) = B at hb hb2 ⊢
      rw [← hb2]; field_simp; ring]
    exact this

/-- **v248 Theorem 271 (1) at real `x`**: for `0 < a < 1`, `N ≥ 1`, `t = −2πix`, `b = √x`,
`I = n29_FI δ x`: (decaying) `I(a/b) = M₁(x)·(Σ_{k<N} c_k^{int}(W₁; 0)t^k + O(x^N))`,
`Im W₁ < 0`, `M₁ = n51_dM a W₁ x`; (growing) `I((a−1)/b) = M₀(x)·(Σ_{k<N} c_k^{int}(W₀; 0)t^k +
O(x^N))`, `Im W₀ > 0`, `M₀ = n63_g_Mgrow a W₀ x`; (`e^w`-integrals at `a = ½`)
`I(b ± 1/(2b)) = e^{∓2πi/3}·M(x)·(Σ_{k<N} c_k^{int}(W; 1)t^k + O(x^N))` with
`W = e^{∓2πi/3}` and `M = M₁`, resp. `M₀`, at `a = ½`.

Scope: real `x → 0⁺` only (the text has the sectors `0 ≤ arg x ≤ 60°`, `≤ ε(a)`, `≤ 11°`);
`0 < δ < π/2`; `c_k^{int}(W; r)` is `n63_g_cint N (Log W) k` (`r = 0`) and `n63_g_cint1`
(`r = 1`), Lemma P337's `c_k` at the Taylor data of `V` and of the amplitude
`e^{r(w − w*)}·exp(Σ_{j≥1} B_{2j}(½)/(2j)!·t^{2j−1}Li_{2−2j}(−e^w))` (the text's definition, the
factor `e^{rw*}` taken out in front; the rational form in `W` is `N68ERat`). Proof:
`n63_g_thm271_one`, `n68_b_half`.
[formalises: v248 Theorem 271 (1 at real x)] -/
theorem n68_b_thm271_one {a δ : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hδ : 0 < δ)
    (hδ2 : δ < π / 2) {N : ℕ} (hN : 1 ≤ N) :
    ((∀ W : ℂ, W ^ 2 + W = cexp (-(2 * π * I * a)) → W.im < 0 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x (a / z9_b x) - n51_dM a W x *
            ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
          C * x ^ N * ‖n51_dM a W x‖) ∧
    (∀ W : ℂ, W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
        ‖n29_FI δ x ((a - 1) / z9_b x) - n63_g_Mgrow a W x *
            ∑ k ∈ Finset.range N, n63_g_cint N (Complex.log W) k * (-2 * π * I * x) ^ k‖ ≤
          C * x ^ N * ‖n63_g_Mgrow a W x‖)) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (z9_b x + 1 / (2 * z9_b x)) - cexp (-(2 * π * I / 3)) *
          n51_dM (1 / 2) (cexp (-(2 * π * I / 3))) x * ∑ k ∈ Finset.range N,
            n63_g_cint1 N (Complex.log (cexp (-(2 * π * I / 3)))) k * (-2 * π * I * x) ^ k‖ ≤
        C * x ^ N * ‖n51_dM (1 / 2) (cexp (-(2 * π * I / 3))) x‖) ∧
    (∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℝ, 0 < x → x ≤ x₁ →
      ‖n29_FI δ x (z9_b x - 1 / (2 * z9_b x)) - cexp (2 * π * I / 3) *
          n63_g_Mgrow (1 / 2) (cexp (2 * π * I / 3)) x * ∑ k ∈ Finset.range N,
            n63_g_cint1 N (Complex.log (cexp (2 * π * I / 3))) k * (-2 * π * I * x) ^ k‖ ≤
        C * x ^ N * ‖n63_g_Mgrow (1 / 2) (cexp (2 * π * I / 3)) x‖) :=
  ⟨n63_g_thm271_one ha0 ha1 hδ hδ2 hN, n68_b_half hδ hδ2 hN⟩

end MockTheta.N68
