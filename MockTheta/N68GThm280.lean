module

public import MockTheta.N62VMain
import Mathlib.Tactic

/-!
# v252 Theorem 280 (3) with the conclusion about v22 Theorem 13 (b), and Theorem 280 whole

`N53.n53_vc_theorem280_3` is the (L1) inequality of Part (3) on the tilted contour `C′` and the
bound `ε(a) = arctan(Vol(a)/1800) ≥ Vol(a)/1801`; `N62.n62_v_thm13b_explicit` is v22
Theorem 13 (b) on the sector `0 ≤ arg x ≤ arctan(Vol(a)/1800)`, proved with that (L1)
inequality. Together they are Part (3); with Parts (1), (2) (`N53.n53_vc_theorem280_12`) this
is the whole theorem.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N68

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N53 MockTheta.N62

/-- **v252 Theorem 280 (3).** For `0 < a < 1`: (i) for every `0 ≤ τ ≤ Vol(a)/1800` and every
`w ∈ C′`, `H_τ(w) − H_τ(w₀) = −D(w) + τR(w) ≤ −(1/72)·Vol(a)·min(d², d)`; (ii)
`ε(a) = arctan(Vol(a)/1800) ≥ Vol(a)/1801`; (iii) v22 Theorem 13 (b) holds uniformly for
`0 ≤ arg x ≤ ε(a)`: for `W` the root of `W² + W = e^{−2πia}` with `Im W > 0`, `b = √x`,
`t = −2πix`, `|I((a−1)/b) − M(x)| ≤ C·|x|·|M(x)|` for `0 < |x| ≤ x₁`, `0 ≤ arg x ≤ ε(a)`,
`M(x) = (1/(2πb))·(−i)·(2πt/V″(w₀))^{1/2}·e^{V(w₀)/t}`, `V″(w₀) = −(1 + 2W)/(1 + W)`.

Scope: `C′ = n53_vc_C a`, `D = n53_vc_D`, `R = n53_vc_R`, `min(d², d) = n53_vc_m` as in
`n53_vc_theorem280_3`; (iii) is `n62_v_thm13b_explicit` (`I = n29_FI δ x` along `e^{−iδ}ℝ`,
any `0 < δ < π/3`, `Li₂ = Li2c`, `O(t)` written as `C·|x|`); nothing of the text is left out.
[formalises: v252 Theorem 280 (3)] -/
theorem n68_g_thm280_3 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    (∀ τ : ℝ, 0 ≤ τ → τ ≤ n53_Vol a / 1800 → ∀ w ∈ n53_vc_C a,
      -n53_vc_D a w + τ * n53_vc_R a w ≤ -(1 / 72 * n53_Vol a * n53_vc_m a w)) ∧
    n53_Vol a / 1801 ≤ Real.arctan (n53_Vol a / 1800) ∧
    ∀ (W : ℂ) (δ : ℝ), W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im → 0 < δ →
      δ < π / 2 - π / 6 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x →
        arg x ≤ Real.arctan (n53_Vol a / 1800) →
        ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
            (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
            cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
              Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
          C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
            (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
            cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
              Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ := by
  obtain ⟨-, hL1, harc⟩ := n53_vc_theorem280_3 h0 h1
  exact ⟨hL1, harc, fun W δ hW hWi hδ hδ2 ↦ n62_v_thm13b_explicit h0 h1 hW hWi hδ hδ2⟩

/-- **v252 Theorem 280.** For `0 < a < 1`, `tan φ₁ = Vol(a)/(4π²)`, `d = |w − w₀|`:
(1), (2) on the pieces of `C′`: `D ≥ 0.147·Vol·min(d², d)`, `R ≤ 11·min(d², d)` on `C₁′`;
`D ≥ 0.097·Vol·min(d², d)`, `R ≤ 48·min(d², d)` on `C₂′`; `D ≥ (Vol/36)·min(d², d)`,
`R ≤ 29·min(d², d)` on `C₃`, `C₄`, `C₅`, refined on `C₄` to `2.4` for `a ≥ ½` and `9` for
`a ≤ ¼`; (3) v22 Theorem 13 (b) holds uniformly for `0 ≤ arg x ≤ ε(a) = arctan(Vol(a)/1800)`,
and `ε(a) ≥ Vol(a)/1801` (with the (L1) inequality of the proof).

Scope: Parts (1), (2) are `N53.n53_vc_theorem280_12`, Part (3) is `n68_g_thm280_3`, in their
settings (the pieces `n53_vc_C1` … `n53_vc_C5`, `I = n29_FI δ x`); nothing is left out.
[formalises: v252 Theorem 280] -/
theorem n68_g_thm280 {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ((∀ w ∈ n53_vc_C1 a, 0.147 * n53_Vol a * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 11 * n53_vc_m a w) ∧
    (∀ w ∈ n53_vc_C2 a, 0.097 * n53_Vol a * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 48 * n53_vc_m a w) ∧
    (∀ w ∈ n53_vc_C3 a, n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 29 * n53_vc_m a w) ∧
    (∀ w ∈ n53_vc_C4 a, n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 29 * n53_vc_m a w ∧ (1 / 2 ≤ a → n53_vc_R a w ≤ 2.4 * n53_vc_m a w) ∧
      (a ≤ 1 / 4 → n53_vc_R a w ≤ 9 * n53_vc_m a w)) ∧
    (∀ w ∈ n53_vc_C5 a, n53_Vol a / 36 * n53_vc_m a w ≤ n53_vc_D a w ∧
      n53_vc_R a w ≤ 29 * n53_vc_m a w)) ∧
    ((∀ τ : ℝ, 0 ≤ τ → τ ≤ n53_Vol a / 1800 → ∀ w ∈ n53_vc_C a,
      -n53_vc_D a w + τ * n53_vc_R a w ≤ -(1 / 72 * n53_Vol a * n53_vc_m a w)) ∧
    n53_Vol a / 1801 ≤ Real.arctan (n53_Vol a / 1800) ∧
    ∀ (W : ℂ) (δ : ℝ), W ^ 2 + W = cexp (-(2 * π * I * a)) → 0 < W.im → 0 < δ →
      δ < π / 2 - π / 6 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x →
        arg x ≤ Real.arctan (n53_Vol a / 1800) →
        ‖n29_FI δ x ((a - 1) / z9_b x) - 1 / (2 * π * z9_b x) * (-I) *
            (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
            cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
              Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖ ≤
          C * ‖x‖ * ‖1 / (2 * π * z9_b x) * (-I) *
            (2 * π * (-2 * π * I * x) / (-(1 + 2 * W) / (1 + W))) ^ (1 / 2 : ℂ) *
            cexp ((-(Complex.log W ^ 2 / 2) - 2 * π * I * (a - 1) * Complex.log W +
              Li2c (-cexp (Complex.log W))) / (-2 * π * I * x))‖) :=
  ⟨n53_vc_theorem280_12 h0 h1, n68_g_thm280_3 h0 h1⟩

end MockTheta.N68
