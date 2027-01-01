module

public import MockTheta.N53VVol
public import MockTheta.N53P342
import Mathlib.Tactic

/-!
# v252 Lemma P342 as a whole

`n53_lemmaP342` (tagged): the saddle properties (1) (`n53_vv_lemmaP342_1`) and the even-`X`
identities (2) (`n53_p342_two`).
-/

@[expose] public section

open Complex Set Filter Topology Finset
open scoped Real ComplexConjugate QTheory

noncomputable section

namespace MockTheta.N53

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N47

/-- **v252 Lemma P342**: parts (1) (saddle properties, `n53_vv_lemmaP342_1`) and (2) (the shift
identity and `F(z; e^{2πi/X}) = iPe^{−πia}[J(a/b) − z^X·I((a + 1)/b)]`, `n53_p342_two`).

[formalises: v252 Lemma P342]

Scope: as in `n53_vv_lemmaP342_1` and `n53_p342_two` (even `X = 2M`, `δ = 10°`, every real
`a ≤ 1` in (2)). -/
theorem n53_lemmaP342 :
    (
    (∀ a : ℝ, 0 < a → a < 1 →
      (n46_W (1 - a) = -1 - conj (n46_W a) ∧ n46_W (1 - a) = conj (n46_W1 a) ∧
      ‖n46_W (1 - a)‖ = ‖n46_W a‖⁻¹ ∧ n46_r0 (1 - a) = -n46_r0 a ∧
      Complex.log (n46_W1 a) = conj (Complex.log (n46_W (1 - a))) ∧
      Real.log ‖n46_W1 a‖ = -n46_r0 a ∧ (n46_W1 a).arg = -n46_eta0 (1 - a)) ∧
      n53_Vol (1 - a) = n53_Vol a) ∧
    ((∀ a : ℝ, √3 ≤ ‖1 + 2 * n46_W a‖ ∧ ‖1 + 2 * n46_W a‖ ≤ √5) ∧
      (∀ a : ℝ, 0 < a → a < 1 →
        HasDerivAt n46_r0 (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2) a ∧
        -(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2 < 0 ∧
        HasDerivAt n46_eta0 (-(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
          ‖1 + 2 * n46_W a‖ ^ 2) a ∧
        -(2 * π) * (3 / 2 * ‖n46_W a‖⁻¹ ^ 2 + ‖n46_W a‖ ^ 2 / 2 - 1 / 2) /
          ‖1 + 2 * n46_W a‖ ^ 2 < 0) ∧
      StrictAntiOn n46_r0 (Ioo 0 1) ∧ StrictAntiOn n46_eta0 (Ioo 0 1) ∧
      Tendsto n46_r0 (𝓝[>] 0) (𝓝 (Real.log ((1 + √5) / 2))) ∧
      Tendsto n46_r0 (𝓝[<] 1) (𝓝 (-Real.log ((1 + √5) / 2))) ∧
      Tendsto n46_eta0 (𝓝[>] 0) (𝓝 π) ∧ Tendsto n46_eta0 (𝓝[<] 1) (𝓝 0) ∧
      n46_r0 (1 / 2) = 0 ∧ n46_eta0 (1 / 2) = 2 * π / 3) ∧
    ((∀ a : ℝ, 0 < a → a < 1 →
        HasDerivAt (fun t ↦ n53_V t (n53_w0 t)) (2 * π * n46_eta0 a - 2 * π * n46_r0 a * I) a ∧
        HasDerivAt n53_Vol (2 * π * n46_r0 a) a ∧
        HasDerivAt (deriv n53_Vol)
          (2 * π * (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2)) a ∧
        2 * π * (-(2 * π * (n46_W a).im) / ‖1 + 2 * n46_W a‖ ^ 2) < 0 ∧
        2 * Cl2 (π / 3) * min a (1 - a) ≤ n53_Vol a ∧
        n53_Vol a ≤ 2 * π * Real.log Real.goldenRatio * min a (1 - a)) ∧
      Tendsto n53_Vol (𝓝[>] 0) (𝓝 0) ∧ Tendsto n53_Vol (𝓝[<] 1) (𝓝 0) ∧
      Tendsto (deriv n53_Vol) (𝓝[>] 0) (𝓝 (2 * π * Real.log Real.goldenRatio)) ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, n53_vv_Volc a = n53_Vol a) ∧ n53_vv_Volc 0 = 0 ∧
      n53_vv_Volc 1 = 0 ∧ ContinuousOn n53_vv_Volc (Icc 0 1) ∧
      StrictConcaveOn ℝ (Icc 0 1) n53_vv_Volc ∧ n53_Vol (1 / 2) = Cl2 (π / 3) ∧
      StrictMonoOn (fun a ↦ (n53_V a (n53_w0 a)).re) (Ioo 0 1) ∧
      Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[>] 0) (𝓝 (-(19 * π ^ 2 / 15))) ∧
      Tendsto (fun a ↦ (n53_V a (n53_w0 a)).re) (𝓝[<] 1) (𝓝 (-(π ^ 2 / 15))) ∧
      (n53_V (1 / 2) (n53_w0 (1 / 2))).re = -(5 * π ^ 2 / 12) ∧
      -(14 * π ^ 2 / 15) ≤ (n53_V (1 / 4) (n53_w0 (1 / 4))).re) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      0.59 * n53_Vol a ≤ (n46_W a).im ∧
      ∀ q : ℂ, q.re ≤ 0 → π ≤ q.im → Real.log Real.goldenRatio ≤ ‖n53_w0 a - q‖)) ∧
    ∀ M : ℕ, 0 < M → ∀ a : ℝ, a ≤ 1 →
      (n29_FI (π / 18) (n47_x0 M) ((a - 1) / z9_b (n47_x0 M)) -
          cexp (2 * π * I * a) ^ (2 * M) * n29_FI (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) =
        cexp (2 * π * I * a) ^ (2 * M) *
          n29_FI (π / 18) (n47_x0 M) ((a + 1) / z9_b (n47_x0 M)) ∧
      ∑ n ∈ range M, n47_q0 (2 * M) ^ (n * (n + 1) / 2) * cexp (2 * π * I * a) ^ n *
          (-n47_q0 (2 * M); n47_q0 (2 * M))_n =
        I * n33_P (n47_x0 M) * cexp (-(π * I * a)) *
          (n29_FJ (π / 18) (n47_x0 M) (a / z9_b (n47_x0 M)) -
            cexp (2 * π * I * a) ^ (2 * M) *
              n29_FI (π / 18) (n47_x0 M) ((a + 1) / z9_b (n47_x0 M)))) :=
  ⟨n53_vv_lemmaP342_1, fun _ hM _ ha ↦ n53_p342_two hM ha⟩

end MockTheta.N53
