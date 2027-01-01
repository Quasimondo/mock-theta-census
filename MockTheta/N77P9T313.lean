module

public import MockTheta.N77P9T313d
import Mathlib.Tactic

/-!
# v279 Theorem 313, all parts

The conjunction of `n77_p9_thm313_1u` (part (1)), `n77_p9_thm313_2` (part (2)),
`n77_p9_thm313_3i` and `n77_p9_thm313_3` (part (3) (i), (ii) and the inequality of (iii)) and
`n77_p9_thm313_3iii` (the bound on `p·T·K` in (iii)).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N51
  MockTheta.N53 MockTheta.N54

/-- **v279 Theorem 313** (the decaying integral `K = i·P·e^{−πia}·I(a/b)` on `0 ≤ arg x < 90°`):
(1) `I(a/b) = M(x)(1 + O(|x|))` uniformly on `[a₀, a₂] ⊂ (0, 1)`, `0 ≤ arg x ≤ ε_max`;
(2) `|K| ≤ C(ε_max)·(|x| sin ε)^{−1/2}·e^{−(2a − 11/12)π sin ε/(2|x|)}` on `[½, 1]`;
(3) (i) `R_k` decreases strictly from `π²/60` to `−71π²/60`, `R_g` increases, derivatives
`2π Im w₁`, `2π Im w₀`, unique root `a_c`; (ii) `r_k < 0` on `[a_c, 1) × [0°, 90°)` and on
`(a_c, 1) × [0°, 90°]`, `{r_g ≥ 0} ∩ {r_k ≥ 0} = ∅`; (iii) `R_k < 4π²(1 − a) + cot ε·Vol` and
`|p·T·K| ≤ C·e^{−c sin ε/|x|}` on `[a₀, 1] × [ε₀, ε_max]`.

Scope: the second form of (1) (`I(a/b) = M(1 + O(|x|))`, `M = n54_s_M`, `W = n46_W1 a`); (3) (ii)
at `a = 1` and the exceptional point `(a_c, 90°)` as in `n77_p9_thm313_3`.
[formalises: v279 Theorem 313] -/
theorem n77_p9_thm313 :
    (∀ a0 a2 : ℝ, 0 < a0 → a0 ≤ a2 → a2 < 1 → ∀ εm : ℝ, 0 ≤ εm → εm < π / 2 →
      ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a0 a2, ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ x₁ → 0 ≤ arg x →
        arg x ≤ εm → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
        ‖n29_FI δ x (a / z9_b x) - n54_s_M a (n46_W1 a) x‖ ≤
          C * ‖x‖ * ‖n54_s_M a (n46_W1 a) x‖) ∧
    (∀ εm : ℝ, εm < π / 2 → ∀ a : ℝ, 1 / 2 ≤ a → a ≤ 1 → ∀ x : ℂ, x ≠ 0 → 0 < arg x →
      arg x ≤ εm → ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) → ∀ δ : ℝ, 0 < δ →
      δ < π / 2 - arg x / 2 →
      ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)‖ ≤
        Real.exp (π / 12) * Real.exp ((30 * n77_p9_kap εm + 3) * π) / Real.sqrt 2 /
          Real.sqrt (‖x‖ * Real.sin (arg x)) *
          Real.exp (-((2 * a - 11 / 12) * π * Real.sin (arg x) / (2 * ‖x‖)))) ∧
    ((∀ a : ℝ, 0 < a → a < 1 → HasDerivAt n77_p9_Rk (2 * π * (n53_w1 a).im) a ∧
      (n53_w1 a).im < 0 ∧ HasDerivAt n77_p9_Rg (2 * π * (n53_w0 a).im) a ∧
      0 < (n53_w0 a).im) ∧
    StrictAntiOn n77_p9_Rk (Ioo 0 1) ∧ StrictMonoOn n77_p9_Rg (Ioo 0 1) ∧
    Tendsto n77_p9_Rk (𝓝[>] 0) (𝓝 (π ^ 2 / 60)) ∧
    Tendsto n77_p9_Rk (𝓝[<] 1) (𝓝 (-(71 * π ^ 2 / 60))) ∧
    Tendsto n77_p9_Rg (𝓝[>] 0) (𝓝 (-(71 * π ^ 2 / 60))) ∧
    Tendsto n77_p9_Rg (𝓝[<] 1) (𝓝 (π ^ 2 / 60))) ∧
    (∃ ac : ℝ, 0 < ac ∧ ac < 1 / 2 ∧ n77_p9_Rk ac = 0 ∧
      (∀ a ∈ Ioo (0 : ℝ) 1, n77_p9_Rk a = 0 → a = ac) ∧
      (∀ a ε : ℝ, ac ≤ a → a < 1 → 0 ≤ ε → ε < π / 2 → n77_p9_rk a ε < 0) ∧
      (∀ a ε : ℝ, ac < a → a < 1 → 0 ≤ ε → ε ≤ π / 2 → n77_p9_rk a ε < 0) ∧
      (∀ a ε : ℝ, 0 < a → a < 1 → 0 < ε → ε < π / 2 →
        ¬ (0 ≤ n77_p9_rg a ε ∧ 0 ≤ n77_p9_rk a ε)) ∧
      (∀ a ε : ℝ, 0 < a → a < 1 → 0 < ε → ε < π / 2 →
        n77_p9_Rk a < 4 * π ^ 2 * (1 - a) + Real.cos ε / Real.sin ε * n53_Vol a)) ∧
    (∀ a0 : ℝ, 0 < a0 → a0 < 1 → ∀ ε0 εm : ℝ, 0 < ε0 → ε0 ≤ εm → εm < π / 2 →
      ∃ C c x₁ : ℝ, 0 < c ∧ 0 < x₁ ∧ ∀ a ∈ Icc a0 1, ∀ x : ℂ, x ≠ 0 → ε0 ≤ arg x →
        arg x ≤ εm → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
        ‖n21_p x * cexp (π * I * (2 * a - 1) / x) *
            (I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x))‖ ≤
          C * Real.exp (-(c * Real.sin (arg x) / ‖x‖))) := by
  obtain ⟨h3a, h3b, h3c, h3d, h3e, h3f, h3g, -⟩ := n77_p9_thm313_3i
  exact ⟨fun a0 a2 h0 h02 h2 εm h1 h3 ↦ n77_p9_thm313_1u h0 h02 h2 h1 h3,
    fun εm hεm a ha0 ha1 x hx0 harg0 harg hx δ hδ hδ' ↦
      n77_p9_thm313_2 hεm ha0 ha1 hx0 harg0 harg hx hδ hδ',
    ⟨h3a, h3b, h3c, h3d, h3e, h3f, h3g⟩, n77_p9_thm313_3,
    fun a0 h0 h1 ε0 εm he0 he hm ↦ n77_p9_thm313_3iii h0 h1 he0 he hm⟩

end MockTheta.N77
