module

public import MockTheta.N66CBound
import Mathlib.Tactic

/-!
# v15 Lemma 2′ with `K = 1`, as bounds

On the wedge `n66_W` (`60° ≤ |arg x| < 90°` up to `|x| ≤ 2|Im x|`, `|x|` small,
`Re(1/x) > ½`), with `w` on the left ray `n49_wL ρ α` or the right ray `n49_wR ρ α`
(`α = arg x/2 − 10°`): the left form gives `|C₀e^{−w²/(2t)}/Φ_b(bs)| ≤ K·e^{Re(G_L(w)/t)}` and the
right form (inversion) `≤ K·e^{Re(G_R(w)/t)}`.
-/

@[expose] public section

open Complex
open scoped Real

noncomputable section

namespace MockTheta.N66

open MockTheta.Z9 MockTheta.N29 MockTheta.N49 MockTheta.N62 MockTheta.V189

/-- **v15 Lemma 2′ for `K = 1`, as bounds.** For `x` in the wedge `n66_W` and `ρ ≥ 0`, with
`w = n49_wL ρ α` on the left half and `w = n49_wR ρ α` on the right half
(`α = arg x/2 − 10°`), `t = −2πix`, `1/Φ_b(bs) = n62_s_Psi x (w/(2πb))`:
`|C₀·e^{−w²/(2t)}/Φ_b(bs)| ≤ K·e^{Re(G(w)/t)}` with `G = G_L`, resp. `G_R`, and a constant `K`
independent of `x` and `ρ`; in addition (left form, exact) `1/Φ_b(bs) = e^{Li₂(−e^w)/t + E}·D`
with `|E| ≤ B₀`, `e^{−2} ≤ |D| ≤ e²`.

Scope: `K = 1`, the terms `−½ln 2 + t/24 + log D + O(|t|)` of (2.1′) and `O(1) + log D′` of
the right form are bounded rather than expanded; only the wedge `|x| ≤ 2|Im x|`,
`Re x > 0` (the range where Lemma 3′ uses it); the expansions for `K ≥ 2` are not formalised.
[formalises: v15 Lemma 2′ (K = 1, as bounds on the wedge)] -/
theorem n66_lemma2 : ∃ K : ℝ, ∀ x ∈ n66_W, ∀ ρ : ℝ, 0 ≤ ρ →
    (‖n62_s_C0 x * cexp (-(n49_wL ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
        n62_s_Psi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x))‖ ≤
      K * Real.exp ((n49_GL (n49_wL ρ (arg x / 2 - π / 18)) / n62_s_t x).re)) ∧
    (‖n62_s_C0 x * cexp (-(n49_wR ρ (arg x / 2 - π / 18) ^ 2 / (2 * n62_s_t x))) *
        n62_s_Psi x (n49_wR ρ (arg x / 2 - π / 18) / (2 * π * z9_b x))‖ ≤
      K * Real.exp ((n49_GR (n49_wR ρ (arg x / 2 - π / 18)) / n62_s_t x).re)) ∧
    ∃ E D : ℂ, ‖E‖ ≤ n66_B0 ∧ Real.exp (-2) ≤ ‖D‖ ∧ ‖D‖ ≤ Real.exp 2 ∧
      n62_s_Psi x (n49_wL ρ (arg x / 2 - π / 18) / (2 * π * z9_b x)) =
        cexp (Li2c (-cexp (n49_wL ρ (arg x / 2 - π / 18))) / n62_s_t x + E) * D :=
  ⟨n66_K, fun _ hx _ hρ ↦ ⟨n66_left hx hρ, n66_right hx hρ, n66_Psi_form hx hρ⟩⟩

end MockTheta.N66
