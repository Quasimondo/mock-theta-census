module

public import MockTheta.N57CP174a
public import MockTheta.N55DP195
import Mathlib.Tactic

/-!
# v180 Lemma P174, whole: the weights `(−q)_g` at `q = ζe^{−t}`

`ζ` a primitive root of unity of even order `N = 2M`. The three parts are proved in
`N57CP174a` ((a), the integral bound with `A(V) = π²/6 − Li₂(e^{−V})`) and `N55DP195`
((b) and (c)); `n69_c_lemmaP174` combines them.
-/

@[expose] public section

open Complex

noncomputable section

namespace MockTheta.N69

open MockTheta.N55 MockTheta.N57

/-- **v180 Lemma P174** (the weights `(−q)_g`), at `q = ζe^{−t}`, `ζ` a primitive root of unity
of even order `N = 2M`, `A(V) = ∫₀^V −log(1 − e^{−s}) ds`.
(a) There is `C` with `|(−q)_g| ≤ C·t^{−1/2}·exp(−A(Ntg)/(N²t))` for all `g ≥ 0`, `0 < t ≤ 1`.
(b) `|(−q)_g| ≤ C·t^{⌊(g+M)/N⌋}` with `C = 2^g g^{⌊(g+M)/N⌋}`; `(−ζ; ζ)_g = 0` exactly for
`g ≥ M`.
(c) For real `a > 0`, `C₁` and an integer `G ≥ 0` there is `C` with
`Σ_{g≥G} e^{−atg²/2+C₁tg}·|(−q)_g| ≤ C·t^{G/N−1/2}` (the series converging) for `0 < t ≤ 1`.

Scope: setting as in the text, `(−q)_g = qPochhammer (−q) q g` and `A = n57c_A` (shown equal to
the integral for `V ≥ 0`). Hypotheses that differ: (b) holds for every `t > 0` and every `g` with
the explicit constant (the text: bounded `g`, `C` depending on the bound); (c) for every real
`C₁` (the text: `C₁ ≥ 0`). Nothing of the statement is left out.
[formalises: v180 Lemma P174] -/
theorem n69_c_lemmaP174 {M : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) :
    ((∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g : ℕ,
      ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
        C * t ^ (-(1 / 2 : ℝ)) * Real.exp (-n57c_A (2 * M * t * g) / ((2 * M) ^ 2 * t))) ∧
    (∀ V : ℝ, 0 ≤ V → n57c_A V = ∫ s in (0 : ℝ)..V, -Real.log (1 - Real.exp (-s)))) ∧
    ((∀ t : ℝ, 0 < t → ∀ g : ℕ, ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) g‖ ≤
      2 ^ g * (g : ℝ) ^ ((g + M) / (2 * M)) * t ^ ((g + M) / (2 * M))) ∧
    (∀ g : ℕ, qPochhammer (-ζ) ζ g = 0 ↔ M ≤ g)) ∧
    (∀ a : ℝ, 0 < a → ∀ (C₁ : ℝ) (G : ℕ), ∃ C : ℝ, ∀ t : ℝ, 0 < t → t ≤ 1 →
      Summable (fun n : ℕ ↦ Real.exp (-(a * t * ((G + n : ℕ) : ℝ) ^ 2 / 2) +
        C₁ * t * (G + n : ℕ)) * ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖) ∧
      ∑' n : ℕ, Real.exp (-(a * t * ((G + n : ℕ) : ℝ) ^ 2 / 2) + C₁ * t * (G + n : ℕ)) *
        ‖qPochhammer (-(ζ * cexp (-t))) (ζ * cexp (-t)) (G + n)‖ ≤
        C * t ^ ((G : ℝ) / (2 * M) - 1 / 2)) :=
  ⟨n57c_lemmaP174a hζ hM, n55d_lemmaP174_bc hζ hM⟩

end MockTheta.N69
