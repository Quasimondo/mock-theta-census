module

public import MockTheta.N73BT62a
public import MockTheta.N73BT62f
import Mathlib.Tactic

/-!
# v71 Theorem 62, whole: the rates of `W`, `𝔪`, `ω`, `φ₀`, `φ₁` on both radii

The parts are proved in `N73BT62` (second parts of (c), (d)), `N73BT62c` (first part of (c)),
`N73BT62d` (first part of (d), and (e)), `N73BT62a` ((a)), `N73BT62b` ((b)), `N73BT62f` ((f)).
-/

@[expose] public section

open Complex Filter Topology QSeries.Analytic QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N18

/-- **Theorem 62 (c)** of v71: `𝔪(−e^{−ε}) = −¼(π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}·(1 + δ)` with
`|δ| ≤ C·e^{−π²/(8ε)}` for `0 < ε ≤ ε₀`; and `0 < 𝔪(q) < 1` for `0 < q < 1`.

Scope: as in `n73b_theorem62_c1` (every `ε₀ ≤ 4`) and `n73b_theorem62_cd`.
[formalises: v71 Theorem 62 (c)] -/
theorem n73b_theorem62_c {ε₀ : ℝ} (hε₀ : ε₀ ≤ 4) :
    (∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ δ : ℂ,
      n14_frakm (-(Real.exp (-ε) : ℂ)) =
        -(1 / 4) * ((√(π / ε) * Real.exp (-ε / 8) * Real.exp (π ^ 2 / (8 * ε)) : ℝ) : ℂ) *
          (1 + δ) ∧ ‖δ‖ ≤ C * Real.exp (-(π ^ 2 / (8 * ε)))) ∧
    ∀ x : ℝ, 0 < x → x < 1 → ∃ m : ℝ, n14_frakm (x : ℂ) = m ∧ 0 < m ∧ m < 1 :=
  ⟨n73b_theorem62_c1 hε₀, n73b_theorem62_cd.1⟩

/-- **Theorem 62 (d)** of v71: `c·ε^κ·e^{π²/(12ε)} ≤ ω(e^{−ε}) ≤ C·ε^{−κ}·e^{π²/(12ε)}` for
`0 < ε ≤ ε₀`; and `0 < ω(−e^{−ε}) ≤ 1 + (π/(8ε))^{1/2}`.

Scope: as in `n73b_theorem62_d1` (every `ε₀ > 0`) and `n73b_theorem62_cd`.
[formalises: v71 Theorem 62 (d)] -/
theorem n73b_theorem62_d {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ w : ℝ, n73b_om (Real.exp (-ε) : ℂ) = w ∧ c * ε ^ κ * Real.exp (π ^ 2 / (12 * ε)) ≤ w ∧
        w ≤ C * ε ^ (-κ) * Real.exp (π ^ 2 / (12 * ε))) ∧
    ∀ ε : ℝ, 0 < ε →
      ∃ w : ℝ, n73b_om (-(Real.exp (-ε) : ℂ)) = w ∧ 0 < w ∧ w ≤ 1 + √(π / (8 * ε)) :=
  ⟨n73b_theorem62_d1 hε₀, n73b_theorem62_cd.2⟩

/-- **Theorem 62** of v71. Let `0 < ε ≤ ε₀`. (a) At `R = −e^{−ε}`: `s₀(R) > 0`,
`W(R) = s₀(R) + θ` with `0 < θ < 1`, and `s₀(R)` lies between `c·ε^κe^{π²/(20ε)}` and
`C·ε^{−κ}e^{π²/(20ε)}`; (b) at `R = e^{−ε}`: `W(R) = ¼ρ₊(1 + δ)`, `|δ| ≤ C·e^{−1.1/ε}`;
(c) `𝔪(−e^{−ε}) = −¼(π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}(1 + δ)`, `|δ| ≤ Ce^{−π²/(8ε)}`, and
`0 < 𝔪(q) < 1`; (d) the bounds for `ω(e^{−ε})` (rate `π²/12`) and `ω(−e^{−ε})`; (e) those for
`φ₀(e^{−ε})`, `φ₁(e^{−ε})` (rate `π²/120`); (f) `W₁(e^{−ε})/ρ₊ → ¼ + E(0)`.

Scope: one `ε₀ ∈ (0, 1/10]` for all parts (the text takes some `ε₀`; (a) needs `ε₀ ≤ 1/10`);
the constants differ between the parts, as in the text. Notation and scope of each part as in
`n73b_theorem62_a`, `n73b_theorem62_b`, `n73b_theorem62_c`, `n73b_theorem62_d`,
`n73b_theorem62_e`, `n73b_theorem62_f`. Theorems 51 (v66) and 53 (v67) of the "given" are proved
in this repository, so nothing is assumed.
[formalises: v71 Theorem 62] -/
theorem n73b_theorem62 {ε₀ : ℝ} (hε₀ : 0 < ε₀) (h10 : ε₀ ≤ 1 / 10) :
    -- (a)
    (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ s θ : ℝ, n18_s0 (Real.exp (-ε) : ℂ) = s ∧ n18_W (-(Real.exp (-ε) : ℂ)) = s + θ ∧
        0 < s ∧ 0 < θ ∧ θ < 1 ∧ c * ε ^ κ * Real.exp (π ^ 2 / (20 * ε)) ≤ s ∧
        s ≤ C * ε ^ (-κ) * Real.exp (π ^ 2 / (20 * ε))) ∧
    -- (b)
    (∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ δ : ℂ,
      n18_W (Real.exp (-ε) : ℂ) =
        1 / 4 * ((-(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε))) : ℝ) : ℂ) *
          (1 + δ) ∧ ‖δ‖ ≤ C * Real.exp (-(11 / 10 / ε))) ∧
    -- (c)
    ((∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ δ : ℂ,
      n14_frakm (-(Real.exp (-ε) : ℂ)) =
        -(1 / 4) * ((√(π / ε) * Real.exp (-ε / 8) * Real.exp (π ^ 2 / (8 * ε)) : ℝ) : ℂ) *
          (1 + δ) ∧ ‖δ‖ ≤ C * Real.exp (-(π ^ 2 / (8 * ε)))) ∧
      ∀ x : ℝ, 0 < x → x < 1 → ∃ m : ℝ, n14_frakm (x : ℂ) = m ∧ 0 < m ∧ m < 1) ∧
    -- (d)
    ((∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ w : ℝ, n73b_om (Real.exp (-ε) : ℂ) = w ∧ c * ε ^ κ * Real.exp (π ^ 2 / (12 * ε)) ≤ w ∧
        w ≤ C * ε ^ (-κ) * Real.exp (π ^ 2 / (12 * ε))) ∧
      ∀ ε : ℝ, 0 < ε →
        ∃ w : ℝ, n73b_om (-(Real.exp (-ε) : ℂ)) = w ∧ 0 < w ∧ w ≤ 1 + √(π / (8 * ε))) ∧
    -- (e)
    ((∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ x : ℝ, MockTheta.N6.n6_c101_phi0 (Real.exp (-ε) : ℂ) = x ∧
        c * ε ^ κ * Real.exp (π ^ 2 / (120 * ε)) ≤ x ∧
        x ≤ C * ε ^ (-κ) * Real.exp (π ^ 2 / (120 * ε))) ∧
      (∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ κ > (0 : ℝ), ∀ ε, 0 < ε → ε ≤ ε₀ →
      ∃ y : ℝ, MockTheta.N6.n6_c101_phi1 (Real.exp (-ε) : ℂ) = y ∧
        c * ε ^ κ * Real.exp (π ^ 2 / (120 * ε)) ≤ y ∧
        y ≤ C * ε ^ (-κ) * Real.exp (π ^ 2 / (120 * ε)))) ∧
    -- (f)
    ∀ E : ℂ → ℂ, Differentiable ℂ E →
      Tendsto (fun ε : ℝ ↦ (n18_W (Real.exp (-ε) : ℂ) +
          E (weberZR (Real.exp (-ε) : ℂ)) * n18_sh (Real.exp (-ε) : ℂ)) /
            ((-(√(π / ε) * Real.exp (-ε / 6) * Real.exp (π ^ 2 / (6 * ε))) : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 (1 / 4 + E 0)) := by
  have h4 : ε₀ ≤ 4 := by linarith
  exact ⟨n73b_theorem62_a hε₀ h10, n73b_theorem62_b hε₀ h4, n73b_theorem62_c h4,
    n73b_theorem62_d hε₀, n73b_theorem62_e hε₀, n73b_theorem62_f⟩

end MockTheta.N73
