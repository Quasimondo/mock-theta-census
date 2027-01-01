module

public import MockTheta.N77M9Sing
public import MockTheta.N77M9Half
import Mathlib.Tactic

/-!
# v276 Theorem 308

Parts (1), (2) on the patches (`n77_m9_thm308F`), the directions `[−120°, −41°]` at `a = ½`
(`n77_m9_thm308_half`, with v17 Theorem 5), and part (3): the jump and the singularity of `B`
(`n77_m9_thm308_sing`, with v19 Theorem 7).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- **v276 Theorem 308**:

(1), (2) on each patch, with the directions `θ₀ ∈ [−36°, −35°]` (A), `[−112°, −110°]` (B),
`[−112°, −88°]` (C), `[−72°, −42°]` (D), `[−112°, −41°]` (C5-5 at `a = ½`): the Borel transform
`B` of `Σ c_k(z)tᵏ` is holomorphic on the strips of width `1/σ` around the rays, of exponential
type `1/R` on narrower strips, `F(a; t) = 𝒮_{θ₀}[B](t)` on `C_R(θ₀)`, and `iPe^{−πia}(J − I)` (A)
resp. `iPe^{−πia}J = 𝒮_{θ₀}[B](t)` at real `0 < 2πx < R·cos(θ₀ + 90°)`; at `a = ½` the same on
the neighbourhood of the whole sector `[−120°, −41°]` (with v17 Theorem 5);
(3) for `a ∈ [0.10, 0.11]` and small real `x > 0`, `𝒮_{−111°} − 𝒮_{−35.5°} = iPe^{−πia}I(a/b)`
for any continuations of `Σ c_k ξᵏ/k!` to strips around the two rays, and `B` has no
holomorphic continuation of exponential type to a neighbourhood of the closed sector
`−111° ≤ arg ξ ≤ −35.5°` (since `I(a/b) ≠ 0`, v19 Theorem 7).

Scope: the singularity is stated as the non-existence of a continuation, holomorphic on a
`ρ`-neighbourhood of the closed sector and bounded by `C·e^{K|ξ|}` on the sector, of the germ
`Σ c_k ξᵏ/k!`; at `a = ½` the identity on `C_R(θ₀)` is `P·J(1/(2b)) = 𝒮_{θ₀}[B]` for
`θ₀ ∈ [−120°, −80°]` (v17's form) and `F(½; t) = 𝒮_{θ₀}[B]` for `θ₀ ∈ [−112°, −41°]`.
[formalises: v276 Theorem 308] -/
theorem n77_m9_thm308_whole :
    (n77_m9_T308F n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} (fun a ↦ a + 1) n77_m9_tgtJI
      (n77_m9_deg (-36)) (n77_m9_deg (-35)) ∧
    n77_m9_T308F n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-112)) (n77_m9_deg (-110)) ∧
    n77_m9_T308F n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-112)) (n77_m9_deg (-88)) ∧
    n77_m9_T308F n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ
      (n77_m9_deg (-72)) (n77_m9_deg (-42)) ∧
    n77_m9_T308F (n77_m9_blocksC ++ n77_m9_blocksE) {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2} (fun a ↦ a)
      n77_m9_tgtJ (n77_m9_deg (-112)) (n77_m9_deg (-41)) ∧
    (∃ R : ℝ, 0 < R ∧ ∀ a : ℝ, 10 / 100 ≤ a → a ≤ 11 / 100 →
      ∀ x : ℝ, 0 < x → 2 * π * x < R * Real.cos (n77_m9_deg (-71) / 2 + π / 2) →
      2 * π * x < R * Real.cos (n77_m9_deg (-111) + π / 2) →
      ∀ ρ : ℝ, 0 < ρ → ∀ BA BB : ℂ → ℂ,
      DifferentiableOn ℂ BA
        {ξ : ℂ | cexp (-((n77_m9_deg (-71) / 2 : ℝ) * I)) * ξ ∈ borelStrip ρ} →
      DifferentiableOn ℂ BB {ξ : ℂ | cexp (-((n77_m9_deg (-111) : ℝ) * I)) * ξ ∈ borelStrip ρ} →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (BA ξ)) →
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (BB ξ)) →
      borelSum (n77_m9_deg (-111)) BB (n62_s_t x) -
          borelSum (n77_m9_deg (-71) / 2) BA (n62_s_t x) =
        I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a : ℂ) / z9_b x))) ∧
    (∃ ρ R : ℝ, 0 < ρ ∧ 0 < R ∧ ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B (n77_m9_nb (Icc (n77_m9_deg (-120)) (n77_m9_deg (-41))) ρ) ∧
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * ((1 / 2 : ℝ) : ℂ))) *
      ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ ρ' : ℝ, 0 < ρ' → ρ' < ρ → ∃ C : ℝ, ∀ ξ ∈ n77_m9_nb (Icc (n77_m9_deg (-120))
      (n77_m9_deg (-41))) ρ', ‖B ξ‖ ≤ C * Real.exp (‖ξ‖ / R)) ∧
    (∀ θ ∈ Icc (n77_m9_deg (-120)) (n77_m9_deg (-80)), ∀ x : ℂ,
      cexp (-(θ * I)) * n62_s_t x ∈ borelDisc R →
      n33_P x * n29_FJ (π / 18) x (1 / (2 * z9_b x)) = borelSum θ B (n62_s_t x)) ∧
    (∀ θ ∈ Icc (n77_m9_deg (-112)) (n77_m9_deg (-41)), ∀ t : ℂ,
      cexp (-(θ * I)) * t ∈ borelDisc R →
      n77_m9_Fp (n77_m9_blocksC ++ n77_m9_blocksE) (1 / 2) (I * t / (2 * π)) = borelSum θ B t) ∧
    (∀ θ ∈ Icc (n77_m9_deg (-120)) (n77_m9_deg (-41)), ∀ x : ℝ, 0 < x →
      2 * π * x < R * Real.cos (θ + π / 2) →
      n77_m9_tgtJ (1 / 2) x = borelSum θ B (n62_s_t x))) ∧
    (∀ a : ℝ, 10 / 100 ≤ a → a ≤ 11 / 100 →
      ¬ ∃ (Bh : ℂ → ℂ) (ρ C K : ℝ), 0 < ρ ∧
      DifferentiableOn ℂ Bh {ξ : ℂ | ∃ θ ∈ Icc (n77_m9_deg (-111)) (n77_m9_deg (-71) / 2),
        cexp (-(θ * I)) * ξ ∈ borelStrip ρ} ∧
      (∀ θ ∈ Icc (n77_m9_deg (-111)) (n77_m9_deg (-71) / 2), ∀ r : ℝ, 0 ≤ r →
        ‖Bh (r * cexp (θ * I))‖ ≤ C * Real.exp (K * r)) ∧
      (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (Bh ξ))) :=
  ⟨n77_m9_thm308F, n77_m9_thm308_half, fun _ h1 h2 ↦ n77_m9_thm308_sing h1 h2⟩

end MockTheta.N77
