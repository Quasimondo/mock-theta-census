module

public import MockTheta.N75DC42
public import MockTheta.N74AT156
import Mathlib.Tactic

/-!
# v177 Corollary 42: the analytic parts of (i), (ii) and (iii)

Part (ii) of Corollary 42 says that, with Theorem 156 of v165, Observation M39 of v159 (the
radial limit `f°(ζ)` at the roots of odd order) is proved for both kinds of sign-twist functions
of the census that are bounded there: two factors `1/(−q)` (Theorem 156, `N74.n74_a_M39`) and
`(−, +; (−q)_m, 1/(−q)_n)` with the 19 forms (Theorem 179 through part (i),
`N75.n75_d_cor42`). This file states (i), (ii) and (iii) together.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74 MockTheta.N75 MockTheta.K159

/-- **v177 Corollary 42, the analytic parts of (i), (ii) and (iii).** Let `ζ` be a primitive root
of unity of odd order `N`. (i) For the 19 census forms `(a, b, c)` and all `d`, `e` with `a + d`,
`c + e` even, the functions `(−, +; (−q)_m, 1/(−q)_n)` (`s₂ = ±1`) have the radial limit
`f(ζe^{−t}) → f°(ζ)`. (ii) Observation M39 for the sign-twist functions bounded at the roots of
odd order: for two factors `1/(−q)`, signs `±1` and every positive definite form, `f` is bounded
on the radius and `f(ρζ) → f°(ζ)` (Theorem 156); for `(−, +; (−q)_m, 1/(−q)_n)` and the 19 forms
it is (i). (iii) For the 19 forms the functions `(−, +; (−q)_m, (−q)_n)` satisfy
`f/E_β → Ω⁻(ζ)`, and `t·log|f| → k_c(v_c)/N²` where `Ω⁻(ζ) ≠ 0`.

Scope: as in `N75.n75_d_cor42` for (i), (iii) (`q = ζe^{−t}`, the forms `n75_d_forms`, the
functions `n75_d_f179`, `n75_d_f180`, `v_c` from `n75_d_vc_exists`) and as in `N74.n74_a_M39` for
the functions with two factors `1/(−q)` (`n74_a_ft`, `f° = kf_fcirc` of Lemma P155, the radius
`ρζ`, `ρ → 1−`; the census property "bounded" is replaced by "the form is positive definite").
Not formalised: the census counts (194, 300, the 1,115 cells), that the other 422 sign-twist
functions are unbounded at these roots (census data with Theorems 180, 188, 189), and the
identification of `k_c(v_c)/(4π²)` with the census exponent.
[formalises: v177 Corollary 42 (the analytic parts of i, ii and iii)] -/
theorem n77_hh_cor42 :
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
      Even (a + d) → Even (c + e) → ∀ s : ℂ, (s = 1 ∨ s = -1) →
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
        Tendsto (fun t ↦ n75_d_f179 ζ a b c d e s t) (𝓝[>] 0)
          (𝓝 (n75_d_fcirc179 N ζ a b c d e s))) ∧
    (∀ (N : ℕ) (ζ : ℂ), Odd N → IsPrimitiveRoot ζ N → ∀ s₁ s₂ : ℂ,
      (s₁ = 1 ∨ s₁ = -1) → (s₂ = 1 ∨ s₂ = -1) → ∀ a b c d e : ℤ, Even (a - d) → Even (c - e) →
      0 < a → b ^ 2 < a * c →
      (∃ ρ₀ B : ℝ, ρ₀ < 1 ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ → ρ < 1 →
        ‖∑' p, n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p‖ ≤ B) ∧
      Tendsto (fun ρ : ℝ ↦ ∑' p, n74_a_ft (ρ * ζ) s₁ s₂ a b c d e p) (𝓝[<] 1)
        (𝓝 (kf_fcirc N ζ s₁ s₂ a b c d e))) ∧
    (∀ a b c : ℤ, (a, b, c) ∈ n75_d_forms → ∀ d e : ℤ,
      Even (a + d) → Even (c + e) → ∃ vc : ℝ, 0 < vc ∧ c * vc = Real.log (1 + Real.exp (-vc)) ∧
      ∀ (N : ℕ) [NeZero N], Odd N → ∀ ζ : ℂ, IsPrimitiveRoot ζ N →
        Tendsto (fun t ↦ n75_d_f180 ζ a b c d e t / n75_d_Eb N ζ c e t) (𝓝[>] 0)
          (𝓝 (n75_d_Omega N ζ a b c d e vc)) ∧
        (n75_d_Omega N ζ a b c d e vc ≠ 0 →
          Tendsto (fun t ↦ t * Real.log ‖n75_d_f180 ζ a b c d e t‖) (𝓝[>] 0)
            (𝓝 (n75_d_k c vc / N ^ 2)))) :=
  ⟨n75_d_cor42.1, fun _ _ hN hζ _ _ hs₁ hs₂ _ _ _ _ _ had hce ha hdisc ↦
    n74_a_M39 hN hζ hs₁ hs₂ had hce ha hdisc, n75_d_cor42.2⟩

end MockTheta.N77
