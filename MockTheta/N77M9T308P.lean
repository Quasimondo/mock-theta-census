module

public import MockTheta.N77M9T307P
public import MockTheta.N77M9T308W
import Mathlib.Tactic

/-!
# v276 Theorem 308 on the patches, without the integrand hypothesis

`MockTheta.N77M9T308W` assumed the integrand bound of Lemma P377 (3); here it comes from
`MockTheta.N77M9P377c`, through Theorem 307 (3) on the patches (`MockTheta.N77M9T307P`). What
remains assumed is the analytic part of Lemma P377 (3): `F(a; ·)` is holomorphic on the discs
`C_R(θ)` and equals there a block integral.
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N62

/-- The conclusion of Theorem 308 (1), (2) on the blocks `P` for `a ∈ S` and the integrand
`G a`. -/
def n77_m9_T308 (G : ℝ → ℂ → ℂ → ℂ) (P : List (ℤ × ℤ × ℤ)) (S : Set ℝ) : Prop :=
  ∃ A σ R₀ : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R₀ ∧ ∀ a ∈ S, ∀ R : ℝ, 0 < R → R ≤ R₀ →
    ∀ (Θ : Set ℝ) (θ₀ : ℝ), θ₀ ∈ Θ → ∀ f : ℂ → ℂ,
    (∀ θ ∈ Θ, DifferentiableOn ℂ f {t : ℂ | cexp (-(θ * I)) * t ∈ borelDisc R}) →
    (∀ θ ∈ Θ, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R → ∃ (x : ℂ) (g lo hi : ℤ),
      (g, lo, hi) ∈ P ∧ x ≠ 0 ∧ n62_s_t x = t ∧ n77_m9_deg lo ≤ arg x - n77_m9_deg g ∧
      arg x - n77_m9_deg g ≤ n77_m9_deg hi ∧
      f t = cexp (n62_s_t x / 8) * ∫ r : ℝ, G a x (r * n62_s_eg x (n77_m9_deg g - arg x / 2)) *
        n62_s_eg x (n77_m9_deg g - arg x / 2)) →
    ∃ B : ℂ → ℂ,
      DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
      (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
        (k ! : ℂ)) (B ξ)) ∧
      (∀ σ' > σ, ∀ θ ∈ Θ, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
        ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
      (∀ θ ∈ Θ, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R → f t = borelSum θ B t)

/-- Theorem 307 (3) on blocks gives Theorem 308 (1), (2) there (Nevanlinna–Sokal). -/
theorem n77_m9_T308_of {G : ℝ → ℂ → ℂ → ℂ} {P : List (ℤ × ℤ × ℤ)} {S : Set ℝ}
    (h : n77_m9_T307 G P S) : n77_m9_T308 G P S := by
  obtain ⟨A, σ, t₀, hA, hσ, ht₀, h307⟩ := h
  refine ⟨A, σ, t₀, hA, hσ, ht₀, fun a ha R hR hR₀ Θ θ₀ hθ₀ f hf hblk ↦ ?_⟩
  refine nevanlinna_sokal_sector hθ₀ hσ hR hf (fun θ hθ N t ht ↦ ?_)
  obtain ⟨x, g, lo, hi, hb, hx, rfl, h1, h2, hft⟩ := hblk θ hθ t ht
  have htn : ‖n62_s_t x‖ ≤ t₀ := by
    have := n77_m9_norm_lt_of_disc hR ht
    rw [n77_m9_norm_rot] at this; linarith
  rw [hft]
  refine (h307 a ha g lo hi hb x hx htn h1 h2 N).trans (le_of_eq ?_)
  rw [mul_pow]; ring

/-- **v276 Theorem 308** (parts (1), (2) and the jump identity of (3)) on the patches of Lemma
P377 (3):

(1), (2) on each patch (A: `0 < a ≤ 0.11`, `H̃_a`; B, C, D and C5-5 at `a = ½`: `H_a`) there are
`A, σ, R₀ > 0` such that whenever `F(a; ·)` is holomorphic on the discs `C_R(θ)`, `θ ∈ Θ`,
`R ≤ R₀`, and equals there block integrals `e^{t/8}∫_{Γ_γ} H_a` (`H̃_a`) of the patch, the Borel
transform `B` of `Σ c_k(z)tᵏ` is holomorphic on the strips of width `1/σ` around the rays
`θ ∈ Θ`, `|B(ξ)| ≤ C·e^{|ξ|/R}` on the strips of width `1/σ′`, `σ′ > σ`, and `F = 𝒮_θ[B]` on
`C_R(θ)`; `C_R(θ₀)` contains `t = −2πix` for real `0 < 2πx < R·cos(θ₀ + 90°)`;
(3) if `F_A = iPe^{−πia}(J − I)` and `F_B = iPe^{−πia}J` at `t`, and `F_A = 𝒮_{θ_A}[B]`,
`F_B = 𝒮_{θ_B}[B]` there, then `𝒮_{θ_B}[B](t) − 𝒮_{θ_A}[B](t) = iPe^{−πia}I(a/b)`.

Scope: the integrand bound is proved (`n77_m9_lemP377_three`); the holomorphy of `F(a; ·)` on the
discs and its agreement with the block integrals (the analytic part of Lemma P377 (3)) are
hypotheses; the explicit direction intervals of the patches are not derived; the singularity of
`B` in `−111° < arg ξ < −35.5°` is not formalised.
[formalises: v276 Theorem 308 (1, 2 and the jump of 3, given the analyticity in Lemma P377)] -/
theorem n77_m9_thm308P :
    (n77_m9_T308 (fun a x s ↦ n77_m9_Ht x a s) n77_m9_blocksA {a | 0 < a ∧ a ≤ 11 / 100} ∧
      n77_m9_T308 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksB {a | 10 / 100 ≤ a ∧ a ≤ 16 / 100} ∧
      n77_m9_T308 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksC {a | 15 / 100 ≤ a ∧ a ≤ 88 / 100} ∧
      n77_m9_T308 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksD {a | 85 / 100 ≤ a ∧ a ≤ 1} ∧
      n77_m9_T308 (fun a x s ↦ n77_m9_H x a s) n77_m9_blocksE {a | 1 / 2 ≤ a ∧ a ≤ 1 / 2}) ∧
    (∀ R θ₀ x : ℝ, 0 < R → 0 < x → 2 * π * x < R * Real.cos (θ₀ + π / 2) →
      cexp (-(θ₀ * I)) * n62_s_t x ∈ borelDisc R) ∧
    (∀ (a θA θB δ : ℝ) (x : ℂ) (BA BB : ℂ → ℂ) (fA fB : ℂ → ℂ),
      fA (n62_s_t x) = I * n33_P x * cexp (-(π * I * a)) *
        (n29_FJ δ x ((a : ℂ) / z9_b x) - n29_FI δ x ((a : ℂ) / z9_b x)) →
      fB (n62_s_t x) = I * n33_P x * cexp (-(π * I * a)) * n29_FJ δ x ((a : ℂ) / z9_b x) →
      fA (n62_s_t x) = borelSum θA BA (n62_s_t x) →
      fB (n62_s_t x) = borelSum θB BB (n62_s_t x) →
      borelSum θB BB (n62_s_t x) - borelSum θA BA (n62_s_t x) =
        I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a : ℂ) / z9_b x)) := by
  obtain ⟨hA, hB, hC, hD, hE⟩ := n77_m9_thm307_threeP
  refine ⟨⟨n77_m9_T308_of hA, n77_m9_T308_of hB, n77_m9_T308_of hC, n77_m9_T308_of hD,
    n77_m9_T308_of hE⟩, fun R θ₀ x hR hx h ↦ n77_m9_real_disc hR hx h,
    fun a θA θB δ x BA BB fA fB hA hB hSA hSB ↦ ?_⟩
  rw [← hSA, ← hSB, hA, hB]; ring

end MockTheta.N77
