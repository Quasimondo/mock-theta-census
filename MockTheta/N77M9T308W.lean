module

public import MockTheta.N77M9T307W
public import MockTheta.N77M9T308
public import QSeries.Borel.SokalSector
import Mathlib.Tactic

/-!
# v276 Theorem 308 on blocks with `|α| ≤ 84°`: Borel summability and the Stokes jump

Notation of `MockTheta.N77M9T307C`; `C_R(θ₀) = {t : Re(e^{iθ₀}/t) > 1/R}` is
`{t | e^{−iθ₀}t ∈ borelDisc R}` (`QSeries.Borel.borelDisc`), `𝒮_θ = QSeries.Borel.borelSum θ`.
The Nevanlinna–Sokal theorem is the formalised `QSeries.Borel.nevanlinna_sokal_sector`.

* `n77_m9_thm308_sumW`: parts (1) and (2): if `f` (the function `F(a; ·)` of `t`) is holomorphic on
  `C_R(θ)` for `θ ∈ Θ` and on `C_R(θ)` equals block integrals `e^{t/8}∫_Γ H_a` (or `H̃_a`) whose
  integrands obey the bound of Lemma P377 (3), then the Borel transform `B` of `Σ c_k(z)tᵏ`
  continues to the strips around the rays `θ ∈ Θ`, is exponentially bounded there, and
  `f = 𝒮_θ[B]` on `C_R(θ)`;
* `n77_m9_real_disc`: `C_R(θ₀)` contains `t = −2πix` for real `0 < 2πx < R·cos(θ₀ + 90°)`;
* `n77_m9_thm308` (tagged): (1), (2) and the jump identity of (3).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N43 MockTheta.N62

/-- **v276 Theorem 308 (1), (2)** for one patch: Gevrey asymptotics from Theorem 307 (3) and the
Nevanlinna–Sokal theorem. -/
theorem n77_m9_thm308_sumW {C κ : ℝ} (hκ : 0 < κ) :
    ∃ A σ R₀ : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R₀ ∧ ∀ (a : ℝ) (G : ℂ → ℂ → ℂ),
      (G = (fun x s ↦ n77_m9_H x a s) ∨ G = (fun x s ↦ n77_m9_Ht x a s)) →
      ∀ R : ℝ, 0 < R → R ≤ R₀ → ∀ (Θ : Set ℝ) (θ₀ : ℝ), θ₀ ∈ Θ → ∀ f : ℂ → ℂ,
      (∀ θ ∈ Θ, DifferentiableOn ℂ f {t : ℂ | cexp (-(θ * I)) * t ∈ borelDisc R}) →
      (∀ θ ∈ Θ, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R → ∃ (x : ℂ) (δ : ℝ),
        n62_s_t x = t ∧ x ∈ slitPlane ∧ ‖x‖ ≤ 1 / 4 ∧ 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
        1 / 10 ≤ Real.cos (arg x / 2 - δ) ∧
        (∀ r : ℝ, ‖G x (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) ∧
        f t = cexp (n62_s_t x / 8) * ∫ r : ℝ, G x (r * n62_s_eg x δ) * n62_s_eg x δ) →
      ∃ B : ℂ → ℂ,
        DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
        (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
          (k ! : ℂ)) (B ξ)) ∧
        (∀ σ' > σ, ∀ θ ∈ Θ, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
          ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
        (∀ θ ∈ Θ, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R → f t = borelSum θ B t) := by
  obtain ⟨A, σ, t₀, hA, hσ, ht₀, h307⟩ := n77_m9_thm307_threeW (C := C) hκ
  refine ⟨A, σ, t₀, hA, hσ, ht₀, fun a G hG R hR hR₀ Θ θ₀ hθ₀ f hf hblk ↦ ?_⟩
  refine nevanlinna_sokal_sector hθ₀ hσ hR hf (fun θ hθ N t ht ↦ ?_)
  obtain ⟨x, δ, rfl, hx, hx4, hδ, hδ', hα, hH, hft⟩ := hblk θ hθ t ht
  have htn : ‖n62_s_t x‖ ≤ t₀ := by
    have := n77_m9_norm_lt_of_disc hR ht
    rw [n77_m9_norm_rot] at this; linarith
  have h := h307 a x δ hx hx4 hδ hδ' hα htn N
  rw [hft]
  rcases hG with rfl | rfl
  · refine (h.1 hH).trans (le_of_eq ?_); rw [mul_pow]; ring
  · refine (h.2 hH).trans (le_of_eq ?_); rw [mul_pow]; ring

/-- **v276 Theorem 308** (parts (1), (2) and the jump identity of (3)), on patches given by
Lemma P377 (3):

(1), (2) there are `A, σ, R₀ > 0` (depending only on `C_U` and `κ`) such that whenever
`F(a; ·)` is holomorphic on the discs `C_R(θ)`, `θ ∈ Θ`, `R ≤ R₀`, and equals there block
integrals `e^{t/8}∫_Γ H_a` (or `H̃_a`) whose integrands obey `|·| ≤ C_U·e^{−κ|s|}`, the Borel
transform `B` of `Σ c_k(z)tᵏ` is holomorphic on the strips of width `1/σ` around the rays
`θ ∈ Θ`, `|B(ξ)| ≤ C·e^{|ξ|/R}` on the strips of width `1/σ′`, `σ′ > σ`, and `F = 𝒮_θ[B]` on
`C_R(θ)`; `C_R(θ₀)` contains `t = −2πix` for real `0 < 2πx < R·cos(θ₀ + 90°)`;
(3) if `F_A = iPe^{−πia}(J − I)` and `F_B = iPe^{−πia}J` at `t`, and `F_A = 𝒮_{θ_A}[B]`,
`F_B = 𝒮_{θ_B}[B]` there, then `𝒮_{θ_B}[B](t) − 𝒮_{θ_A}[B](t) = iPe^{−πia}I(a/b)`.

Scope: the hypotheses on `F(a; ·)` (holomorphy on the patch sector, the block integrals, the
integrand bound, the identification with `iPe^{−πia}J` resp. `iPe^{−πia}(J − I)`) are Lemma P377
(3), which is not formalised; the blocks must have `cos α ≥ 1/10` (all patch blocks have
`|α| ≤ 84°`); the explicit
direction intervals of the four patches are not derived; the
statement that `B` has a singularity in `−111° < arg ξ < −35.5°` is not formalised.
[formalises: v276 Theorem 308 (1, 2 and the jump of 3 on all blocks, given Lemma P377)] -/
theorem n77_m9_thm308W {C κ : ℝ} (hκ : 0 < κ) :
    (∃ A σ R₀ : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R₀ ∧ ∀ (a : ℝ) (G : ℂ → ℂ → ℂ),
      (G = (fun x s ↦ n77_m9_H x a s) ∨ G = (fun x s ↦ n77_m9_Ht x a s)) →
      ∀ R : ℝ, 0 < R → R ≤ R₀ → ∀ (Θ : Set ℝ) (θ₀ : ℝ), θ₀ ∈ Θ → ∀ f : ℂ → ℂ,
      (∀ θ ∈ Θ, DifferentiableOn ℂ f {t : ℂ | cexp (-(θ * I)) * t ∈ borelDisc R}) →
      (∀ θ ∈ Θ, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R → ∃ (x : ℂ) (δ : ℝ),
        n62_s_t x = t ∧ x ∈ slitPlane ∧ ‖x‖ ≤ 1 / 4 ∧ 0 < δ ∧ δ < π / 2 - |arg x / 2| ∧
        1 / 10 ≤ Real.cos (arg x / 2 - δ) ∧
        (∀ r : ℝ, ‖G x (r * n62_s_eg x δ)‖ ≤ C * Real.exp (-(κ * |r|))) ∧
        f t = cexp (n62_s_t x / 8) * ∫ r : ℝ, G x (r * n62_s_eg x δ) * n62_s_eg x δ) →
      ∃ B : ℂ → ℂ,
        DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Θ, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
        (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
          (k ! : ℂ)) (B ξ)) ∧
        (∀ σ' > σ, ∀ θ ∈ Θ, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
          ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
        (∀ θ ∈ Θ, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R → f t = borelSum θ B t)) ∧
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
  refine ⟨n77_m9_thm308_sumW hκ, fun R θ₀ x hR hx h ↦ n77_m9_real_disc hR hx h,
    fun a θA θB δ x BA BB fA fB hA hB hSA hSB ↦ ?_⟩
  rw [← hSA, ← hSB, hA, hB]; ring

end MockTheta.N77
