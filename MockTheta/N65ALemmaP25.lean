module

public import QSeries.Modular.WeberHauptmodul
import Mathlib.Tactic

/-!
# v67 Lemma P25: `X = 𝔣²⁴` is a Hauptmodul for the theta group

`X = 𝔣²⁴` is invariant under `Γ_θ = ⟨u ↦ u + 2, u ↦ −1/u⟩`, its fibres in the upper half-plane
are exactly the `Γ_θ`-orbits, it takes every value in `ℂ ∖ {0}`, it has a simple pole at the
cusp `∞` (local parameter `R = e^{πiu}`) and a simple zero at the cusp `1` (local parameter
`e^{2πiw}`, `u = 1 − 1/w`), and `X(i) = 64`. Every holomorphic `Γ_θ`-invariant `F` is `E ∘ Z`,
`Z = 1/X`, with `E` holomorphic on `ℂ ∖ {0}`, and `E` is entire if `F` is a power series in `R`
near the cusp `∞` (`n65a_lemmaP25`). The work is in `QSeries.Modular.WeberHauptmodul`.
-/

@[expose] public section

open Complex QSeries.Modular
open scoped Real UpperHalfPlane

noncomputable section

namespace MockTheta.N65

lemma n65a_qOf_half (u : ℂ) : qOf (u / 2) = cexp (π * I * u) := by
  rw [qOf]; congr 1; ring

/-- `𝔣₂(w)²⁴ = 2¹²·e^{2πiw}·(−q_w; q_w)²⁴_∞`, `q_w = e^{2πiw}`. -/
lemma n65a_weberF2_pow (w : ℂ) :
    weberF2 w ^ 24 = 2 ^ 12 * qOf w * qPochhammerInf (-qOf w) (qOf w) ^ 24 := by
  rw [weberF2, mul_pow, mul_pow, qOf_pow]
  have hs : ((√2 : ℝ) : ℂ) ^ 24 = 2 ^ 12 := by
    rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, sqrt_two_sq]
  rw [hs, show ((24 : ℕ) : ℂ) * (w / 24) = w by push_cast; ring]

/-- **Lemma P25** of v67. Let `X = 𝔣²⁴` and `Z = 1/X` (`weberZ`), `R = e^{πiu}`, and
`Γ_θ = ⟨S, T²⟩ ⊆ SL(2, ℤ)` (`thetaGroup`). Then
(a) `X(γu) = X(u)` for `γ ∈ Γ_θ`;
(b) `X(u) = X(v)` iff `v ∈ Γ_θ·u`, and `X` takes exactly the values `c ≠ 0` on the upper
  half-plane; at the cusp `∞`, `Z = R/(−R; R²)²⁴_∞` is a holomorphic function of `R` with
  `Z = R + O(R²)` (a simple pole of `X`, `X = ∞` there); at the cusp `1`,
  `X(1 − 1/w) = −2¹²·e^{2πiw}·(−e^{2πiw}; e^{2πiw})²⁴_∞` (a simple zero, `X = 0` there);
  so `X` maps the compactified quotient bijectively onto the sphere;
(c) `X(i) = 64`;
(d) every holomorphic `F` on the upper half-plane with `F(u + 2) = F(u)` and `F(−1/u) = F(u)`
  is `E(Z)` with `E` holomorphic on `ℂ ∖ {0}`, and `E` is entire if `F(u) = f(R)` for large
  `Im u` with `f` holomorphic near `R = 0`.

Scope: the compact Riemann surface `𝔛` is not constructed; the bijection of `𝔛` onto the sphere
is stated as (b): fibres of `X` on the half-plane are the `Γ_θ`-orbits, the image is
`ℂ ∖ {0}`, and the two cusps are a simple pole and a simple zero in their local parameters.
`Γ_θ`-invariance of `F` is assumed in the form of the two generators. The proof does not use the
fundamental domain or the valence formula of (Γ) as quoted: it uses the reduction to
`|Re u| ≤ 1`, `|u| ≥ 1`, properness, the open mapping theorem and the countability of the
critical values (`QSeries.Modular.fiber_eq_orbit_of_proper`).
[formalises: v67 Lemma P25] -/
theorem n65a_lemmaP25 :
    -- (a) invariance
    (∀ γ ∈ thetaGroup, ∀ u : ℍ, weberF ((γ • u : ℍ) : ℂ) ^ 24 = weberF u ^ 24) ∧
    -- (b) fibres are orbits; the image is `ℂ ∖ {0}`; the two cusps
    (∀ u v : ℍ, weberF u ^ 24 = weberF v ^ 24 ↔ ∃ γ ∈ thetaGroup, γ • u = v) ∧
    (∀ c : ℂ, (∃ u : ℍ, weberF u ^ 24 = c) ↔ c ≠ 0) ∧
    (∀ u : ℂ, weberZ u = weberZR (cexp (π * I * u))) ∧
    (∀ r : ℂ, ‖r‖ < 1 → DifferentiableAt ℂ weberZR r) ∧ weberZR 0 = 0 ∧
    HasDerivAt weberZR 1 0 ∧
    (∀ w : ℂ, 0 < w.im → weberF (1 - 1 / w) ^ 24 =
      -(2 ^ 12 * qOf w * qPochhammerInf (-qOf w) (qOf w) ^ 24)) ∧
    -- (c) the value at `i`
    weberF I ^ 24 = 64 ∧
    -- (d) invariant functions are functions of `Z`
    (∀ F : ℂ → ℂ, DifferentiableOn ℂ F {u : ℂ | 0 < u.im} →
      (∀ u : ℂ, 0 < u.im → F (u + 2) = F u) → (∀ u : ℂ, 0 < u.im → F (-1 / u) = F u) →
      (∃ E : ℂ → ℂ, DifferentiableOn ℂ E {0}ᶜ ∧ ∀ u : ℂ, 0 < u.im → F u = E (weberZ u)) ∧
      ∀ (f : ℂ → ℂ) (ρ T : ℝ), 0 < ρ → DifferentiableOn ℂ f (Metric.ball 0 ρ) →
        (∀ u : ℂ, T < u.im → F u = f (cexp (π * I * u))) →
        ∃ E : ℂ → ℂ, Differentiable ℂ E ∧ ∀ u : ℂ, 0 < u.im → F u = E (weberZ u)) := by
  have hZX : ∀ u v : ℂ, 0 < u.im → 0 < v.im →
      (weberF u ^ 24 = weberF v ^ 24 ↔ weberZ u = weberZ v) := fun u v hu hv ↦ by
    rw [weberZ, weberZ]; exact inv_inj.symm
  refine ⟨fun γ hγ u ↦ ?_, fun u v ↦ ?_, fun c ↦ ?_, fun u ↦ ?_, fun r hr ↦
    differentiableAt_weberZR hr, by simp [weberZR], hasDerivAt_weberZR_zero,
    fun w hw ↦ by rw [weberF_cusp_one_pow hw, n65a_weberF2_pow], weberF_I_pow,
    fun F hF h2 hS ↦ ⟨exists_comp_weberZ hF h2 hS,
      fun f ρ T hρ hf hFf ↦ exists_entire_comp_weberZ hF h2 hS hρ hf hFf⟩⟩
  · have := weberZ_smul_thetaGroup γ hγ u
    rwa [weberZ, weberZ, inv_inj] at this
  · rw [hZX _ _ u.2 v.2]; exact weberZ_fiber u v
  · constructor
    · rintro ⟨u, rfl⟩; exact pow_ne_zero _ (weberF_ne_zero u.2)
    · intro hc
      obtain ⟨u, hu⟩ := weberZ_surjective (inv_ne_zero hc)
      refine ⟨u, ?_⟩
      rw [weberZ] at hu
      exact inv_injective (hu.trans (inv_inv _).symm ▸ hu)
  · rw [weberZ_eq_weberZR, n65a_qOf_half]

end MockTheta.N65
