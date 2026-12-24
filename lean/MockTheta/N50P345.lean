module

public import MockTheta.N46P344
public import MockTheta.N45Kernel
import Mathlib.Tactic

/-!
# v256 Lemma P345: `J(u) − I(u)` as one integral with the weight `σ`

Real `x > 0`, `b = √x`, `I(u) = n29_FI δ x u`, `J(u) = n29_FJ δ x u` along `L = e^{−iδ}ℝ`
(`0 < δ < π/2`), with `1/Φ_b = Ψ` (Faddeev's integral, `n29_Psi`). Subtracting the two
integrands, `1/(1 + e^{2πy/b}) − 1 = −σ(2πy/b)`, `σ(s) = e^s/(1 + e^s)` (`N45.n45_sigma`):
`J(u) − I(u) = −∫_L g_u(y)·σ(2πy/b) dy`. In `w = 2πby` the weight is `σ(Xw)`, `X = 1/x`.
-/

@[expose] public section

open Complex MeasureTheory Filter
open scoped Real

noncomputable section

namespace MockTheta.N50

open MockTheta.Z9 MockTheta.N29 MockTheta.N46

lemma n50_gI_integrable {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℝ) :
    Integrable fun r : ℝ ↦ n29_gI x (n29_c x) δ u r := by
  refine (n46_integrable hx hδ0 hδ u).congr (Eventually.of_forall fun r ↦ ?_)
  simp only [n46_f, n46_g, n29_gI, ofReal_zero, zero_mul, add_zero, mul_comm (r : ℂ)]

/-- [formalises: v256 Lemma P345 (the identity along L)]

`J(u) − I(u) = −∫_L g_u(y)·e^{2πy/b}/(1 + e^{2πy/b}) dy` at real `x > 0`.

Scope: `I = n29_FI δ x`, `J = n29_FJ δ x` along `y = r·e^{−iδ}`, any `0 < δ < π/2`; every real
`u` (the text: `u = a/b`, `0 < a < 1`); the weight is written `σ(2πy/b)`. Not formalised: the
rewriting in `w = 2πby` with `f(w) = (2πb)^{−1}e^{Q_a(w)/t − Λ(w)}` (a change of variables, with
`Ψ = e^{−Λ}`). -/
theorem n50_lemmaP345 {x δ : ℝ} (hx : 0 < x) (hδ0 : 0 < δ) (hδ : δ < π / 2) (u : ℝ) :
    n29_FJ δ x u - n29_FI δ x u = -∫ r : ℝ, n29_gI x (n29_c x) δ u r *
      N45.n45_sigma (2 * π * (r * cexp (-(δ * I))) / z9_b x) := by
  obtain ⟨K, hK, hev⟩ := n29_kernel_bound hx hδ0 hδ
  have hden := hev.self_of_nhds
  have hgi := n50_gI_integrable hx hδ0 hδ u
  have hne : ∀ r : ℝ, 1 + cexp (2 * π * (r * cexp (-(δ * I))) / z9_b x) ≠ 0 := fun r h ↦ by
    have := hden r; rw [h, norm_zero] at this; exact absurd this (not_le.2 (inv_pos.2 hK))
  have hkc : Continuous fun r : ℝ ↦ n29_ker x δ r := by
    unfold n29_ker; exact Continuous.inv₀ (by fun_prop) hne
  have hkb : ∀ r : ℝ, ‖n29_ker x δ r‖ ≤ K := fun r ↦ by
    rw [n29_ker, norm_inv]
    calc _ ≤ (K⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 hK) (hden r)
      _ = K := inv_inv K
  have hJi : Integrable fun r : ℝ ↦ n29_gI x (n29_c x) δ u r * n29_ker x δ r :=
    hgi.mul_bdd hkc.aestronglyMeasurable (Eventually.of_forall hkb)
  have hFJ : n29_FJ δ x u = ∫ r, n29_gI x (n29_c x) δ u r * n29_ker x δ r := by
    unfold n29_FJ; simp
  have hFI : n29_FI δ x u = ∫ r, n29_gI x (n29_c x) δ u r := by
    unfold n29_FI; simp
  rw [hFJ, hFI, ← integral_sub hJi hgi, ← integral_neg]
  refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
  simp only [n29_ker, N45.n45_sigma]
  have h := hne r
  set E := cexp (2 * π * (r * cexp (-(δ * I))) / z9_b x)
  set G := n29_gI x (n29_c x) δ u r
  rw [div_eq_mul_inv]
  have e1 : (1 + E)⁻¹ = 1 - E * (1 + E)⁻¹ := by field_simp; ring
  linear_combination G * e1

end MockTheta.N50
