module

public import MockTheta.N65ALemmaP25
public import QSeries.Modular.WeberEllipticZero
public import QSeries.Modular.ThetaResidue
public import QSeries.Modular.ThetaGauss
import Mathlib.Tactic

/-!
# v67 Lemma P26: the homogeneous solution `s^h`

`s^h(R) = φ(R)·[(R; R²)⁸_∞ − 16R·(−R²; R²)⁸_∞]/(−R; R²)⁴_∞` (`n65a_sh`, as a function of `u`,
`R = e^{πiu}`) equals `R^{1/6}·θ₃·(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴`, satisfies `s^h(R) = ρ₊·s^h(P)`, and vanishes in
the upper half-plane exactly on `Γ_θ·i`, to first order (`n65a_lemmaP26`).
-/

@[expose] public section

open Complex QSeries.Modular
open scoped Real UpperHalfPlane

noncomputable section

namespace MockTheta.N65

/-- `s^h = φ(R)·[(R; R²)⁸_∞ − 16R(−R²; R²)⁸_∞]/(−R; R²)⁴_∞`, `R = e^{πiu}`, `φ(R) = θ₃(u)`. -/
def n65a_sh (u : ℂ) : ℂ :=
  jacobiTheta u * (qPochhammerInf (cexp (π * I * u)) (cexp (π * I * u) ^ 2) ^ 8 -
      16 * cexp (π * I * u) * qPochhammerInf (-cexp (π * I * u) ^ 2) (cexp (π * I * u) ^ 2) ^ 8) /
    qPochhammerInf (-cexp (π * I * u)) (cexp (π * I * u) ^ 2) ^ 4

/-- `ρ₊ = −(−iu)^{−1/2}·(R/P)^{1/6}`, with `(R/P)^{1/6} = e^{πiu/6}/e^{−πi/(6u)}`. -/
def n65a_rhoPlus (u : ℂ) : ℂ :=
  -((-I * u) ^ (-(1 / 2) : ℂ)) * (cexp (π * I * u / 6) / cexp (-(π * I / (6 * u))))

/-- `s^h = R^{1/6}·θ₃·(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴`. -/
theorem n65a_sh_eq_weber (u : ℂ) :
    n65a_sh u = cexp (π * I * u / 6) *
      (jacobiTheta u * (weberF1 u ^ 8 - weberF2 u ^ 8) / weberF u ^ 4) := by
  have hR : cexp (π * I * u) = qOf (u / 2) := (n65a_qOf_half u).symm
  have hR2 : cexp (π * I * u) ^ 2 = qOf u := by rw [hR, qOf_half_sq]
  rw [n65a_sh, hR2, hR, weberF, weberF1, weberF2]
  generalize qPochhammerInf (qOf (u / 2)) (qOf u) = A
  generalize qPochhammerInf (-qOf u) (qOf u) = B
  generalize hC : qPochhammerInf (-qOf (u / 2)) (qOf u) = C
  have h1 : cexp (π * I * u / 6) * qOf (-u / 48) ^ 4 = 1 := by
    rw [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]
    congr 1; push_cast; ring
  have h2 : cexp (π * I * u / 6) * qOf (u / 24) ^ 8 = qOf (u / 2) * qOf (-u / 48) ^ 4 := by
    simp only [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hs : ((√2 : ℝ) : ℂ) ^ 8 = 16 := by
    rw [show ((√2 : ℝ) : ℂ) ^ 8 = (((√2 : ℝ) : ℂ) ^ 2) ^ 4 by ring, sqrt_two_sq]; norm_num
  have ha : qOf (-u / 48) ≠ 0 := qOf_ne_zero _
  rw [mul_pow, mul_pow, mul_pow, mul_pow, hs]
  generalize qOf (-u / 48) = a at h1 h2 ha ⊢
  generalize qOf (u / 24) = b at h1 h2 ⊢
  generalize qOf (u / 2) = R at h1 h2 ⊢
  generalize cexp (π * I * u / 6) = c at h1 h2 ⊢
  generalize jacobiTheta u = θ
  by_cases hC0 : C = 0
  · simp [hC0]
  field_simp
  linear_combination (-(θ * A ^ 8 * a ^ 4)) * h1 + (16 * θ * B ^ 8) * h2

/-- `Ŝ₀ = θ₃(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴` satisfies `Ŝ₀(−1/u) = −(−iu)^{1/2}Ŝ₀(u)`. -/
lemma n65a_S0_neg_inv {u : ℂ} (hu : 0 < u.im) :
    jacobiTheta (-1 / u) * (weberF1 (-1 / u) ^ 8 - weberF2 (-1 / u) ^ 8) / weberF (-1 / u) ^ 4 =
      -((-I * u) ^ (1 / 2 : ℂ)) *
        (jacobiTheta u * (weberF1 u ^ 8 - weberF2 u ^ 8) / weberF u ^ 4) := by
  rw [jacobiTheta_neg_inv hu, weberF1_neg_inv hu, weberF2_neg_inv hu, weberF_neg_inv hu]
  ring

/-- **Lemma P26** of v67. For `Im u > 0`, `R = e^{πiu}`:
(a) `s^h = R^{1/6}·θ₃·(𝔣₁⁸ − 𝔣₂⁸)/𝔣⁴`;
(b) `s^h(R) = ρ₊·s^h(P)`, i.e. `s^h(u) = ρ₊(u)·s^h(−1/u)`;
(c) `s^h(u) = 0` iff `u ∈ Γ_θ·i`;
(d) at these zeros `(s^h)'(u) ≠ 0` (first order).

Scope: `s^h` is `n65a_sh`, a function of `u`; `R^{1/6} = e^{πiu/6}`, `(R/P)^{1/6}` is
`e^{πiu/6}/e^{−πi/(6u)}`, `(−iu)^{−1/2}` the principal value; `Γ_θ = ⟨S, T²⟩` (`thetaGroup`).
Nothing of the lemma is left out.
[formalises: v67 Lemma P26] -/
theorem n65a_lemmaP26 :
    (∀ u : ℂ, n65a_sh u = cexp (π * I * u / 6) *
      (jacobiTheta u * (weberF1 u ^ 8 - weberF2 u ^ 8) / weberF u ^ 4)) ∧
    (∀ u : ℂ, 0 < u.im → n65a_sh u = n65a_rhoPlus u * n65a_sh (-1 / u)) ∧
    (∀ u : ℍ, n65a_sh u = 0 ↔ ∃ γ ∈ thetaGroup, γ • UpperHalfPlane.I = u) ∧
    (∀ u : ℍ, n65a_sh u = 0 → deriv n65a_sh u ≠ 0) := by
  have hP0 : ∀ u : ℂ, 0 < u.im →
      cexp (π * I * u / 6) * jacobiTheta u / weberF u ^ 4 ≠ 0 := fun u hu ↦
    div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (jacobiTheta_ne_zero ⟨u, hu⟩))
      (pow_ne_zero _ (weberF_ne_zero hu))
  have hsplit : ∀ u : ℂ, n65a_sh u = cexp (π * I * u / 6) * jacobiTheta u / weberF u ^ 4 *
      (weberF1 u ^ 8 - weberF2 u ^ 8) := fun u ↦ by rw [n65a_sh_eq_weber]; ring
  refine ⟨n65a_sh_eq_weber, fun u hu ↦ ?_, fun u ↦ ?_, fun u hu ↦ ?_⟩
  · have hu' : (-I * u) ≠ 0 := mul_ne_zero (neg_ne_zero.2 I_ne_zero) (fun h ↦ by
      rw [h, Complex.zero_im] at hu; exact lt_irrefl _ hu)
    have hs : (-I * u) ^ (1 / 2 : ℂ) ≠ 0 := by
      rw [Ne, cpow_eq_zero_iff]; tauto
    rw [n65a_sh_eq_weber u, n65a_sh_eq_weber (-1 / u), n65a_S0_neg_inv hu, n65a_rhoPlus,
      cpow_neg]
    have he : cexp (π * I * (-1 / u) / 6) = cexp (-(π * I / (6 * u))) := by
      congr 1; field_simp
    rw [he]
    have hE := Complex.exp_ne_zero (-(π * I / (6 * u)))
    have hs' : (-(I * u)) ^ (1 / 2 : ℂ) ≠ 0 := by rwa [neg_mul] at hs
    field_simp
  · rw [hsplit, mul_eq_zero, or_iff_right (hP0 u u.2)]
    exact weberF1_sub_weberF2_eq_zero_iff u
  · have hY : weberF1 u ^ 8 - weberF2 u ^ 8 = 0 := by
      rw [hsplit] at hu; exact (mul_eq_zero.1 hu).resolve_left (hP0 u u.2)
    have hYd := deriv_weberF1_sub_weberF2_ne_zero hY
    have hPd : DifferentiableAt ℂ
        (fun u : ℂ ↦ cexp (π * I * u / 6) * jacobiTheta u / weberF u ^ 4) u :=
      ((by fun_prop : DifferentiableAt ℂ (fun u : ℂ ↦ cexp (π * I * u / 6)) u).mul
        (differentiableAt_jacobiTheta u.2)).div ((differentiableAt_weberF u.2).pow 4)
        (pow_ne_zero _ (weberF_ne_zero u.2))
    have hYdf : DifferentiableAt ℂ (fun u : ℂ ↦ weberF1 u ^ 8 - weberF2 u ^ 8) u :=
      ((differentiableAt_weberF1 u.2).pow 8).sub ((differentiableAt_weberF2 u.2).pow 8)
    have hfun : n65a_sh = fun u : ℂ ↦ (cexp (π * I * u / 6) * jacobiTheta u / weberF u ^ 4) *
        (weberF1 u ^ 8 - weberF2 u ^ 8) := funext hsplit
    rw [hfun, deriv_fun_mul hPd hYdf]
    simp only [hY, mul_zero, zero_add]
    exact mul_ne_zero (hP0 u u.2) hYd

end MockTheta.N65
