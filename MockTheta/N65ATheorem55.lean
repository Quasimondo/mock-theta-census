module

public import MockTheta.N65ALemmaP26
public import QSeries.Modular.WeberPow
public import QSeries.Modular.EtaTransform
public import QSeries.Analytic.FactorThrough
import Mathlib.Tactic

/-!
# v68 Theorem 55 (a), (b): scalar laws on the theta group

For `λ ∈ ℝ`, `δ ∈ {0, 1}` (`σ = (−1)^δ`), `y_{λ,σ} = θ₃·χ₀^δ·𝔣^{−24λ}` (`n65a_y`), with
`χ₀ = (𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸` and the real power `𝔣^a` of `QSeries.Modular.weberFpow`.

* (a) `y_{λ,σ} = R^λ·g(R)` with `g = φ·χ₀^δ·(−R; R²)^{−24λ}_∞` holomorphic in the unit disc,
  `g(0) = 1`, and `y_{λ,σ}(τ) = σ(−iτ)^{−1/2}y_{λ,σ}(−1/τ)` (`n65a_theorem55_a`);
* (b) the functions `y = R^λ·ps(R)` with this law are exactly `E(Z)·y_{λ,σ}`, `E` entire
  (`n65a_theorem55_b`).
-/

@[expose] public section

open Complex QSeries.Modular Set Metric Filter Topology
open scoped Real UpperHalfPlane

noncomputable section

namespace MockTheta.N65

/-- `χ₀ = (𝔣₁⁸ − 𝔣₂⁸)/𝔣⁸`. -/
def n65a_chi0 (u : ℂ) : ℂ := (weberF1 u ^ 8 - weberF2 u ^ 8) / weberF u ^ 8

/-- `y_{λ,σ} = θ₃·χ₀^δ·𝔣^{−24λ}`, `σ = (−1)^δ`. -/
def n65a_y (l : ℝ) (δ : ℕ) (u : ℂ) : ℂ :=
  jacobiTheta u * n65a_chi0 u ^ δ * weberFpow (-24 * l) u

/-- `φ(R) = (R²; R²)_∞(−R; R²)²_∞` (Jacobi's triple product). -/
def n65a_phiR (r : ℂ) : ℂ := qPochhammerInf (r ^ 2) (r ^ 2) * qPochhammerInf (-r) (r ^ 2) ^ 2

/-- `χ₀(R) = [(R; R²)⁸_∞ − 16R(−R²; R²)⁸_∞]/(−R; R²)⁸_∞`. -/
def n65a_chi0R (r : ℂ) : ℂ :=
  (qPochhammerInf r (r ^ 2) ^ 8 - 16 * r * qPochhammerInf (-r ^ 2) (r ^ 2) ^ 8) /
    qPochhammerInf (-r) (r ^ 2) ^ 8

/-- `g(R) = R^{−λ}y_{λ,σ} = φ(R)·χ₀(R)^δ·(−R; R²)^{−24λ}_∞`. -/
def n65a_gR (l : ℝ) (δ : ℕ) (r : ℂ) : ℂ :=
  n65a_phiR r * n65a_chi0R r ^ δ * cexp (((-24 * l : ℝ) : ℂ) * weberLog r)

lemma n65a_qOf_eq_sq (u : ℂ) : qOf u = cexp (π * I * u) ^ 2 := by
  rw [← n65a_qOf_half, qOf_half_sq]

lemma n65a_jacobiTheta_eq {u : ℂ} (hu : 0 < u.im) :
    jacobiTheta u = n65a_phiR (cexp (π * I * u)) := by
  rw [jacobiTheta_eq_eta_mul_weberF_sq hu, eta_eq_qPochhammerInf hu, weberF_eq_weberP,
    n65a_phiR, weberP, n65a_qOf_eq_sq]
  have h : cexp (2 * π * I * u / 24) * cexp (-(π * I * u) / 24) ^ 2 = 1 := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  linear_combination (qPochhammerInf (cexp (π * I * u) ^ 2) (cexp (π * I * u) ^ 2) *
    qPochhammerInf (-cexp (π * I * u)) (cexp (π * I * u) ^ 2) ^ 2) * h

lemma n65a_chi0_eq (u : ℂ) : n65a_chi0 u = n65a_chi0R (cexp (π * I * u)) := by
  have hR : cexp (π * I * u) = qOf (u / 2) := (n65a_qOf_half u).symm
  have hR2 : cexp (π * I * u) ^ 2 = qOf u := by rw [hR, qOf_half_sq]
  rw [n65a_chi0, n65a_chi0R, hR2, hR, weberF, weberF1, weberF2]
  generalize qPochhammerInf (qOf (u / 2)) (qOf u) = A
  generalize qPochhammerInf (-qOf u) (qOf u) = B
  generalize qPochhammerInf (-qOf (u / 2)) (qOf u) = C
  have h2 : qOf (u / 24) ^ 8 = qOf (u / 2) * qOf (-u / 48) ^ 8 := by
    simp only [qOf, ← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hs : ((√2 : ℝ) : ℂ) ^ 8 = 16 := by
    rw [show ((√2 : ℝ) : ℂ) ^ 8 = (((√2 : ℝ) : ℂ) ^ 2) ^ 4 by ring, sqrt_two_sq]; norm_num
  have ha : qOf (-u / 48) ≠ 0 := qOf_ne_zero _
  rw [mul_pow, mul_pow, mul_pow, mul_pow, hs, h2]
  generalize qOf (-u / 48) = a at ha ⊢
  by_cases hC0 : C = 0
  · simp [hC0]
  field_simp

lemma n65a_weberFpow_eq (l : ℝ) (u : ℂ) : weberFpow (-24 * l) u =
    cexp (π * I * l * u) * cexp (((-24 * l : ℝ) : ℂ) * weberLog (cexp (π * I * u))) := by
  rw [weberFpow]; congr 2; push_cast; ring

/-- `y_{λ,σ}(u) = R^λ·g(R)`. -/
theorem n65a_y_eq (l : ℝ) (δ : ℕ) {u : ℂ} (hu : 0 < u.im) :
    n65a_y l δ u = cexp (π * I * l * u) * n65a_gR l δ (cexp (π * I * u)) := by
  rw [n65a_y, n65a_jacobiTheta_eq hu, n65a_chi0_eq, n65a_weberFpow_eq, n65a_gR]; ring

lemma n65a_differentiableAt_poch {a q : ℂ → ℂ} {r : ℂ} (ha : DifferentiableAt ℂ a r)
    (hq : DifferentiableAt ℂ q r) (hq1 : ‖q r‖ < 1) :
    DifferentiableAt ℂ (fun r ↦ qPochhammerInf (a r) (q r)) r :=
  (QSeries.Analytic.differentiableAt_qPochhammerInf_prod hq1).comp (f := fun r ↦ (a r, q r)) r
    (ha.prodMk hq)

lemma n65a_norm_sq_lt {r : ℂ} (hr : r ∈ ball (0 : ℂ) 1) : ‖r ^ 2‖ < 1 := by
  rw [mem_ball_zero_iff] at hr; rw [norm_pow]; nlinarith [norm_nonneg r]

/-- `g` is holomorphic in the unit disc. -/
theorem n65a_differentiableOn_gR (l : ℝ) (δ : ℕ) : DifferentiableOn ℂ (n65a_gR l δ) (ball 0 1) := by
  intro r hr
  have h2 := n65a_norm_sq_lt hr
  have hP := QSeries.AppellLerch.qPochhammerInf_neg_sq_ne_zero (by simpa using hr)
  have hd1 : DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf (r ^ 2) (r ^ 2)) r :=
    n65a_differentiableAt_poch (by fun_prop) (by fun_prop) h2
  have hd2 : DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf (-r) (r ^ 2)) r :=
    n65a_differentiableAt_poch (by fun_prop) (by fun_prop) h2
  have hd3 : DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf r (r ^ 2)) r :=
    n65a_differentiableAt_poch (by fun_prop) (by fun_prop) h2
  have hd4 : DifferentiableAt ℂ (fun r : ℂ ↦ qPochhammerInf (-r ^ 2) (r ^ 2)) r :=
    n65a_differentiableAt_poch (by fun_prop) (by fun_prop) h2
  have hL : DifferentiableAt ℂ weberLog r :=
    differentiableOn_weberLog.differentiableAt (isOpen_ball.mem_nhds hr)
  have hchi : DifferentiableAt ℂ n65a_chi0R r :=
    ((hd3.pow 8).sub (((differentiableAt_const _).mul differentiableAt_id).mul (hd4.pow 8))).div
      (hd2.pow 8) (pow_ne_zero _ hP)
  refine DifferentiableAt.differentiableWithinAt ?_
  unfold n65a_gR n65a_phiR
  exact ((hd1.mul (hd2.pow 2)).mul (hchi.pow δ)).mul ((differentiableAt_const _).mul hL).cexp

lemma n65a_gR_zero (l : ℝ) (δ : ℕ) : n65a_gR l δ 0 = 1 := by
  have h00 : qPochhammerInf (0 : ℂ) 0 = 1 := QSeries.Analytic.qPochhammerInf_zero_eq_one (by simp)
  simp [n65a_gR, n65a_phiR, n65a_chi0R, h00, weberLog_zero]

lemma n65a_chi0_neg_inv {u : ℂ} (hu : 0 < u.im) : n65a_chi0 (-1 / u) = -n65a_chi0 u := by
  rw [n65a_chi0, n65a_chi0, weberF1_neg_inv hu, weberF2_neg_inv hu, weberF_neg_inv hu]; ring

lemma n65a_neg_I_ne_zero {u : ℂ} (hu : 0 < u.im) : (-I * u) ≠ 0 :=
  mul_ne_zero (neg_ne_zero.2 I_ne_zero) (fun h ↦ by
    rw [h, Complex.zero_im] at hu; exact lt_irrefl _ hu)

lemma n65a_cpow_half_ne_zero {u : ℂ} (hu : 0 < u.im) : (-I * u) ^ (1 / 2 : ℂ) ≠ 0 := by
  rw [Ne, cpow_eq_zero_iff]; have := n65a_neg_I_ne_zero hu; tauto

/-- `y_{λ,σ}(−1/τ) = σ(−iτ)^{1/2}y_{λ,σ}(τ)`. -/
lemma n65a_y_neg_inv (l : ℝ) (δ : ℕ) {u : ℂ} (hu : 0 < u.im) :
    n65a_y l δ (-1 / u) = (-1) ^ δ * (-I * u) ^ (1 / 2 : ℂ) * n65a_y l δ u := by
  rw [n65a_y, n65a_y, QSeries.Modular.jacobiTheta_neg_inv hu, n65a_chi0_neg_inv hu,
    weberFpow_neg_inv _ hu, neg_pow]; ring

/-- From `f(−1/τ) = σ(−iτ)^{1/2}f(τ)` to the law `f(τ) = σ(−iτ)^{−1/2}f(−1/τ)`. -/
lemma n65a_law_of_neg_inv {f : ℂ → ℂ} {δ : ℕ} {u : ℂ} (hu : 0 < u.im)
    (h : f (-1 / u) = (-1) ^ δ * (-I * u) ^ (1 / 2 : ℂ) * f u) :
    f u = (-1) ^ δ * (-I * u) ^ (-(1 / 2) : ℂ) * f (-1 / u) := by
  rw [h, cpow_neg]
  have hs := n65a_cpow_half_ne_zero hu
  have h1 : ((-1 : ℂ) ^ δ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  generalize (-I * u) ^ (1 / 2 : ℂ) = c at hs ⊢
  generalize (-1 : ℂ) ^ δ = s at h1 ⊢
  field_simp
  linear_combination (-(f u)) * h1

lemma n65a_neg_inv_of_law {f : ℂ → ℂ} {δ : ℕ} {u : ℂ} (hu : 0 < u.im)
    (h : f u = (-1) ^ δ * (-I * u) ^ (-(1 / 2) : ℂ) * f (-1 / u)) :
    f (-1 / u) = (-1) ^ δ * (-I * u) ^ (1 / 2 : ℂ) * f u := by
  rw [h, cpow_neg]
  have hs := n65a_cpow_half_ne_zero hu
  have h1 : ((-1 : ℂ) ^ δ) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  generalize (-I * u) ^ (1 / 2 : ℂ) = c at hs ⊢
  generalize (-1 : ℂ) ^ δ = s at h1 ⊢
  generalize f (-1 / u) = v
  field_simp
  linear_combination (-v) * h1

/-- **Theorem 55 (a)** of v68. For `λ ∈ ℝ`, `δ ∈ ℕ` (`σ = (−1)^δ`), `R = e^{πiu}`:
`R^{−λ}y_{λ,σ} = φ(R)·χ₀(R)^δ·(−R; R²)^{−24λ}_∞ = g(R)` with `g` holomorphic in the unit disc and
`g(0) = 1`, and `y_{λ,σ}(τ) = σ·(−iτ)^{−1/2}·y_{λ,σ}(−1/τ)`.

Scope: `y_{λ,σ}` is `n65a_y λ δ`; the text's `σ ∈ {1, −1}`, `δ = (1 − σ)/2`, is written with
`δ ∈ {0, 1}` and `σ = (−1)^δ` (the statement holds for every `δ ∈ ℕ`); `𝔣^a` is `weberFpow a`,
`(−R; R²)^a_∞ = exp(a·Λ(R))` with `Λ` the holomorphic logarithm, `Λ(0) = 0`; `1 + O(R)` is
stated as `g(0) = 1` with `g` holomorphic; `(−iτ)^{−1/2}` is the principal value.
[formalises: v68 Theorem 55 (a)] -/
theorem n65a_theorem55_a (l : ℝ) (δ : ℕ) :
    (∀ u : ℂ, 0 < u.im → n65a_y l δ u = cexp (π * I * l * u) * n65a_gR l δ (cexp (π * I * u))) ∧
    (∀ r : ℂ, n65a_gR l δ r = n65a_phiR r * n65a_chi0R r ^ δ *
      cexp (((-24 * l : ℝ) : ℂ) * weberLog r)) ∧
    DifferentiableOn ℂ (n65a_gR l δ) (ball 0 1) ∧ n65a_gR l δ 0 = 1 ∧
    ∀ τ : ℂ, 0 < τ.im →
      n65a_y l δ τ = (-1) ^ δ * (-I * τ) ^ (-(1 / 2) : ℂ) * n65a_y l δ (-1 / τ) :=
  ⟨fun _ hu ↦ n65a_y_eq l δ hu, fun _ ↦ rfl, n65a_differentiableOn_gR l δ, n65a_gR_zero l δ,
    fun _ hτ ↦ n65a_law_of_neg_inv hτ (n65a_y_neg_inv l δ hτ)⟩

lemma n65a_differentiableAt_chi0 {u : ℂ} (hu : 0 < u.im) : DifferentiableAt ℂ n65a_chi0 u :=
  (((differentiableAt_weberF1 hu).pow 8).sub ((differentiableAt_weberF2 hu).pow 8)).div
    ((differentiableAt_weberF hu).pow 8) (pow_ne_zero _ (weberF_ne_zero hu))

lemma n65a_differentiableAt_y (l : ℝ) (δ : ℕ) {u : ℂ} (hu : 0 < u.im) :
    DifferentiableAt ℂ (n65a_y l δ) u :=
  ((differentiableAt_jacobiTheta hu).mul ((n65a_differentiableAt_chi0 hu).pow δ)).mul
    (differentiableAt_weberFpow _ hu)

lemma n65a_y_split (l : ℝ) (u : ℂ) : n65a_y l 1 u =
    jacobiTheta u * weberFpow (-24 * l) u / weberF u ^ 8 * (weberF1 u ^ 8 - weberF2 u ^ 8) := by
  rw [n65a_y, n65a_chi0]; ring

/-- For `δ ≤ 1`, the zeros of `y_{λ,σ}` in the upper half-plane: none for `δ = 0`, the simple
zeros `Γ_θ·i` for `δ = 1`. -/
lemma n65a_y_zero (l : ℝ) {δ : ℕ} (hδ : δ ≤ 1) (u : ℍ) (h : n65a_y l δ u = 0) :
    δ = 1 ∧ (∃ γ ∈ thetaGroup, γ • UpperHalfPlane.I = u) ∧ deriv (n65a_y l δ) u ≠ 0 := by
  have hP : jacobiTheta u * weberFpow (-24 * l) u / weberF u ^ 8 ≠ 0 :=
    div_ne_zero (mul_ne_zero (jacobiTheta_ne_zero u) (weberFpow_ne_zero _ _))
      (pow_ne_zero _ (weberF_ne_zero u.2))
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hδ with rfl | rfl
  · exfalso; revert h; simp [n65a_y, jacobiTheta_ne_zero u, weberFpow_ne_zero]
  refine ⟨rfl, ?_⟩
  have hY : weberF1 u ^ 8 - weberF2 u ^ 8 = 0 := by
    rw [n65a_y_split] at h; exact (mul_eq_zero.1 h).resolve_left hP
  refine ⟨(weberF1_sub_weberF2_eq_zero_iff u).1 hY, ?_⟩
  have hPd : DifferentiableAt ℂ
      (fun u : ℂ ↦ jacobiTheta u * weberFpow (-24 * l) u / weberF u ^ 8) u :=
    ((differentiableAt_jacobiTheta u.2).mul (differentiableAt_weberFpow _ u.2)).div
      ((differentiableAt_weberF u.2).pow 8) (pow_ne_zero _ (weberF_ne_zero u.2))
  have hYdf : DifferentiableAt ℂ (fun u : ℂ ↦ weberF1 u ^ 8 - weberF2 u ^ 8) u :=
    ((differentiableAt_weberF1 u.2).pow 8).sub ((differentiableAt_weberF2 u.2).pow 8)
  have hfun : n65a_y l 1 = fun u : ℂ ↦
      (jacobiTheta u * weberFpow (-24 * l) u / weberF u ^ 8) * (weberF1 u ^ 8 - weberF2 u ^ 8) :=
    funext (n65a_y_split l)
  rw [hfun, deriv_fun_mul hPd hYdf]
  simp only [hY, mul_zero, zero_add]
  exact mul_ne_zero hP (deriv_weberF1_sub_weberF2_ne_zero hY)

lemma n65a_cexp_add_two (u : ℂ) : cexp (π * I * (u + 2)) = cexp (π * I * u) := by
  rw [show π * I * (u + 2) = π * I * u + 2 * π * I by ring, Complex.exp_add,
    Complex.exp_two_pi_mul_I, mul_one]

lemma n65a_shape_add_two {l : ℝ} {F y : ℂ → ℂ}
    (hyF : ∀ τ : ℂ, 0 < τ.im → y τ = cexp (π * I * l * τ) * F (cexp (π * I * τ)))
    {u : ℂ} (hu : 0 < u.im) : y (u + 2) = cexp (2 * π * I * l) * y u := by
  have hu2 : 0 < (u + 2).im := by simpa using hu
  rw [hyF _ hu2, hyF _ hu, n65a_cexp_add_two,
    show (π : ℂ) * I * l * (u + 2) = π * I * l * u + 2 * π * I * l by ring, Complex.exp_add]
  ring

/-- **Theorem 55 (b)** of v68. For `λ ∈ ℝ`, `δ ∈ {0, 1}`: `y` has the shape `R^λ·ps(R)` and
satisfies `y(τ) = σ(−iτ)^{−1/2}y(−1/τ)` if and only if `y = E(Z)·y_{λ,σ}` on the upper
half-plane with `E` entire.

Scope: `σ = (−1)^δ`; the shape is `y(τ) = e^{πiλτ}F(e^{πiτ})` for `Im τ > 0` with `F`
holomorphic on the unit disc; `Z = 𝔣^{−24}` (`weberZ`); equalities on `Im τ > 0`.
[formalises: v68 Theorem 55 (b)] -/
theorem n65a_theorem55_b (l : ℝ) {δ : ℕ} (hδ : δ ≤ 1) (y : ℂ → ℂ) :
    ((∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball 0 1) ∧
        ∀ τ : ℂ, 0 < τ.im → y τ = cexp (π * I * l * τ) * F (cexp (π * I * τ))) ∧
      ∀ τ : ℂ, 0 < τ.im → y τ = (-1) ^ δ * (-I * τ) ^ (-(1 / 2) : ℂ) * y (-1 / τ)) ↔
    ∃ E : ℂ → ℂ, Differentiable ℂ E ∧
      ∀ τ : ℂ, 0 < τ.im → y τ = E (weberZ τ) * n65a_y l δ τ := by
  constructor
  · rintro ⟨⟨F, hF, hyF⟩, hlaw⟩
    set D := n65a_y l δ with hDdef
    set U : Set ℂ := {u : ℂ | 0 < u.im} with hU
    have hUo : IsOpen U := isOpen_upperHalfPlaneSet
    have hDd : DifferentiableOn ℂ D U := fun u hu ↦
      (n65a_differentiableAt_y l δ hu).differentiableWithinAt
    have hyd : ∀ u : ℂ, 0 < u.im → DifferentiableAt ℂ y u := fun u hu ↦ by
      have heq : (fun τ ↦ cexp (π * I * l * τ) * F (cexp (π * I * τ))) =ᶠ[𝓝 u] y := by
        filter_upwards [hUo.mem_nhds hu] with τ hτ using (hyF τ hτ).symm
      refine DifferentiableAt.congr_of_eventuallyEq ?_ heq.symm
      exact (by fun_prop : DifferentiableAt ℂ (fun τ : ℂ ↦ cexp (π * I * l * τ)) u).mul
        ((hF.differentiableAt (isOpen_ball.mem_nhds (cexp_pi_mem_ball hu))).comp u
          (by fun_prop))
    -- `y` vanishes on `Γ_θ·i` when `σ = −1`
    have hy0 : ∀ u : ℍ, (∃ γ ∈ thetaGroup, γ • UpperHalfPlane.I = u) → δ = 1 → y u = 0 := by
      rintro u ⟨γ, hγ, rfl⟩ rfl
      have h2 : ∀ u : ℂ, 0 < u.im → (y (u + 2) = 0) = (y u = 0) := fun u hu ↦ by
        rw [n65a_shape_add_two hyF hu]; simp [Complex.exp_ne_zero]
      have hS : ∀ u : ℂ, 0 < u.im → (y (-1 / u) = 0) = (y u = 0) := fun u hu ↦ by
        rw [n65a_neg_inv_of_law hu (hlaw u hu)]
        have hc : (-1 : ℂ) ^ 1 * (-I * u) ^ (1 / 2 : ℂ) ≠ 0 :=
          mul_ne_zero (by norm_num) (n65a_cpow_half_ne_zero hu)
        exact propext ⟨fun h ↦ (mul_eq_zero.1 h).resolve_left hc, fun h ↦ by rw [h, mul_zero]⟩
      have := smul_thetaGroup_of (F := fun u ↦ y u = 0) h2 hS γ hγ UpperHalfPlane.I
      rw [this]
      have hI := hlaw I (by simp)
      rw [show -I * I = 1 by rw [neg_mul, I_mul_I, neg_neg], one_cpow,
        show -1 / I = I by rw [div_I]; simp] at hI
      simp only [UpperHalfPlane.coe_I]
      linear_combination hI / 2
    have hz : ∀ u ∈ U, D u = 0 → y u = 0 ∧ deriv D u ≠ 0 := fun u hu h0 ↦ by
      obtain ⟨h1, hγ, hd⟩ := n65a_y_zero l hδ ⟨u, hu⟩ h0
      exact ⟨hy0 ⟨u, hu⟩ hγ h1, hd⟩
    obtain ⟨hΦd, hyΦ⟩ := QSeries.Analytic.differentiableOn_div_of_simple_zeros hUo
      (fun u hu ↦ (hyd u hu).differentiableWithinAt) hDd hz
    set Φ : ℂ → ℂ := fun u ↦ if D u = 0 then deriv y u / deriv D u else y u / D u with hΦ
    have hΦeq : ∀ u, D u ≠ 0 → Φ u = y u / D u := fun u h ↦ by simp [hΦ, h]
    obtain ⟨z₀, hz₀, hDz₀⟩ : ∃ z₀ ∈ U, D z₀ ≠ 0 := by
      by_contra hcon
      simp only [not_exists, not_and, not_not] at hcon
      have hI : (0 : ℝ) < I.im := by simp
      have hev : D =ᶠ[𝓝 I] fun _ ↦ 0 := by
        filter_upwards [hUo.mem_nhds hI] with z hz using hcon z hz
      exact (hz I hI (hcon I hI)).2 (by rw [hev.deriv_eq]; simp)
    have hΦa : AnalyticOnNhd ℂ Φ U := hΦd.analyticOnNhd hUo
    have hev0 : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ D z ≠ 0 :=
      Filter.Eventually.and (hUo.mem_nhds hz₀)
        ((hDd.differentiableAt (hUo.mem_nhds hz₀)).continuousAt.eventually_ne hDz₀)
    have hD2 : ∀ u : ℂ, 0 < u.im → D (u + 2) = cexp (2 * π * I * l) * D u := fun u hu ↦
      n65a_shape_add_two (fun τ hτ ↦ n65a_y_eq l δ hτ) hu
    have h2 : ∀ u : ℂ, 0 < u.im → Φ (u + 2) = Φ u := by
      have hf : AnalyticOnNhd ℂ (fun u ↦ Φ (u + 2)) U :=
        (hΦd.comp (by fun_prop : DifferentiableOn ℂ (fun u : ℂ ↦ u + 2) U)
          (fun u (hu : 0 < u.im) ↦ (show 0 < (u + 2).im by simpa using hu))).analyticOnNhd hUo
      intro u hu
      refine (hf.eqOn_of_preconnected_of_eventuallyEq hΦa isPreconnected_upperHalfPlaneSet hz₀
        ?_) hu
      filter_upwards [hev0] with z ⟨hzU, hDz⟩
      have hDz2 : D (z + 2) ≠ 0 := by
        rw [hD2 z hzU]; exact mul_ne_zero (Complex.exp_ne_zero _) hDz
      rw [hΦeq _ hDz2, hΦeq _ hDz, hD2 z hzU, n65a_shape_add_two hyF hzU]
      exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
    have hS : ∀ u : ℂ, 0 < u.im → Φ (-1 / u) = Φ u := by
      have hne : ∀ u : ℂ, 0 < u.im → u ≠ 0 := fun u hu h ↦ by
        rw [h, Complex.zero_im] at hu; exact lt_irrefl _ hu
      have hinv : DifferentiableOn ℂ (fun u : ℂ ↦ -1 / u) U := fun u hu ↦
        ((differentiableAt_const (-1 : ℂ)).div differentiableAt_id
          (hne u hu)).differentiableWithinAt
      have hf : AnalyticOnNhd ℂ (fun u ↦ Φ (-1 / u)) U :=
        (hΦd.comp hinv
          (fun u (hu : 0 < u.im) ↦ im_neg_inv_pos hu)).analyticOnNhd hUo
      intro u hu
      refine (hf.eqOn_of_preconnected_of_eventuallyEq hΦa isPreconnected_upperHalfPlaneSet hz₀
        ?_) hu
      filter_upwards [hev0] with z ⟨hzU, hDz⟩
      have hσ : (-1 : ℂ) ^ δ * (-I * z) ^ (1 / 2 : ℂ) ≠ 0 :=
        mul_ne_zero (pow_ne_zero _ (by norm_num)) (n65a_cpow_half_ne_zero hzU)
      have hDS : D (-1 / z) = (-1) ^ δ * (-I * z) ^ (1 / 2 : ℂ) * D z := n65a_y_neg_inv l δ hzU
      have hDz2 : D (-1 / z) ≠ 0 := by rw [hDS]; exact mul_ne_zero hσ hDz
      rw [hΦeq _ hDz2, hΦeq _ hDz, hDS, n65a_neg_inv_of_law hzU (hlaw z hzU)]
      exact mul_div_mul_left _ _ hσ
    -- the expansion at `R = 0`
    have hgd := n65a_differentiableOn_gR l δ
    have hgc : ContinuousAt (n65a_gR l δ) 0 :=
      hgd.continuousOn.continuousAt (ball_mem_nhds 0 one_pos)
    obtain ⟨ρ, hρ, hρg⟩ := Metric.eventually_nhds_iff.1
      (hgc.eventually_ne (by rw [n65a_gR_zero]; exact one_ne_zero))
    have hρ' : 0 < min ρ 1 := lt_min hρ one_pos
    have hgne : ∀ r ∈ ball (0 : ℂ) (min ρ 1), n65a_gR l δ r ≠ 0 := fun r hr ↦
      hρg (lt_of_lt_of_le hr (min_le_left _ _))
    have hsub : ball (0 : ℂ) (min ρ 1) ⊆ ball 0 1 := ball_subset_ball (min_le_right _ _)
    have hfd : DifferentiableOn ℂ (fun r ↦ F r / n65a_gR l δ r) (ball 0 (min ρ 1)) :=
      (hF.mono hsub).div (hgd.mono hsub) hgne
    have hFf : ∀ u : ℂ, max 0 (-Real.log (min ρ 1) / π) < u.im →
        Φ u = (fun r ↦ F r / n65a_gR l δ r) (cexp (π * I * u)) := by
      intro u hu
      have hu0 : 0 < u.im := lt_of_le_of_lt (le_max_left _ _) hu
      have hR : cexp (π * I * u) ∈ ball (0 : ℂ) (min ρ 1) := by
        rw [mem_ball_zero_iff, Complex.norm_exp]
        have : (π * I * u).re = -(π * u.im) := by simp
        rw [this]
        have h1 : -Real.log (min ρ 1) / π < u.im := lt_of_le_of_lt (le_max_right _ _) hu
        have h2 : -Real.log (min ρ 1) < π * u.im := by
          rwa [div_lt_iff₀ Real.pi_pos, mul_comm] at h1
        calc Real.exp (-(π * u.im)) < Real.exp (Real.log (min ρ 1)) :=
              Real.exp_lt_exp.2 (by linarith)
          _ = min ρ 1 := Real.exp_log hρ'
      have hDu : D u ≠ 0 := by
        rw [hDdef, n65a_y_eq l δ hu0]; exact mul_ne_zero (Complex.exp_ne_zero _) (hgne _ hR)
      rw [hΦeq u hDu, hyF u hu0, hDdef, n65a_y_eq l δ hu0]
      exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)
    obtain ⟨E, hE, hΦE⟩ := exists_entire_comp_weberZ hΦd h2 hS hρ' hfd hFf
    exact ⟨E, hE, fun τ hτ ↦ by rw [hyΦ τ hτ, ← hΦE τ hτ]⟩
  · rintro ⟨E, hE, hyE⟩
    refine ⟨⟨fun r ↦ E (weberZR r) * n65a_gR l δ r, fun r hr ↦ ?_, fun τ hτ ↦ ?_⟩, fun τ hτ ↦ ?_⟩
    · have hr' : ‖r‖ < 1 := by simpa using hr
      exact ((hE _).comp r (differentiableAt_weberZR hr')).differentiableWithinAt.mul
        (n65a_differentiableOn_gR l δ r hr)
    · rw [hyE τ hτ, n65a_y_eq l δ hτ, weberZ_eq_weberZR, n65a_qOf_half]; ring
    · rw [hyE τ hτ, hyE _ (im_neg_inv_pos hτ), weberZ_neg_inv hτ,
        n65a_law_of_neg_inv hτ (n65a_y_neg_inv l δ hτ)]
      ring

end MockTheta.N65
