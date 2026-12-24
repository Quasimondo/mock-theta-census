module

public import MockTheta.N73AThm33
public import MockTheta.N73CT58c
public import QSeries.Modular.EichlerJoint
import Mathlib.Tactic

/-!
# Corollary B of v51: the Wirtinger derivative `∂Ĥ/∂τ̄`

Notation of `N73AThm33`: `Φ̃ = n73a_Phi`, `R(τ) = κ·∫_{−τ̄}^{i∞} ĝ(z)(z + τ)^{−1/2} dz
= eichlerQ n60a_g n60a_kappa (−τ̄) τ`, `Ĥ = Φ̃ − R`.

* `n73a_Phi_differentiableAt`: `Φ̃` is holomorphic on `ℍ`;
* `n73a_corB_wirtinger`: `Ĥ` is real differentiable at `τ ∈ ℍ` with derivative
  `w ↦ w·A − w̄·κ(2i·Im τ)^{−1/2}·conj ĝ(τ)` for some `A`, i.e.
  `∂Ĥ/∂τ̄ = −κ·(2i·Im τ)^{−1/2}·conj ĝ(τ)` (via `QSeries.Modular.hasFDerivAt_eichlerQ_conj_real`,
  the joint differentiability of the Eichler integral in `(a, u)`);
* `n73a_corB_whole`: **Corollary B** of v51 (laws of `n73a_corB` and the Wirtinger derivative).
-/

@[expose] public section

open Complex Set Matrix QSeries.Modular ComplexConjugate
open scoped Real

noncomputable section

namespace MockTheta.N73

open MockTheta.N26 MockTheta.N60 MockTheta.N6

theorem n73a_Phi_differentiableAt {τ : ℂ} (hτ : 0 < τ.im) :
    DifferentiableAt ℂ n73a_Phi τ := by
  have hq : qOf (τ / 2) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff]; exact norm_qOf_lt_one (by simpa using hτ)
  have hqd : DifferentiableAt ℂ (fun τ : ℂ ↦ qOf (τ / 2)) τ := by unfold qOf; fun_prop
  have h0 := ((n73c_differentiableOn_phi0.differentiableAt
    (Metric.isOpen_ball.mem_nhds hq)).comp τ hqd)
  have h1 := ((n73c_differentiableOn_phi1.differentiableAt
    (Metric.isOpen_ball.mem_nhds hq)).comp τ hqd)
  rw [differentiableAt_pi]
  intro i
  fin_cases i
  · simp only [n73a_Phi, Fin.zero_eta, Matrix.cons_val_zero]
    exact (by unfold qOf; fun_prop : DifferentiableAt ℂ (fun τ : ℂ ↦ qOf (-τ / 240)) τ).mul h0
  · simp only [n73a_Phi, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    exact (by unfold qOf; fun_prop :
      DifferentiableAt ℂ (fun τ : ℂ ↦ qOf (-49 * τ / 240)) τ).mul h1

/-- `∂Ĥ/∂τ̄ = −κ·(2i·Im τ)^{−1/2}·conj ĝ(τ)`: the real derivative of `Ĥ = Φ̃ − R` at `τ ∈ ℍ` is
`w ↦ w·A + w̄·B` with this `B`. -/
theorem n73a_corB_wirtinger {τ : ℂ} (hτ : 0 < τ.im) :
    ∃ A : Fin 2 → ℂ, HasFDerivAt (𝕜 := ℝ)
      (fun τ ↦ n73a_Phi τ - eichlerQ n60a_g n60a_kappa (-conj τ) τ)
      ((ContinuousLinearMap.id ℝ ℂ).smulRight A +
        (conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ).smulRight
          (-(n60a_kappa • ((2 * I * τ.im) ^ (-(1 / 2 : ℂ)) • fun i ↦ conj (n60a_g τ i))))) τ := by
  obtain ⟨A, hA⟩ := hasFDerivAt_eichlerQ_conj_real n60a_hyp n60a_kappa hτ
  have hP := ((n73a_Phi_differentiableAt hτ).hasFDerivAt).restrictScalars ℝ
  refine ⟨fderiv ℂ n73a_Phi τ 1 - A, (hP.sub hA).congr_fderiv
    (ContinuousLinearMap.ext fun w ↦ ?_)⟩
  have hg : n60a_g (-conj τ) = fun i ↦ conj (n60a_g τ i) := funext fun i ↦ n73a_g_conj τ i
  funext j
  have hl : fderiv ℂ n73a_Phi τ w = w • fderiv ℂ n73a_Phi τ 1 := by
    rw [← ContinuousLinearMap.map_smul, smul_eq_mul, mul_one]
  simp [hg, hl]
  ring

/-- **Corollary B** of v51 (the completion): for `Im τ > 0` let
`R(τ) = κ·∫_{−τ̄}^{i∞} ĝ(z)(z + τ)^{−1/2} dz` and `Ĥ = Φ̃ − R`. Then
`Ĥ(τ) = (−iτ)^{−1/2}·𝒮·Ĥ(−1/τ)`, `Ĥ(τ + 2) = diag(e^{−πi/60}, e^{−49πi/60})·Ĥ(τ)`, and
`∂Ĥ/∂τ̄ = −κ·(2i·Im τ)^{−1/2}·conj ĝ(τ)`.

Scope: `R(τ) = eichlerQ n60a_g n60a_kappa (−τ̄) τ` (vertical path), principal roots; the
Wirtinger derivative is stated as: the real derivative of `Ĥ` at `τ` is `w ↦ w·A + w̄·B` with
`B = −κ(2i·Im τ)^{−1/2}·conj ĝ(τ)`. The closing sentence (mock modular form of weight ½ with
shadow `∝ ĝ`) is the reading of these three statements.

[formalises: v51 Corollary B] -/
theorem n73a_corB_whole :
    (∀ τ : ℂ, 0 < τ.im →
      n73a_Phi τ - eichlerQ n60a_g n60a_kappa (-conj τ) τ =
        (-I * τ) ^ (-(1 / 2 : ℂ)) • (n26_p4_S *ᵥ (n73a_Phi (-1 / τ) -
          eichlerQ n60a_g n60a_kappa (-conj (-1 / τ)) (-1 / τ)))) ∧
    (∀ τ : ℂ, 0 < τ.im →
      n73a_Phi (τ + 2) - eichlerQ n60a_g n60a_kappa (-conj (τ + 2)) (τ + 2) =
        n73a_Dg *ᵥ (n73a_Phi τ - eichlerQ n60a_g n60a_kappa (-conj τ) τ)) ∧
    ∀ τ : ℂ, 0 < τ.im → ∃ A : Fin 2 → ℂ, HasFDerivAt (𝕜 := ℝ)
      (fun τ ↦ n73a_Phi τ - eichlerQ n60a_g n60a_kappa (-conj τ) τ)
      ((ContinuousLinearMap.id ℝ ℂ).smulRight A +
        (conjCLE.toContinuousLinearMap : ℂ →L[ℝ] ℂ).smulRight
          (-(n60a_kappa • ((2 * I * τ.im) ^ (-(1 / 2 : ℂ)) • fun i ↦ conj (n60a_g τ i))))) τ :=
  ⟨n73a_corB.1, n73a_corB.2.1, fun _ hτ ↦ n73a_corB_wirtinger hτ⟩

end MockTheta.N73

end
