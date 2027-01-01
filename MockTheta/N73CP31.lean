module

public import MockTheta.N73CP29
public import QSeries.Modular.E2Transform
import Mathlib.Tactic

/-!
# v70 Lemma P31 (a), (c): the weight-2 form `ℰ`, the factor `h₁`, and the matrix `K`

Notation of v70: `σ = −1/τ`, `E₂` (`QSeries.Modular.e2C`),
`ℰ(τ) = 2E₂(2τ) − E₂(τ)`, `h₁(τ) = η(2τ)³/η(τ)⁶`, `ℰ̃(σ) = 2E₂(σ) − E₂(σ/2)`,
`h̃₁(σ) = η(σ/2)³/η(σ)⁶`, `K = (2/√5)·[s₂, −s₁; s₁, s₂]` (`s₂ = sin(2π/5) = cos(π/10)`,
`s₁ = sin(π/5) = cos(3π/10)`), `D = (2πi)⁻¹·d/dτ`.
-/

@[expose] public section

open Complex QSeries.Modular Set
open scoped Real

noncomputable section

namespace MockTheta.N73

/-- `ℰ(τ) = 2E₂(2τ) − E₂(τ)`. -/
def n73c_calE (τ : ℂ) : ℂ := 2 * e2C (2 * τ) - e2C τ

/-- `ℰ̃(σ) = 2E₂(σ) − E₂(σ/2)`. -/
def n73c_calEt (σ : ℂ) : ℂ := 2 * e2C σ - e2C (σ / 2)

/-- `h₁(τ) = η(2τ)³/η(τ)⁶`. -/
def n73c_h1 (τ : ℂ) : ℂ := ModularForm.eta (2 * τ) ^ 3 / ModularForm.eta τ ^ 6

/-- `h̃₁(σ) = η(σ/2)³/η(σ)⁶`. -/
def n73c_h1t (σ : ℂ) : ℂ := ModularForm.eta (σ / 2) ^ 3 / ModularForm.eta σ ^ 6

/-- `K = (2/√5)·[s₂, −s₁; s₁, s₂]`. -/
def n73c_KMat : Matrix (Fin 2) (Fin 2) ℂ := !![rrCosA, -rrCosB; rrCosB, rrCosA]

lemma n73c_neg_inv_neg_inv {τ : ℂ} (hτ : 0 < τ.im) : -1 / (-1 / τ) = τ := by
  have := n73c_ne_zero hτ; field_simp

lemma n73c_two_mul_eq {τ : ℂ} (hτ : 0 < τ.im) : 2 * τ = -1 / ((-1 / τ) / 2) := by
  have := n73c_ne_zero hτ; field_simp

lemma n73c_calE_law {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_calE τ = -(1 / 2) * (-1 / τ) ^ 2 * n73c_calEt (-1 / τ) := by
  set σ := -1 / τ with hσ
  have hs : 0 < σ.im := im_neg_inv_pos hτ
  have hs2 : 0 < (σ / 2).im := by simpa using hs
  have h1 := e2C_neg_inv hs
  have h2 := e2C_neg_inv hs2
  rw [n73c_neg_inv_neg_inv hτ] at h1
  rw [n73c_calE, n73c_calEt, n73c_two_mul_eq hτ, ← hσ, h2, h1]
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

lemma n73c_cpow_half_div_two {x : ℂ} (hx : x ≠ 0) :
    (x / 2) ^ (1 / 2 : ℂ) = x ^ (1 / 2 : ℂ) * cexp (-(Real.log 2 / 2)) := by
  have hx2 : x / 2 ≠ 0 := div_ne_zero hx two_ne_zero
  rw [cpow_def_of_ne_zero hx2, cpow_def_of_ne_zero hx, ← Complex.exp_add]
  congr 1
  rw [div_eq_mul_inv, show (2 : ℂ)⁻¹ = ((2⁻¹ : ℝ) : ℂ) by push_cast; ring,
    log_mul_ofReal _ (by norm_num) _ hx, Real.log_inv]
  push_cast; ring

lemma n73c_h1_law {τ : ℂ} (hτ : 0 < τ.im) :
    n73c_h1 τ = (2 : ℂ) ^ (-(3 / 2) : ℂ) * (-I * (-1 / τ)) ^ (-(3 / 2) : ℂ) *
      n73c_h1t (-1 / τ) := by
  set σ := -1 / τ with hσ
  have hs : 0 < σ.im := im_neg_inv_pos hτ
  have hs2 : 0 < (σ / 2).im := by simpa using hs
  have e1 := eta_neg_inv hs2
  have e2 := eta_neg_inv hs
  rw [n73c_neg_inv_neg_inv hτ] at e2
  rw [← n73c_two_mul_eq hτ] at e1
  have hx : -I * σ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 I_ne_zero) fun h ↦ by rw [h, zero_im] at hs; exact lt_irrefl _ hs
  rw [show -I * (σ / 2) = (-I * σ) / 2 by ring, n73c_cpow_half_div_two hx] at e1
  have hη : ModularForm.eta σ ≠ 0 := ModularForm.eta_ne_zero hs
  rw [n73c_h1, n73c_h1t, e1, e2]
  have hc : ∀ c : ℂ, (-I * σ) ^ c = cexp (log (-I * σ) * c) := fun c ↦
    cpow_def_of_ne_zero hx c
  have h2 : ∀ c : ℂ, (2 : ℂ) ^ c = cexp (Real.log 2 * c) := fun c ↦ by
    rw [cpow_def_of_ne_zero two_ne_zero, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num,
      ← ofReal_log (by norm_num)]
  rw [hc, hc, h2]
  have hE : ∀ a : ℂ, cexp a ≠ 0 := Complex.exp_ne_zero
  have key : (cexp (log (-I * σ) * (1 / 2)) * cexp (-(Real.log 2 / 2))) ^ 3 =
      cexp (Real.log 2 * -(3 / 2)) * cexp (log (-I * σ) * -(3 / 2)) *
        cexp (log (-I * σ) * (1 / 2)) ^ 6 := by
    simp only [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  set A := cexp (log (-I * σ) * (1 / 2))
  have hA : A ≠ 0 := Complex.exp_ne_zero _
  rw [show (A * cexp (-(Real.log 2 / 2)) * ModularForm.eta (σ / 2)) ^ 3 =
    (A * cexp (-(Real.log 2 / 2))) ^ 3 * ModularForm.eta (σ / 2) ^ 3 by ring, key, mul_pow]
  field_simp

/-- `K·(𝔥, 𝔤)ᵀ(σ) = (−𝔥, 𝔤)ᵀ(τ)`. -/
lemma n73c_K_law {τ : ℂ} (hτ : 0 < τ.im) :
    Matrix.mulVec n73c_KMat ![rrH (-1 / τ), rrG (-1 / τ)] = ![-rrH τ, rrG τ] := by
  have hA := rrCos_sq_complex
  ext i; fin_cases i
  · simp [n73c_KMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rrG_S_cos hτ, rrH_S_cos hτ]
    linear_combination (-(rrH τ)) * hA
  · simp [n73c_KMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, rrG_S_cos hτ, rrH_S_cos hτ]
    linear_combination (rrG τ) * hA

/-- `K·(D𝔥, D𝔤)ᵀ(σ) = τ²·(D(−𝔥), D𝔤)ᵀ(τ)`. -/
lemma n73c_K_D_law {τ : ℂ} (hτ : 0 < τ.im) :
    Matrix.mulVec n73c_KMat ![n73c_D rrH (-1 / τ), n73c_D rrG (-1 / τ)] =
      τ ^ 2 • ![n73c_D (fun z ↦ -rrH z) τ, n73c_D rrG τ] := by
  have hA := rrCos_sq_complex
  have dG := deriv_neg_inv_of_law differentiableOn_rrG differentiableOn_rrH differentiableOn_rrG
    (fun x hx ↦ rrG_S_cos hx) hτ
  have dH := deriv_neg_inv_of_law differentiableOn_rrG differentiableOn_rrH differentiableOn_rrH
    (α := rrCosB) (β := -rrCosA) (fun x hx ↦ (rrH_S_cos hx).trans (by ring)) hτ
  have hneg : deriv (fun z ↦ -rrH z) τ = -deriv rrH τ := deriv.neg
  ext i; fin_cases i
  · simp [n73c_KMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, n73c_D, dG, dH, hneg]
    field_simp
    linear_combination (-(τ ^ 2 * deriv rrH τ)) * hA
  · simp [n73c_KMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, n73c_D, dG, dH]
    field_simp
    linear_combination (τ ^ 2 * deriv rrG τ) * hA

/-- **Lemma P31 (a), (c)** of v70. With `σ = −1/τ`, `Im τ > 0`:
(a) `ℰ(τ) = −½σ²·ℰ̃(σ)` and `h₁(τ) = 2^{−3/2}(−iσ)^{−3/2}·h̃₁(σ)`;
(c) `K·(𝔥, 𝔤)ᵀ(σ) = (−𝔥, 𝔤)ᵀ(τ)` and `K·(D(𝔥, 𝔤)ᵀ)(σ) = τ²·(D(−𝔥, 𝔤)ᵀ)(τ)`.

Scope: `E₂` is Mathlib's `EisensteinSeries.E2` (via `e2C`), `η = ModularForm.eta`; (E), (RR)
are proved, not assumed. Powers are principal. Part (b) (the expansions and the zeros of `ℰ`
and `h₁`) is not formalised here.
[formalises: v70 Lemma P31 (a and c)] -/
theorem n73c_lemmaP31_ac {τ : ℂ} (hτ : 0 < τ.im) :
    (n73c_calE τ = -(1 / 2) * (-1 / τ) ^ 2 * n73c_calEt (-1 / τ) ∧
      n73c_h1 τ = (2 : ℂ) ^ (-(3 / 2) : ℂ) * (-I * (-1 / τ)) ^ (-(3 / 2) : ℂ) *
        n73c_h1t (-1 / τ)) ∧
    (Matrix.mulVec n73c_KMat ![rrH (-1 / τ), rrG (-1 / τ)] = ![-rrH τ, rrG τ] ∧
      Matrix.mulVec n73c_KMat ![n73c_D rrH (-1 / τ), n73c_D rrG (-1 / τ)] =
        τ ^ 2 • ![n73c_D (fun z ↦ -rrH z) τ, n73c_D rrG τ]) :=
  ⟨⟨n73c_calE_law hτ, n73c_h1_law hτ⟩, n73c_K_law hτ, n73c_K_D_law hτ⟩

end MockTheta.N73
