module

public import MockTheta.N27T38
public import MockTheta.N27FT40
public import MockTheta.N27ETheorem49
import Mathlib.Tactic

/-!
# Theorem 40 of v59: the kernel integrals at the fixed point in closed form

`n27_theorem40`: for `Im τ < 0`,
`N = ν·b·{Λ·𝐧(R) − i·𝐪₀(R)/(−P; P²)_∞ + i·R^{1/4}·C(P)·𝐪₁(R)}`, from Theorem 38 of v56
(`MockTheta.N27T38`) at `c₀ = −τ/2`, `w̃ = −1`, on the line `η = −¼`, and the values at the
fixed point (`MockTheta.N27FT40`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N27

/-- Theorem 38 of v56 at the fixed point `y = −q^{1/2}`: `c₀ = −τ/2`, `w̃ = −1`, on the line
`η = −¼`. -/
theorem n27_J_neg_one_eq {τ : ℂ} (hτ : τ.im < 0) (a₁ : ℂ) :
    n27_J τ (-1) (-(1 / 4)) (a₁ / n27_b τ) = n27_b τ * n27_T38 τ (-τ / 2) a₁ := by
  have hτ0 : τ.im ≠ 0 := hτ.ne
  have him : (-τ / 2).im / τ.im = -(1 / 2) := by
    rw [show (-τ / 2).im = -τ.im / 2 by simp]
    field_simp
  have hω : ∀ k : ℕ, cexp (2 * π * I * (-τ / 2) / τ) * n27_P τ ^ (2 * k + 1) ≠ 1 := fun k h ↦ by
    rw [n27_f_om hτ] at h
    have h1 := congrArg norm h
    rw [norm_mul, norm_neg, norm_one, one_mul, norm_pow] at h1
    have h2 : ‖n27_P τ‖ ^ (2 * k + 1) < 1 :=
      pow_lt_one₀ (norm_nonneg _) (n27_red_norm_P_lt_one hτ) (by omega)
    linarith
  have h := n27_theorem38 hτ a₁ (-τ / 2) (η := -(1 / 4)) (by norm_num) (by norm_num)
    (by rw [him]; norm_num) (by rw [him]; norm_num) hω
  rwa [n27_f_om hτ] at h

/-- **Theorem 40** (v59): for `Im τ < 0`,
`N = ν·b·{Λ·𝐧(R) − i·𝐪₀(R)/(−P; P²)_∞ + i·R^{1/4}·C(P)·𝐪₁(R)}`, with
`𝐧 = (𝔑(R), −R²·𝔑(R³))`, the vectors `𝐪₀`, `𝐪₁` of single sums weighted by `ψ_j`, `θ_j`,
`C(P) = −i·P^{−1/4}·S_P[1]/(P²; P²)_∞` and
`Λ = −i·R^{1/4}·μ(½; τ)/(−P; P²)_∞ + ½·R^{1/4}P^{−1/4}·[S_P[1] − c·S_P[θ]]/(P²; P²)_∞`.

Scope: the whole statement; `R = e^{−πiτ}`, `P = e^{πi/τ}`. `N` is `n27_N τ`: the kernel
integrals of v39 §1 below the axis, taken along the line `b·(L* − i/4)` of v56 §1 with `Φ_b` by
its product at the modulus `1/τ` (the identification with the continuation from the upper
half-plane, Lemma P58 of v88, is not formalised). The right side is `n27_T40 τ`
(`MockTheta.N27Defs`). Theorem 38 of v56 is `n27_theorem38`, so nothing is assumed.
[formalises: v59 Theorem 40] -/
theorem n27_theorem40 {τ : ℂ} (hτ : τ.im < 0) : n27_N τ = n27_T40 τ :=
  n27_f_theorem40 hτ (n27_J_neg_one_eq hτ)

end MockTheta.N27
