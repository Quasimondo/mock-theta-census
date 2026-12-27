module

public import MockTheta.N77AC2P406c
public import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.Tactic

/-!
# v287 Theorem 333: the unique continued-law solution below the real axis for prime `p ≥ 5`

For a prime `p ≥ 5`, `ρ_p = −M^{(p)}`, `k_p = e^{−πi/4}/√(12p)`, the theta vector `h^{(p)}` of
Lemma P406 and, for `Im τ < 0`,
`N^{(p)}(τ) = k_p ∫₀^{i∞} h^{(p)}(w)(w + τ)^{−1/2} dw` (`QSeries.Modular.eichlerN`, along the ray
through `−τ`), the law `G(τ) = c(τ) ρ_p G(−1/τ) + N^{(p)}(τ)` has the unique solution
`G^{(p)}(τ) = (Ψ_j^{(p)}(τ))_j`, `Ψ_j^{(p)}(τ) = Σ_{n≥1} χ_j^{(p)}(n) e^{−πin²τ/(12p)}`
(`n77_ac2_PsiP`), and `Ψ_j^{(p)} = Q^{Δ(p,j)} Φ_j^{(p)}(Q)` with `Q = e^{−2πiτ}`,
`Δ(p, j) = (6j − p)²/(24p)` and `Φ_j^{(p)}(Q) = Σ_n χ_j^{(p)}(n) Q^{(n² − (6j−p)²)/(24p)}`
(`n77_ac2_PhiP`). Part (2) is the specialisation to `p = 7` and `p = 11`.
-/

@[expose] public section

open Complex QSeries.Modular Finset MeasureTheory Set
open scoped Real

noncomputable section

namespace MockTheta.N77

/-- `k_p = e^{−πi/4}/√(12p)`. -/
def n77_ac2_kP (p : ℕ) : ℂ := cexp (-(π * I / 4)) / ((√((12 * p : ℕ) : ℝ) : ℝ) : ℂ)

/-- `Ψ^{(p)}(τ) = (Σ_{n≥1} χ_j^{(p)}(n) e^{−πin²τ/(12p)})_{j=1}^{ℓ_p}`. -/
def n77_ac2_PsiP (p : ℕ) (τ : ℂ) : Fin ((p - 1) / 2) → ℂ := fun i ↦
  ∑' n : ℕ, n77_ac2_chiC p (i + 1) n * cexp (-(π * I * (n : ℂ) ^ 2 * τ / ((12 * p : ℕ) : ℂ)))

/-- `Φ_j^{(p)}(Q) = Σ_{n≥0} χ_j^{(p)}(n) Q^{(n² − (6j−p)²)/(24p)}` (integer exponents; they are
exact whenever `χ_j^{(p)}(n) ≠ 0`). -/
def n77_ac2_PhiP (p j : ℕ) (Q : ℂ) : ℂ :=
  ∑' n : ℕ, n77_ac2_chiC p j n * Q ^ (((n : ℤ) ^ 2 - (6 * j - p) ^ 2) / (24 * p))

lemma n77_ac2_kP_mul (p : ℕ) (hp : 0 < p) :
    n77_ac2_kP p * (cexp (π * I / 4) * ((√((12 * p : ℕ) : ℝ) : ℝ) : ℂ)) = 1 := by
  have h0 : ((√((12 * p : ℕ) : ℝ) : ℝ) : ℂ) ≠ 0 := by
    have : (0 : ℝ) < √((12 * p : ℕ) : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (by omega))
    exact_mod_cast this.ne'
  unfold n77_ac2_kP
  have he : cexp (-(π * I / 4)) * cexp (π * I / 4) = 1 := by rw [← Complex.exp_add]; simp
  field_simp
  linear_combination he

section prime

variable {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
include hp hp5

/-- `G(τ) = k_p ∫_{−τ}^{−τ+i∞} h(w)(w + τ)^{−1/2} dw = Ψ(τ)` for `Im τ < 0`. -/
theorem n77_ac2_Psi_eq {τ : ℂ} (hτ : τ.im < 0) :
    n77_ac2_PsiP p τ = eichlerQ (n77_ac2_hP p) (n77_ac2_kP p) (-τ) τ := by
  have hM : 0 < 12 * p := by have := hp.pos; omega
  have hint := integrableOn_vert (n77_ac2_hyp hp hp5) (a := -τ) (u := τ) (by simpa using hτ)
    (by simp)
  ext i
  unfold eichlerQ
  rw [Pi.smul_apply, eval_integral (fun j ↦ (Integrable.eval hint) j)]
  simp only [Pi.smul_apply, smul_eq_mul, n77_ac2_hP, oddCharTheta]
  have := integral_theta_vert (M := 12 * p) hM (a := fun n : ℕ ↦ n77_ac2_chiC p (i + 1) n)
    (fun n ↦ n77_ac2_chiC_norm p _ n) (n77_ac2_chiC_zero p _) hτ
  rw [this, ← mul_assoc, n77_ac2_kP_mul p hp.pos, one_mul]
  rfl

/-- `χ_j(n) ≠ 0` forces `24p ∣ n² − (6j − p)²`. -/
lemma n77_ac2_dvd_sq {j : ℕ} {n : ℤ} (h : n77_ac2_chiP p j n ≠ 0) :
    (24 * p : ℤ) ∣ n ^ 2 - (6 * j - p) ^ 2 := by
  have key : ∀ b : ℤ, (24 * p : ℤ) ∣ b ^ 2 - (6 * j - p) ^ 2 → n ≡ b [ZMOD 12 * p] →
      (24 * p : ℤ) ∣ n ^ 2 - (6 * j - p) ^ 2 := by
    intro b hb hn
    obtain ⟨k, hk⟩ := (Int.modEq_iff_dvd.1 hn.symm)
    obtain ⟨t, ht⟩ := hb
    exact ⟨t + k * b + 6 * p * k ^ 2, by
      have : n = b + 12 * p * k := by linarith
      rw [this]; linear_combination ht⟩
  have d1 : (24 * p : ℤ) ∣ (6 * j - p) ^ 2 - (6 * j - p) ^ 2 := ⟨0, by ring⟩
  have d2 : (24 * p : ℤ) ∣ (-(6 * j - p)) ^ 2 - (6 * j - p) ^ 2 := ⟨0, by ring⟩
  have d3 : (24 * p : ℤ) ∣ (7 * p - 6 * j) ^ 2 - (6 * j - p) ^ 2 := ⟨2 * p - 3 * j, by ring⟩
  have d4 : (24 * p : ℤ) ∣ (-(7 * p - 6 * j)) ^ 2 - (6 * j - p) ^ 2 := ⟨2 * p - 3 * j, by ring⟩
  have d5 : (24 * p : ℤ) ∣ (6 * j + p) ^ 2 - (6 * j - p) ^ 2 := ⟨j, by ring⟩
  have d6 : (24 * p : ℤ) ∣ (-(6 * j + p)) ^ 2 - (6 * j - p) ^ 2 := ⟨j, by ring⟩
  have d7 : (24 * p : ℤ) ∣ (5 * p - 6 * j) ^ 2 - (6 * j - p) ^ 2 := ⟨p - 2 * j, by ring⟩
  have d8 : (24 * p : ℤ) ∣ (-(5 * p - 6 * j)) ^ 2 - (6 * j - p) ^ 2 := ⟨p - 2 * j, by ring⟩
  by_contra hne
  apply h
  have c1 := fun h' ↦ hne (key _ d1 h')
  have c2 := fun h' ↦ hne (key _ d2 h')
  have c3 := fun h' ↦ hne (key _ d3 h')
  have c4 := fun h' ↦ hne (key _ d4 h')
  have c5 := fun h' ↦ hne (key _ d5 h')
  have c6 := fun h' ↦ hne (key _ d6 h')
  have c7 := fun h' ↦ hne (key _ d7 h')
  have c8 := fun h' ↦ hne (key _ d8 h')
  simp only [n77_ac2_chiP, n77_ac2_psiM, n77_ac2_ind]
  rw [ite_eq_right c1, ite_eq_right c2, ite_eq_right c3, ite_eq_right c4, ite_eq_right c5,
    ite_eq_right c6, ite_eq_right c7, ite_eq_right c8]
  norm_num

/-- `Ψ_j(τ) = Q^{Δ(p,j)} Φ_j(Q)` with `Q = e^{−2πiτ}` and `Q^{Δ} = e^{−2πiτΔ}`. -/
theorem n77_ac2_Psi_Phi (τ : ℂ) (i : Fin ((p - 1) / 2)) :
    n77_ac2_PsiP p τ i =
      cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - p : ℤ) : ℂ) ^ 2 / (24 * p)) *
        n77_ac2_PhiP p ((i : ℕ) + 1) (cexp (-2 * π * I * τ)) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.pos.ne'
  rw [n77_ac2_PhiP, ← tsum_mul_left]
  unfold n77_ac2_PsiP
  congr 1
  funext n
  by_cases h : n77_ac2_chiP p ((i : ℕ) + 1) n = 0
  · simp [n77_ac2_chiC, h]
  obtain ⟨t, ht⟩ := n77_ac2_dvd_sq hp hp5 h
  have hdiv : (((n : ℤ) ^ 2 - (6 * (((i : ℕ) + 1 : ℕ) : ℤ) - p) ^ 2) / (24 * p)) = t := by
    rw [ht]; exact Int.mul_ediv_cancel_left _ (by have := hp.pos; omega)
  rw [hdiv, ← Complex.exp_int_mul, mul_left_comm, ← Complex.exp_add]
  congr 2
  have htC : ((n : ℂ)) ^ 2 - ((6 * (((i : ℕ) + 1 : ℕ) : ℤ) - p : ℤ) : ℂ) ^ 2 = 24 * p * t := by
    exact_mod_cast ht
  push_cast at htC ⊢
  rw [show (n : ℂ) ^ 2 = (6 * ((i : ℂ) + 1) - p) ^ 2 + 24 * p * t by linear_combination htC]
  field_simp
  ring

/-- **v287 Theorem 333 (1)**: for a prime `p ≥ 5` and `Im τ < 0`, `G = Ψ^{(p)}` solves
`G(τ) = c(τ) ρ_p G(−1/τ) + N^{(p)}(τ)`; it equals the Eichler integral
`k_p ∫_{−τ}^{−τ+i∞} h^{(p)}(w)(w + τ)^{−1/2} dw`; every solution `H` of the law on the lower
half-plane equals `Ψ^{(p)}`; and `Ψ_j^{(p)}(τ) = Q^{Δ(p,j)} Φ_j^{(p)}(Q)`, `Q = e^{−2πiτ}`.
Scope: `N^{(p)}(τ)` is taken along the ray from `0` through `−τ` (`QSeries.Modular.eichlerN`),
`c(τ) = e^{πi/4}τ^{−1/2}` (`QSeries.Modular.eichlerC`), principal roots; `Q^{Δ}` is
`e^{−2πiτΔ}`; `v53` Proposition P7 is used in the form of `QSeries.Modular.eichler_below`.
[formalises: v287 Theorem 333 (1)] -/
theorem n77_ac2_theorem333_one :
    (∀ τ : ℂ, τ.im < 0 →
      n77_ac2_PsiP p τ = eichlerC τ • (n77_ac2_rhoP p).mulVec (n77_ac2_PsiP p (-1 / τ)) +
        eichlerN (n77_ac2_hP p) (n77_ac2_kP p) τ (-τ)) ∧
    (∀ τ : ℂ, τ.im < 0 → n77_ac2_PsiP p τ = eichlerQ (n77_ac2_hP p) (n77_ac2_kP p) (-τ) τ) ∧
    (∀ H : ℂ → Fin ((p - 1) / 2) → ℂ,
      (∀ τ : ℂ, τ.im < 0 → H τ = eichlerC τ • (n77_ac2_rhoP p).mulVec (H (-1 / τ)) +
        eichlerN (n77_ac2_hP p) (n77_ac2_kP p) τ (-τ)) →
      ∀ τ : ℂ, τ.im < 0 → H τ = n77_ac2_PsiP p τ) ∧
    (∀ τ : ℂ, ∀ i : Fin ((p - 1) / 2), n77_ac2_PsiP p τ i =
      cexp (-2 * π * I * τ * ((6 * ((i : ℕ) + 1) - p : ℤ) : ℂ) ^ 2 / (24 * p)) *
        n77_ac2_PhiP p ((i : ℕ) + 1) (cexp (-2 * π * I * τ))) := by
  refine ⟨fun τ hτ ↦ ?_, fun τ hτ ↦ n77_ac2_Psi_eq hp hp5 hτ, fun H hH τ hτ ↦ ?_,
    fun τ i ↦ n77_ac2_Psi_Phi hp hp5 τ i⟩
  · rw [n77_ac2_Psi_eq hp hp5 hτ, n77_ac2_Psi_eq hp hp5 (im_neg_one_div_neg hτ)]
    exact eichler_below (n77_ac2_hyp hp hp5) _ hτ
  · rw [n77_ac2_Psi_eq hp hp5 hτ]
    exact eichler_below_unique (n77_ac2_hyp hp hp5)
      (n77_ac2_lemmaP406_three hp hp5).2.1 _ hH hτ

end prime

end MockTheta.N77
