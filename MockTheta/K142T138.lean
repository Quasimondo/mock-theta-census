module

public import MockTheta.K142T137c
public import MockTheta.K142P115
import Mathlib.Tactic

/-!
# v142: Theorem 138, the sixteen coefficient series are characters of `M(5, 9)`

`Λ_{ℓ,j} = Σ_s (−1)ˢQ^g·coef_{ℓ,j}(s)/(Q)_s` (Theorem 136 (c) of v141, `kf_Lam`), for a base `q`
of `K⸨X⸩`. By Theorem 137 (c) its terms are `η_{ℓ,j}` times the terms of Lemma P115 with `r = ℓ`,
`s = ρ_j`; so `(q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ)`.
-/

open Finset Filter
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.K4

open MockTheta.V73

variable {K : Type*} [Field K] {q : K⸨X⸩} {e : ℤ}

/-- `Λ_{ℓ,j} = Σ_s (−1)ˢQ^g·coef_{ℓ,j}(s)/(Q)_s` (Theorem 136 (c) of v141). -/
noncomputable def kf_Lam (q : K⸨X⸩) (ℓ j : ℕ) : K⸨X⸩ := ∑' s : ℕ, kf_Lt q ℓ j s / (q; q)_s

/-- The series `Λ_{ℓ,j}` converges, to `η_{ℓ,j}·N(ρ_j, 2ℓ)/(q)∞`. -/
lemma kf_Lam_hasSum (hB : IsBase q e) (ℓ j : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) (hj1 : 1 ≤ j)
    (hj : j ≤ 4) :
    HasSum (fun s : ℕ ↦ kf_Lt q ℓ j s / (q; q)_s)
      (kf_eta q ℓ j * kf_N q (kf_rho j) (2 * ℓ) / (q; q)_∞) := by
  rw [mul_div_assoc]
  refine ((kf_lemmaP115 hB ℓ (kf_rho j)).mul_left (kf_eta q ℓ j)).congr_fun fun s ↦ ?_
  rw [kf_thm137c q hB.ne_zero ℓ j s hℓ1 hℓ hj1 hj, kf_P115t]
  split_ifs <;> ring

/-- **Theorem 138** (v142): `(q)∞·Λ_{ℓ,j} = η_{ℓ,j}·N(ρ_j, 2ℓ)` for `ℓ, j = 1, …, 4`. This is
Observation M28 (a) of v141.

Scope: for every base `q` of `K⸨X⸩` (`v(q) = exp(−e)`, `e > 0`), which covers `ℚ((Q))`;
`Λ_{ℓ,j}` is the series of Theorem 136 (c) with the sequences of Theorems 131 to 134, and its
convergence is `kf_Lam_hasSum`.

[formalises: v142 Theorem 138]
[formalises: v141 Observation M28 (a)] -/
theorem kf_theorem138 (hB : IsBase q e) (ℓ j : ℕ) (hℓ1 : 1 ≤ ℓ) (hℓ : ℓ ≤ 4) (hj1 : 1 ≤ j)
    (hj : j ≤ 4) :
    (q; q)_∞ * kf_Lam q ℓ j = kf_eta q ℓ j * kf_N q (kf_rho j) (2 * ℓ) := by
  have hne := (isUnit_qPochhammerInf hB.isTopNil hB.isTopNil).ne_zero
  rw [kf_Lam, (kf_Lam_hasSum hB ℓ j hℓ1 hℓ hj1 hj).tsum_eq]
  field_simp

end MockTheta.K4
