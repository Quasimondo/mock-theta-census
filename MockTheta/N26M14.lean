module

public import MockTheta.M4Theorem116
public import QSeries.Identities.JacobiTheta
import Mathlib.Tactic

/-!
# Observation M14 (v103): the theta series of `(Q)∞𝒜*`, `(Q)∞ℬ*` for `k = 2`

Observation M14 of v103 is the statement of Theorem 116 of v106, which is formalised in
`MockTheta.M4Theorem116` (`MockTheta.M4.theorem116`, table `m4_table116`). This file restates the
table under the tag of the observation and adds the product form of the theta series,
`f(a) = Σ_s (−1)ˢQ^{(35s²+as)/2} = (Q^{(35−a)/2}, Q^{(35+a)/2}, Q³⁵; Q³⁵)∞` for odd `a`
(`n26_m14_fser_eq_prod`, Jacobi's triple product), and the remark on the pairs
`(7r − 5s, 7r + 5s)`.
-/

@[expose] public section

open scoped QTheory LaurentSeries

noncomputable section

namespace MockTheta.N26

open Theorem31 PropN V107 V104 V105 MockTheta.M4 QSeries.Identities

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

variable {K : Type*} [Field K]

/-- `f(a) = (Q³⁵; Q³⁵)∞(Q^{(35+a)/2}; Q³⁵)∞(Q^{(35−a)/2}; Q³⁵)∞` for odd `a` (Jacobi's triple
product in `K⸨X⸩`, `Q = X`). -/
theorem n26_m14_fser_eq_prod {a : ℤ} (ha : Odd a) :
    fser (K := K) a = ((pp : K⸨X⸩) ^ 35; pp ^ 35)_∞ * (pp ^ ((35 + a) / 2); pp ^ 35)_∞ *
      (pp ^ ((35 - a) / 2); pp ^ 35)_∞ := by
  obtain ⟨b, rfl⟩ := ha
  have hp : (pp : K⸨X⸩) ≠ 0 := pp_ne_zero
  have e1 : (35 + (2 * b + 1)) / 2 = 18 + b := by omega
  have e2 : (35 - (2 * b + 1)) / 2 = 17 - b := by omega
  have hq : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 35) :=
    (show V73.IsBase ((pp : K⸨X⸩) ^ 35) 35 from
      ⟨by omega, by rw [Theorem31.v_pp_pow]; rfl⟩).isTopNil
  have h := hasSum_jacobiJ (q := (pp : K⸨X⸩) ^ 35) (t := pp ^ (18 + b)) (pow_ne_zero _ hp) hq
    (zpow_ne_zero _ hp)
  have hd : (pp : K⸨X⸩) ^ 35 / pp ^ (18 + b) = pp ^ (17 - b) := by
    rw [← zpow_natCast, ← zpow_sub₀ hp]; congr 1; push_cast; ring
  rw [e1, e2, ← hd, ← h.tsum_eq, fser]
  refine tsum_congr fun s ↦ ?_
  have hs : (s.negOnePow : K⸨X⸩) = (-1) ^ s := by
    rcases Int.even_or_odd s with hs | hs
    · rw [Int.negOnePow_even s hs, hs.neg_one_zpow]; simp
    · rw [Int.negOnePow_odd s hs, hs.neg_one_zpow]; simp
  have he : (35 * s ^ 2 + (2 * b + 1) * s) / 2 = 35 * zChoose2 s + (18 + b) * s := by
    have h2 := zChoose2_mul_two s
    have : 35 * s ^ 2 + (2 * b + 1) * s = 2 * (35 * zChoose2 s + (18 + b) * s) := by
      linear_combination (-35 : ℤ) * h2
    rw [this, Int.mul_ediv_cancel_left _ two_ne_zero]
  rw [hs, he, zpow_add₀ hp, mul_assoc, ← zpow_natCast (pp : K⸨X⸩) 35, ← zpow_mul, ← zpow_mul]
  norm_num

/-- **Observation M14** (v103): with `f(a) = Σ_{s∈ℤ} (−1)ˢQ^{(35s²+as)/2} =
(Q^{(35−a)/2}, Q^{(35+a)/2}, Q³⁵; Q³⁵)∞` for odd `a`, for `k = 2`

| | `(Q)∞𝒜*` | `(Q)∞ℬ*` |
|---|---|---|
| `F₁, ℓ = 1` | `f(1) + Q³f(29)` | `−f(15)` |
| `F₁, ℓ = 2` | `−Q·f(15)` | `f(13) − Q²f(27)` |
| `F₃, ℓ = 1` | `−f(11) + Q³f(31)` | `Q·f(25)` |
| `F₃, ℓ = 2` | `Q²·f(25)` | `−Q⁻¹f(3) + f(17)` |

and the pairs are `(7r − 5s, 7r + 5s)` for `(r, s) = (2, 3), (1, 4), (3, 2), (1, 2)`, up to sign.

Scope: in `K⸨X⸩` (`K` any field) with `Q = X` (`pp`), as in `MockTheta.M4.theorem116` (Theorem
116 of v106, which is this statement; the proof is `m4_table116`): `(Q)∞ = (pp; pp)_∞`,
`f(a) = fser a`, `𝒜*`, `ℬ*` are `R1 (aSeq pp) (ℓ−1)`, `R1 (bSeq pp) (ℓ−1)` for `F₁` and `R3 …`
for `F₃` (the multiple sums of v101 with the sequences `a_κ`, `b_κ` of the split in place of
`u_{−κ}`, as in Corollary 8 of v104). The product form of `f(a)` is the first conjunct, for every
odd `a ∈ ℤ` (the exponents `(35 ± a)/2` as integer powers of `Q`). The last clause is the
arithmetic statement that `(7r − 5s, 7r + 5s)` is `(−1, 29)`, `(−13, 27)`, `(11, 31)`,
`(−3, 17)`, the indices of the four entries with two theta series, where `f(1)`, `f(13)`,
`f(3)` appear with the index up to sign.

[formalises: v103 Observation M14] -/
theorem n26_observationM14 :
    (∀ a : ℤ, Odd a → fser (K := K) a = ((pp : K⸨X⸩) ^ 35; pp ^ 35)_∞ *
      (pp ^ ((35 + a) / 2); pp ^ 35)_∞ * (pp ^ ((35 - a) / 2); pp ^ 35)_∞) ∧
    (((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 0 = fser 1 + pp ^ 3 * fser 29 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 0 = -fser 15 ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (aSeq pp) 1 = -(pp * fser 15) ∧
    ((pp : K⸨X⸩); pp)_∞ * V104.R1 (bSeq pp) 1 = fser 13 - pp ^ 2 * fser 27 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 0 = -fser 11 + pp ^ 3 * fser 31 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 0 = pp * fser 25 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (aSeq pp) 1 = pp ^ 2 * fser 25 ∧
    ((pp : K⸨X⸩); pp)_∞ * R3 (bSeq pp) 1 = -((pp : K⸨X⸩)⁻¹ * fser 3) + fser 17) ∧
    ((7 * 2 - 5 * 3 : ℤ) = -1 ∧ (7 * 2 + 5 * 3 : ℤ) = 29 ∧ (7 * 1 - 5 * 4 : ℤ) = -13 ∧
      (7 * 1 + 5 * 4 : ℤ) = 27 ∧ (7 * 3 - 5 * 2 : ℤ) = 11 ∧ (7 * 3 + 5 * 2 : ℤ) = 31 ∧
      (7 * 1 - 5 * 2 : ℤ) = -3 ∧ (7 * 1 + 5 * 2 : ℤ) = 17) :=
  ⟨fun _ ha ↦ n26_m14_fser_eq_prod ha, m4_table116,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

end MockTheta.N26
