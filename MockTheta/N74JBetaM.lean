module

public import MockTheta.N74JPair
public import MockTheta.N74JBailey
public import MockTheta.V113P94
import Mathlib.Tactic

/-!
# v113 Observation M21: the false theta formula for `β₋`

Formal setting of `MockTheta/V113P94.lean`: `p = X` (`pp`) in `K⸨X⸩`, `Q = p²`,
`β_ε = Σ_l ε^l p^{l²+3l+1}(−εp²; p²)_l/(p²; p²)_{2l+1}` (`V113.ve_β`). Then (`n74_j_beta_minus`)

  `β₋ = Σ_{j≥0} (−1)ʲ(p^{21j²+11j+1} + p^{21j²+17j+3} + p^{21j²+25j+7} + p^{21j²+31j+11})`.

Proof. `β₋ = p·Σ_n (−1)ⁿQ^{n(n+1)/2}(Q; Q)_nβ_n` with `β_n = Qⁿ/(Q; Q)_{2n+1}`, the Bailey pair
relative to `Q` of `MockTheta/N74JPair.lean` (`(1 − Q)α_r = c(r) + c(−1−r)`). Bailey's lemma with
`ρ₁ = Q`, `ρ₂ → ∞` (`n74_i_transferQ`) turns this into `p·Σ_r (−1)^r Q^{r(r+1)/2}(c(r) + c(−1−r))`,
and the terms `r = 3j, 3j+1, 3j+2` together give the `j`-th term above (`n74_j_blocks`).
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.N74

open MockTheta.Theorem31 QSeries.Identities

variable {K : Type*} [Field K]

/-- Grouping a convergent series over `ℕ` into blocks of three. -/
lemma n74_j_blocks {f : ℕ → K⸨X⸩} {a : K⸨X⸩} (h : HasSum f a) :
    HasSum (fun k ↦ f (3 * k) + f (3 * k + 1) + f (3 * k + 2)) a := by
  have h' := (Nat.divModEquiv 3).symm.hasSum_iff.mpr h
  have h2 := h'.prod_fiberwise fun k ↦
    hasSum_fintype (fun i : Fin 3 ↦ (f ∘ (Nat.divModEquiv 3).symm) (k, i))
  convert h2 using 1
  funext k
  rw [Fin.sum_univ_three]
  simp only [Function.comp_apply, Nat.divModEquiv_symm_apply]
  have h0 : ((0 : Fin 3) : ℕ) = 0 := rfl
  have h1 : ((1 : Fin 3) : ℕ) = 1 := rfl
  have h2 : ((2 : Fin 3) : ℕ) = 2 := rfl
  rw [h0, h1, h2, add_zero, mul_comm k 3]

lemma n74_j_Qz (z : ℤ) : ((pp : K⸨X⸩) ^ 2) ^ z = pp ^ (2 * z) := by
  rw [← zpow_natCast, ← zpow_mul]; norm_num

lemma n74_j_ppz (a : ℕ) (z : ℤ) (h : z = a) : (pp : K⸨X⸩) ^ z = pp ^ a := by
  rw [h, zpow_natCast]

/-! ### The values `c(r)`, `c(−1−r)` at `Q = p²` -/

lemma n74_j_cQa (k : ℕ) : N74.n74_j_c ((pp : K⸨X⸩) ^ 2) ((3 * k : ℕ) : ℤ) =
    pp ^ (12 * k ^ 2 + 8 * k) := by
  rw [show ((3 * k : ℕ) : ℤ) = 3 * (k : ℤ) by push_cast; ring, n74_j_c0, n74_j_Qz,
    n74_j_ppz (12 * k ^ 2 + 8 * k) _ (by push_cast; ring)]

lemma n74_j_cQb (k : ℕ) : N74.n74_j_c ((pp : K⸨X⸩) ^ 2) (-1 - ((3 * k : ℕ) : ℤ)) = 0 := by
  rw [show -1 - ((3 * k : ℕ) : ℤ) = 3 * (-(k : ℤ) - 1) + 2 by push_cast; ring, n74_j_c2]

lemma n74_j_cQc (k : ℕ) : N74.n74_j_c ((pp : K⸨X⸩) ^ 2) ((3 * k + 1 : ℕ) : ℤ) =
    -pp ^ (12 * k ^ 2 + 8 * k) := by
  rw [show ((3 * k + 1 : ℕ) : ℤ) = 3 * (k : ℤ) + 1 by push_cast; ring, n74_j_c1, n74_j_Qz,
    n74_j_ppz (12 * k ^ 2 + 8 * k) _ (by push_cast; ring)]

lemma n74_j_cQd (k : ℕ) : N74.n74_j_c ((pp : K⸨X⸩) ^ 2) (-1 - ((3 * k + 1 : ℕ) : ℤ)) =
    -pp ^ (12 * k ^ 2 + 16 * k + 4) := by
  rw [show -1 - ((3 * k + 1 : ℕ) : ℤ) = 3 * (-(k : ℤ) - 1) + 1 by push_cast; ring, n74_j_c1,
    n74_j_Qz, n74_j_ppz (12 * k ^ 2 + 16 * k + 4) _ (by push_cast; ring)]

lemma n74_j_cQe (k : ℕ) : N74.n74_j_c ((pp : K⸨X⸩) ^ 2) ((3 * k + 2 : ℕ) : ℤ) = 0 := by
  rw [show ((3 * k + 2 : ℕ) : ℤ) = 3 * (k : ℤ) + 2 by push_cast; ring, n74_j_c2]

lemma n74_j_cQf (k : ℕ) : N74.n74_j_c ((pp : K⸨X⸩) ^ 2) (-1 - ((3 * k + 2 : ℕ) : ℤ)) =
    pp ^ (12 * k ^ 2 + 16 * k + 4) := by
  rw [show -1 - ((3 * k + 2 : ℕ) : ℤ) = 3 * (-(k : ℤ) - 1) by push_cast; ring, n74_j_c0,
    n74_j_Qz, n74_j_ppz (12 * k ^ 2 + 16 * k + 4) _ (by push_cast; ring)]

lemma n74_j_v_c (s : ℤ) : Valued.v (N74.n74_j_c ((pp : K⸨X⸩) ^ 2) s) ≤ 1 := by
  have key : ∀ k : ℤ, Valued.v (((pp : K⸨X⸩) ^ 2) ^ (6 * k ^ 2 + 4 * k)) ≤ 1 := fun k ↦ by
    rw [n74_j_Qz, V61.v_pp_zpow, ← exp_zero, exp_le_exp]
    rcases le_or_gt 0 k with h | h <;> nlinarith
  unfold n74_j_c
  split_ifs
  · exact key _
  · rw [Valuation.map_neg]; exact key _
  · rw [map_zero]; exact zero_le

/-- `Q^{C(m+1,2)}p^b = p^e` for `m² + m + b = e`. -/
lemma n74_j_QC (m b e : ℕ) (h : m ^ 2 + m + b = e) :
    ((pp : K⸨X⸩) ^ 2) ^ ((m + 1).choose 2) * pp ^ b = pp ^ e := by
  rw [← pow_mul, ← pow_add]
  congr 1
  have := n74_i_ch2 m
  linarith

lemma n74_j_sign3 (k : ℕ) : (-1 : K⸨X⸩) ^ (3 * k) = (-1) ^ k := by
  rw [pow_mul]; norm_num

lemma n74_j_one_sub_Q : (1 : K⸨X⸩) - pp ^ 2 ≠ 0 := fun h ↦ by
  have := n74_i_v1Q (K := K); rw [h, map_zero] at this; exact zero_ne_one this

/-- The terms `(−1)^r Q^{C(r+1,2)}(c(r) + c(−1−r))`, three at a time. -/
lemma n74_j_blockM (k : ℕ) :
    ((-1) ^ (3 * k) * ((pp : K⸨X⸩) ^ 2) ^ ((3 * k + 1).choose 2) *
        (N74.n74_j_c (pp ^ 2) ((3 * k : ℕ) : ℤ) + N74.n74_j_c (pp ^ 2) (-1 - ((3 * k : ℕ) : ℤ))) +
      (-1) ^ (3 * k + 1) * ((pp : K⸨X⸩) ^ 2) ^ ((3 * k + 1 + 1).choose 2) *
        (N74.n74_j_c (pp ^ 2) ((3 * k + 1 : ℕ) : ℤ) +
          N74.n74_j_c (pp ^ 2) (-1 - ((3 * k + 1 : ℕ) : ℤ))) +
      (-1) ^ (3 * k + 2) * ((pp : K⸨X⸩) ^ 2) ^ ((3 * k + 2 + 1).choose 2) *
        (N74.n74_j_c (pp ^ 2) ((3 * k + 2 : ℕ) : ℤ) +
          N74.n74_j_c (pp ^ 2) (-1 - ((3 * k + 2 : ℕ) : ℤ)))) * pp =
    (-1) ^ k * (pp ^ (21 * k ^ 2 + 11 * k + 1) + pp ^ (21 * k ^ 2 + 17 * k + 3) +
      pp ^ (21 * k ^ 2 + 25 * k + 7) + pp ^ (21 * k ^ 2 + 31 * k + 11)) := by
  rw [n74_j_cQa, n74_j_cQb, n74_j_cQc, n74_j_cQd, n74_j_cQe, n74_j_cQf,
    pow_succ (-1 : K⸨X⸩) (3 * k), pow_add (-1 : K⸨X⸩) (3 * k) 2, n74_j_sign3]
  have e1 := n74_j_QC (K := K) (3 * k) (12 * k ^ 2 + 8 * k) (21 * k ^ 2 + 11 * k) (by ring)
  have e2 := n74_j_QC (K := K) (3 * k + 1) (12 * k ^ 2 + 8 * k) (21 * k ^ 2 + 17 * k + 2)
    (by ring)
  have e3 := n74_j_QC (K := K) (3 * k + 1) (12 * k ^ 2 + 16 * k + 4) (21 * k ^ 2 + 25 * k + 6)
    (by ring)
  have e4 := n74_j_QC (K := K) (3 * k + 2) (12 * k ^ 2 + 16 * k + 4)
    (21 * k ^ 2 + 31 * k + 10) (by ring)
  have f1 : (pp : K⸨X⸩) ^ (21 * k ^ 2 + 11 * k + 1) = pp ^ (21 * k ^ 2 + 11 * k) * pp :=
    pow_succ _ _
  have f2 : (pp : K⸨X⸩) ^ (21 * k ^ 2 + 17 * k + 3) = pp ^ (21 * k ^ 2 + 17 * k + 2) * pp :=
    pow_succ _ _
  have f3 : (pp : K⸨X⸩) ^ (21 * k ^ 2 + 25 * k + 7) = pp ^ (21 * k ^ 2 + 25 * k + 6) * pp :=
    pow_succ _ _
  have f4 : (pp : K⸨X⸩) ^ (21 * k ^ 2 + 31 * k + 11) = pp ^ (21 * k ^ 2 + 31 * k + 10) * pp :=
    pow_succ _ _
  rw [f1, f2, f3, f4]
  linear_combination (-1 : K⸨X⸩) ^ k * pp * (e1 + e2 + e3 + e4)

/-- **Observation M21 (v113), `β₋`**:
`β₋ = Σ_{j≥0} (−1)ʲ(p^{21j²+11j+1} + p^{21j²+17j+3} + p^{21j²+25j+7} + p^{21j²+31j+11})`,
the series converging.

Scope: formal, in `K⸨X⸩` over any field `K` with `p = X` (`pp`), sums unordered in the `X`-adic
topology; the addendum's `|p| < 1` (and its check to `p²⁴⁰`) is not restated, the analytic version
follows by absolute convergence (not formalised). Proved via a Bailey pair relative to `Q = p²`
(`MockTheta/N74JPair.lean`) and Bailey's lemma; no deviating hypotheses.
[formalises: v113 Observation M21 (β₋)] -/
theorem n74_j_beta_minus :
    Summable (fun j : ℕ ↦ (-1 : K⸨X⸩) ^ j * (pp ^ (21 * j ^ 2 + 11 * j + 1) +
      pp ^ (21 * j ^ 2 + 17 * j + 3) + pp ^ (21 * j ^ 2 + 25 * j + 7) +
        pp ^ (21 * j ^ 2 + 31 * j + 11))) ∧
    V113.ve_β (-1 : K⸨X⸩) = ∑' j : ℕ, (-1 : K⸨X⸩) ^ j * (pp ^ (21 * j ^ 2 + 11 * j + 1) +
      pp ^ (21 * j ^ 2 + 17 * j + 3) + pp ^ (21 * j ^ 2 + 25 * j + 7) +
        pp ^ (21 * j ^ 2 + 31 * j + 11)) := by
  have hQ0 : ((pp : K⸨X⸩) ^ 2) ≠ 0 := pow_ne_zero _ pp_ne_zero
  have h1Q := n74_j_one_sub_Q (K := K)
  obtain ⟨S, h1, h2⟩ := n74_i_transferQ (K := K)
    (α := fun r ↦ (N74.n74_j_c ((pp : K⸨X⸩) ^ 2) r + N74.n74_j_c (pp ^ 2) (-1 - r)) /
      (1 - pp ^ 2))
    (β := fun n ↦ ((pp : K⸨X⸩) ^ 2) ^ n / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_(2 * n + 1))
    (fun n ↦ n74_j_bailey_q hQ0 n74_i_PQ_ne n)
    (fun r ↦ by
      rw [map_div₀, n74_i_v1Q, div_one]
      exact Valuation.map_add_le _ (n74_j_v_c _) (n74_j_v_c _))
  have hb := (n74_j_blocks h2).mul_right (pp : K⸨X⸩)
  have hT : HasSum (fun j : ℕ ↦ (-1 : K⸨X⸩) ^ j * (pp ^ (21 * j ^ 2 + 11 * j + 1) +
      pp ^ (21 * j ^ 2 + 17 * j + 3) + pp ^ (21 * j ^ 2 + 25 * j + 7) +
        pp ^ (21 * j ^ 2 + 31 * j + 11))) (S * pp) := by
    refine hb.congr_fun fun k ↦ ?_
    rw [← n74_j_blockM]
    push_cast
    field_simp
  refine ⟨hT.summable, ?_⟩
  rw [hT.tsum_eq, V113.ve_β]
  refine (h1.mul_right (pp : K⸨X⸩)).tsum_eq ▸ (tsum_congr fun n ↦ ?_)
  have h4 := n74_i_PQ_ne (K := K) (2 * n + 1)
  rw [V113.ve_βt, neg_neg, one_mul, ← pow_mul,
    show 2 * (n + 1).choose 2 = n ^ 2 + n from n74_i_ch2 n, ← pow_mul]
  field_simp
  ring

end MockTheta.N74
