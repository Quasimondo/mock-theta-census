module

public import MockTheta.V92T94
public import QSeries.Identities.Theta
import Mathlib.Tactic

/-!
# v92 Theorem 95: forms of `𝔐`

Setting of `MockTheta/V85T86.lean` and `MockTheta/V92T94.lean`: `Q = X⁴` in `K⸨X⸩`,
`𝔐 = (Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1}` (`ve_M`). Notation of v92:
`h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j` (`ve_h`), `D_j = Σ_{A,B>j} Q^{AB}` (`ve_Dj`).
-/

open Finset PowerSeries Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.V92

open MockTheta.Theorem31 MockTheta.V85

variable {K : Type*} [Field K]

/-- `h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j`. -/
noncomputable def ve_h (j : ℕ) : K⸨X⸩ :=
  (-1) ^ j * (ve_Q ^ ((j + 1).choose 2))⁻¹ / (ve_Q; ve_Q)_j

/-- `D_j = Σ_{A,B>j} Q^{AB}`, written with `A = a + 1 + j`, `B = b + 1 + j`. -/
noncomputable def ve_Dj (j : ℕ) : K⸨X⸩ :=
  ∑' p : ℕ × ℕ, ve_Q ^ ((p.1 + 1 + j) * (p.2 + 1 + j))

/-- The terms `h_j·Q^{(a+1+j)(b+1+j)}` of the triple series. -/
noncomputable def ve_t3 (x : (ℕ × ℕ) × ℕ) : K⸨X⸩ :=
  ve_h x.2 * ve_Q ^ ((x.1.1 + 1 + x.2) * (x.1.2 + 1 + x.2))

lemma ve_choose_le (a b j : ℕ) :
    a + b + j + (j + 1).choose 2 ≤ (a + 1 + j) * (b + 1 + j) := by
  have : 2 * (j + 1).choose 2 = (j + 1) * j := by
    induction j with
    | zero => rfl
    | succ j ih => rw [Nat.choose_succ_succ', Nat.choose_one_right]; nlinarith
  nlinarith

lemma ve_v_t3 (x : (ℕ × ℕ) × ℕ) :
    Valued.v (ve_t3 (K := K) x) ≤ exp (-((x.1.1 + x.1.2 + x.2 : ℕ) : ℤ)) := by
  have hc := ve_choose_le x.1.1 x.1.2 x.2
  have hv : Valued.v ((-1 : K⸨X⸩) ^ x.2) = 1 := by simp
  rw [ve_t3, ve_h, map_mul, map_div₀, map_mul, map_inv₀, v_qPoch, div_one, hv, one_mul,
    ← pow_mul, ← pow_mul, v_pp_pow, v_pp_pow, ← exp_neg, ← exp_add, exp_le_exp]
  push_cast
  have := (by exact_mod_cast hc : ((x.1.1 + x.1.2 + x.2 : ℕ) : ℤ) + ((x.2 + 1).choose 2 : ℕ) ≤
    (((x.1.1 + 1 + x.2) * (x.1.2 + 1 + x.2) : ℕ) : ℤ))
  push_cast at this
  nlinarith

lemma ve_summable_t3 : Summable (ve_t3 (K := K)) := by
  refine QSeries.Identities.summable_of_valuation_le_exp (fun x ↦ x.1.1 + x.1.2 + x.2) ?_ ve_v_t3
  rw [tendsto_atTop]
  intro D
  have hfin : ((Set.Iic D ×ˢ Set.Iic D) ×ˢ Set.Iic D : Set ((ℕ × ℕ) × ℕ)).Finite :=
    ((Set.finite_Iic D).prod (Set.finite_Iic D)).prod (Set.finite_Iic D)
  filter_upwards [hfin.eventually_cofinite_notMem] with x hx
  simp only [Set.mem_prod, Set.mem_Iic, not_and_or, not_le] at hx
  omega

/-- Euler: `(Q)∞·Q^{ab}/(Q)_{a+b−1} = Σ_j h_j Q^{(a+j)(b+j)}`. -/
lemma ve_hasSum_row (p : ℕ × ℕ) :
    HasSum (fun j ↦ ve_t3 (K := K) (p, j)) (ve_E * ve_g p) := by
  have hq := ve_tn (K := K)
  have hqa : IsTopologicallyNilpotent ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2)) :=
    QSeries.Identities.isTopologicallyNilpotent_of_valuation_le
      (by rw [← pow_mul, v_pp_pow, exp_le_exp]; omega)
  have h := (hasSum_qPochhammerInf ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2)) hq).mul_left
    (ve_Q ^ ((p.1 + 1) * (p.2 + 1)))
  have hE : (ve_E : K⸨X⸩) = (ve_Q; ve_Q)_(p.1 + p.2 + 1) *
      ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2); ve_Q)_∞ := by
    change ((ve_Q : K⸨X⸩); ve_Q)_∞ = _
    rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (p.1 + p.2 + 1) hq, ← pow_succ']
  have hne := qPoch_ne_zero (K := K) (p.1 + p.2 + 1)
  rw [show ve_E * ve_g p = ve_Q ^ ((p.1 + 1) * (p.2 + 1)) *
      ((ve_Q : K⸨X⸩) ^ (p.1 + p.2 + 2); ve_Q)_∞ by
    rw [hE, ve_g]; field_simp]
  refine h.congr_fun fun k ↦ ?_
  have hk := qPoch_ne_zero (K := K) k
  rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr hk).bInv_eq_inv_unit]
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val, ve_t3, ve_h]
  have h1 : (k + 1).choose 2 = k.choose 2 + k := by
    rw [Nat.choose_succ_succ', Nat.choose_one_right]; ring
  have h2 := ve_two_choose k
  have he : (ve_Q : K⸨X⸩) ^ ((p.1 + 1 + k) * (p.2 + 1 + k)) = ve_Q ^ ((p.1 + 1) * (p.2 + 1)) *
      (ve_Q ^ (p.1 + p.2 + 2)) ^ k * ve_Q ^ k.choose 2 * ve_Q ^ ((k + 1).choose 2) := by
    simp only [← pow_mul, ← pow_add]; congr 1; nlinarith
  have hQ : (ve_Q : K⸨X⸩) ^ ((k + 1).choose 2) ≠ 0 := pow_ne_zero _ ve_pp4_ne
  rw [he, neg_pow]
  field_simp
  rw [neg_pow]
  ring

lemma ve_summable_Dj (j : ℕ) :
    Summable (fun p : ℕ × ℕ ↦ (ve_Q : K⸨X⸩) ^ ((p.1 + 1 + j) * (p.2 + 1 + j))) :=
  ve_summable_prod fun p ↦ by
    rw [← pow_mul, v_pp_pow, exp_le_exp]; push_cast; nlinarith

lemma ve_tsum_t3 : ∑' x, ve_t3 (K := K) x = ve_M := by
  have hA := (ve_summable_t3 (K := K)).hasSum.prod_fiberwise fun p ↦ ve_hasSum_row p
  rw [ve_M, ← tsum_mul_left]
  exact hA.tsum_eq.symm ▸ rfl

/-- **Theorem 95 (iii)** (v92): `𝔐 = Σ_{j≥0} h_j·D_j`, `h_j = (−1)ʲQ^{−j(j+1)/2}/(Q)_j`,
`D_j = Σ_{A,B>j} Q^{AB}`.

Scope: in `K⸨X⸩`, `Q = X⁴`; the sums are `X`-adic; `D_j` is `ve_Dj` (with `A = a + 1 + j`,
`B = b + 1 + j`, `a, b ≥ 0`).

[formalises: v92 Theorem 95 (iii)] -/
theorem theorem95_iii : HasSum (fun j ↦ ve_h j * ve_Dj j) (ve_M : K⸨X⸩) := by
  have hsw := (Equiv.prodComm ℕ (ℕ × ℕ)).hasSum_iff.mpr (ve_summable_t3 (K := K)).hasSum
  rw [ve_tsum_t3] at hsw
  refine hsw.prod_fiberwise fun j ↦ ?_
  exact ((ve_summable_Dj j).hasSum.mul_left (ve_h j))

end MockTheta.V92
