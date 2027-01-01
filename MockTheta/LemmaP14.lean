module

public import MockTheta.PropN
import Mathlib.Tactic

/-!
# Lemma P14 (v60)

`(−p;p)∞·Σ_{m≥0} c_m p^{m(m+1)/2}/(p²;p²)_m = Σ_{N≥0} p^{N(N+1)/2} G_N/(p;p)_N` with
`G_N = Σ_{m≤N} [N; m]·c_m`, for coefficients `c_m` with `v(c_m) ≤ 1` (the formal counterpart
of v60's `|c_m| ≤ C·K^m`), in the field of Laurent series in `p` with the `X`-adic topology.
The proof is v60's: `(p²;p²)_m = (p;p)_m(−p;p)_m`, Euler's identity for `(−p^{m+1};p)∞`, and the
regrouping of the double sum by `N = m + k`.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.PropN

open Theorem31

variable {K : Type*} [Field K]

lemma qPoch_sq (p : K⸨X⸩) (m : ℕ) : (p ^ 2; p ^ 2)_m = (p; p)_m * (-p; p)_m := by
  induction m with
  | zero => simp [qPochhammer_zero]
  | succ m ih =>
    rw [qPochhammer_succ', qPochhammer_succ', qPochhammer_succ', ih]
    ring

/-- **Lemma P14** (v60).

Scope: Laurent series in `p` over a field `K` (`X`-adic topology); the hypothesis `|c_m| ≤
C·K^m` is replaced by `v(c_m) ≤ 1` (no negative powers of `p` in `c_m`); the analytic statement
for complex `|p| < 1` follows by absolute convergence; not formalised.

[formalises: v60 Lemma P14 (formal series, bounded coefficients)] -/
theorem lemmaP14 (c : ℕ → K⸨X⸩) (hc : ∀ m, Valued.v (c m) ≤ 1) :
    HasSum (fun N : ℕ ↦ pp ^ ((N + 1).choose 2) *
        (∑ m ∈ range (N + 1), qChoose pp N m * c m) / (pp; pp)_N)
      ((-pp; pp)_∞ * ∑' m : ℕ, c m * pp ^ ((m + 1).choose 2) / (pp ^ 2; pp ^ 2)_m) := by
  have hq : IsTopologicallyNilpotent (pp : K⸨X⸩) :=
    LaurentSeries.isTopologicallyNilpotent_single_one
  have hp1 : Valued.v (pp : K⸨X⸩) ≤ 1 := v_pp_lt_one.le
  have hnp : Valued.v (-pp : K⸨X⸩) < 1 := by rw [Valuation.map_neg]; exact v_pp_lt_one
  have hP : ∀ k, ((pp : K⸨X⸩); pp)_k ≠ 0 := qPoch_ne_zero' v_pp_lt_one hp1
  have hM : ∀ k, ((-pp : K⸨X⸩); pp)_k ≠ 0 := qPoch_ne_zero' hnp hp1
  have hch : ∀ m, (m + 1).choose 2 = m.choose 2 + m := fun m ↦ by
    rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]
  set A := ((-pp : K⸨X⸩); pp)_∞
  set f : ℕ × ℕ → K⸨X⸩ := fun x ↦
    c x.1 * pp ^ ((x.1 + x.2 + 1).choose 2) / ((pp; pp)_x.1 * (pp; pp)_x.2) with hf
  have hvf : ∀ x : ℕ × ℕ, Valued.v (f x) ≤ exp (-(((x.1 + x.2 + 1).choose 2 : ℕ) : ℤ)) := by
    intro x
    rw [hf, map_div₀, map_mul, map_mul, v_qPoch v_pp_lt_one hp1, v_qPoch v_pp_lt_one hp1,
      mul_one, div_one, map_pow, v_pp, ← exp_nsmul]
    simp only [smul_neg, nsmul_eq_mul, mul_one]
    exact mul_le_of_le_one_left' (hc _)
  -- the double sum is summable
  have hD : Summable f := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < D.toNat}.Finite :=
      ((Set.finite_Iio D.toNat).prod (Set.finite_Iio D.toNat)).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    refine (hvf x).trans (exp_le_exp.mpr ?_)
    have h1 : x.1 + x.2 ≤ (x.1 + x.2 + 1).choose 2 := by rw [hch]; omega
    have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
    have : ((D.toNat : ℕ) : ℤ) ≤ ((x.1 + x.2 + 1).choose 2 : ℕ) := by exact_mod_cast hx.trans h1
    omega
  -- the sums over `k`, by Euler's identity
  have hI : ∀ m : ℕ, HasSum (fun k ↦ f (m, k))
      (A * (c m * pp ^ ((m + 1).choose 2) / (pp ^ 2; pp ^ 2)_m)) := by
    intro m
    have hE := (hasSum_qPochhammerInf_neg (pp * pp ^ m) hq).mul_left
      (c m * pp ^ ((m + 1).choose 2) / (pp; pp)_m)
    have hA : A * (c m * pp ^ ((m + 1).choose 2) / (pp ^ 2; pp ^ 2)_m) =
        c m * pp ^ ((m + 1).choose 2) / (pp; pp)_m * (-(pp * pp ^ m); pp)_∞ := by
      rw [show A = (-pp; pp)_m * (-pp * pp ^ m; pp)_∞ from
        qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf m hq, qPoch_sq, neg_mul]
      have := hM m
      have := hP m
      field_simp
    rw [hA]
    convert hE using 2 with k
    have hk := hP k
    rw [qPochhammerInfInner, bInv_eq_inv hk, hf]
    have e : (m + k + 1).choose 2 = (m + 1).choose 2 + k.choose 2 + (m + 1) * k := by
      clear hE hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [show m + (k + 1) + 1 = (m + k + 1) + 1 by ring, hch (m + k + 1), ih, hch k]
        ring
    simp only
    rw [e, pow_add, pow_add, mul_pow, ← pow_mul]
    have := hP m
    field_simp
    ring
  have h1 := hD.hasSum.prod_fiberwise hI
  have hS : Summable fun m : ℕ ↦ c m * pp ^ ((m + 1).choose 2) / (pp ^ 2; pp ^ 2)_m := by
    refine LaurentSeries.summable_of_valuation_le 0 fun m ↦ ?_
    rw [map_div₀, map_mul, qPoch_sq, map_mul, v_qPoch v_pp_lt_one hp1, v_qPoch hnp hp1, mul_one,
      div_one, map_pow, v_pp, ← exp_nsmul]
    refine (mul_le_of_le_one_left' (hc _)).trans (exp_le_exp.mpr ?_)
    have : m ≤ (m + 1).choose 2 := by rw [hch]; omega
    simp only [smul_neg, nsmul_eq_mul, mul_one, add_zero, neg_le_neg_iff]
    exact_mod_cast this
  rw [(hS.hasSum.mul_left A).unique h1]
  -- regroup by `N = m + k`
  have h2 := HasSum.sigma (HasAntidiagonal.sigmaAntidiagonalEquivProd.hasSum_iff.mpr hD.hasSum)
    fun N ↦ Finset.hasSum (antidiagonal N) fun x ↦ f x
  convert h2 using 2 with N
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun m k ↦ f (m, k)), mul_sum, sum_div]
  refine sum_congr rfl fun m hm ↦ ?_
  rw [mem_range] at hm
  have hmN : m ≤ N := by omega
  rw [hf, qChoose_eq_div (fun k ↦ hP k) hmN]
  simp only
  rw [show m + (N - m) = N by omega]
  have := hP m
  have := hP (N - m)
  have := hP N
  field_simp

end MockTheta.PropN
