module

public import MockTheta.LemmaP14
public import MockTheta.ForMathlib.GaussAlternating
import Mathlib.Tactic

/-!
# Theorem 42 (v60): (I3), the tail series with the denominators `1 − p^{2k+1}`

  `−Σ_{n≥0} p^{−n(n+1)/2}·Σ_{m>n} (−1)^m p^{m²}/(p²;p²)_m
      = (p;p²)∞·Σ_{k≥0} p^{2k²+3k+1}/((p²;p²)_k·(1 − p^{2k+1}))`,

in the field of Laurent series in `p` (with the `X`-adic topology; the inner sum is written as a
sum over all `m` of `if n < m then … else 0`, and `n(n+1)/2 = (n+1).choose 2`). The proof is
v60's: sum over `n` first, which gives `−Σ_m (−1)^m p^{m(m+1)/2} w_m/(p²;p²)_m` with
`w_m = Σ_{n<m} p^{m(m−1)/2 − n(n+1)/2}`; then Lemma P14 with `c_m = (−1)^{m−1} w_m`, the finite
identity `G_{N+1} = Σ_m [N; m](−1)^m` (from `w_{m+1} = 1 + p^m w_m`), Gauss's identity, and
Euler's `(−p;p)∞·(p;p²)∞ = 1`. The analytic statement for `|p| < 1` is not formalised.
-/

open Finset Filter WithZero
open scoped QTheory LaurentSeries

@[expose] public section

namespace MockTheta.PropN

open Theorem31

variable {K : Type*} [Field K]

/-! ## Finite parts -/

section Finite

variable {R : Type*} [CommRing R] (q : R)

lemma choose_two_succ (m : ℕ) : (m + 1).choose 2 = m.choose 2 + m := by
  rw [Nat.choose_succ_succ', Nat.choose_one_right, add_comm]

/-- `w_m = Σ_{n<m} q^{m(m−1)/2 − n(n+1)/2}`. -/
def wT (m : ℕ) : R := ∑ n ∈ range m, q ^ (m.choose 2 - (n + 1).choose 2)

lemma wT_succ (m : ℕ) : wT q (m + 1) = q ^ m * wT q m + 1 := by
  rw [wT, sum_range_succ, wT, mul_sum, Nat.sub_self, pow_zero]
  congr 1
  refine sum_congr rfl fun n hn ↦ ?_
  have h1 : (n + 1).choose 2 ≤ m.choose 2 :=
    Nat.choose_le_choose 2 (Nat.succ_le_of_lt (mem_range.mp hn))
  rw [← pow_add, choose_two_succ m]
  congr 1
  omega

/-- `G_N = Σ_{m≤N} [N; m]·(−1)^{m−1} w_m`. -/
def GT (N : ℕ) : R := ∑ m ∈ range (N + 1), qChoose q N m * (-(-1) ^ m * wT q m)

lemma GT_zero : GT q 0 = 0 := by simp [GT, wT]

/-- The finite identity of v60: `G_{N+1} = Σ_m [N; m](−1)^m`. -/
lemma GT_succ (N : ℕ) : GT q (N + 1) = qChooseAltSum q N := by
  rw [GT, sum_qChoose_succ_mul, qChooseAltSum]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [wT_succ]
  ring

end Finite

/-! ## Euler's `(−p;p)∞ (p;p²)∞ = 1` -/

lemma isTopNil_pp_sq : IsTopologicallyNilpotent ((pp : K⸨X⸩) ^ 2) := by
  refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  rw [← pow_mul, v_pp_pow, exp_le_exp]
  push_cast
  omega

lemma euler_odd : ((-pp : K⸨X⸩); pp)_∞ * ((pp : K⸨X⸩); pp ^ 2)_∞ = 1 := by
  have hq : IsTopologicallyNilpotent (pp : K⸨X⸩) :=
    LaurentSeries.isTopologicallyNilpotent_single_one
  have hq2 := isTopNil_pp_sq (K := K)
  have e1 : ((-pp : K⸨X⸩); pp)_∞ * ((pp : K⸨X⸩); pp)_∞ = ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ := by
    rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq2,
      ← (multipliable_one_sub_mul_pow hq).tprod_mul (multipliable_one_sub_mul_pow hq)]
    exact tprod_congr fun i ↦ by ring
  have e2 : ((pp : K⸨X⸩); pp)_∞ = ((pp : K⸨X⸩); pp ^ 2)_∞ * ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ := by
    have he : Multipliable fun k : ℕ ↦ 1 - (pp : K⸨X⸩) * pp ^ (2 * k) :=
      (multipliable_one_sub_mul_pow hq2 (a := pp)).congr fun k ↦ by rw [pow_mul]
    have ho : Multipliable fun k : ℕ ↦ 1 - (pp : K⸨X⸩) * pp ^ (2 * k + 1) :=
      (multipliable_one_sub_mul_pow hq2 (a := pp ^ 2)).congr fun k ↦ by ring
    rw [qPochhammerInf_eq_tprod hq, qPochhammerInf_eq_tprod hq2, qPochhammerInf_eq_tprod hq2,
      ← tprod_even_mul_odd (f := fun i ↦ 1 - (pp : K⸨X⸩) * pp ^ i) he ho]
    congr 1 <;> exact tprod_congr fun i ↦ by ring
  have hne : ((pp : K⸨X⸩) ^ 2; pp ^ 2)_∞ ≠ 0 := (isUnit_qPochhammerInf hq2 hq2).ne_zero
  refine mul_right_cancel₀ hne ?_
  rw [one_mul, mul_assoc, ← e2, e1]

/-! ## Theorem 42 -/

lemma v_pp_sq_lt_one : Valued.v ((pp : K⸨X⸩) ^ 2) < 1 := by
  rw [v_pp_pow, ← exp_zero, exp_lt_exp]; norm_num

lemma qPoch_odd (p : K⸨X⸩) (j : ℕ) :
    (p; p)_(2 * j + 1) = (p; p ^ 2)_j * (1 - p ^ (2 * j + 1)) * (p ^ 2; p ^ 2)_j := by
  induction j with
  | zero => simp [qPochhammer_succ', qPochhammer_zero]
  | succ j ih =>
    rw [show 2 * (j + 1) + 1 = 2 * j + 1 + 1 + 1 by ring, qPochhammer_succ', qPochhammer_succ',
      ih, qPochhammer_succ', qPochhammer_succ']
    ring

lemma choose_two_add_choose_two_succ (m : ℕ) : m.choose 2 + (m + 1).choose 2 = m ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [choose_two_succ (m + 1), choose_two_succ m] at *
    nlinarith [ih]

/-- **Theorem 42** (v60), the identity (I3) of v59 (in the base `p = −t`).

Scope: Laurent series in `p` over a field `K` (`X`-adic topology), the inner sum over `m > n`
written with an `if`; no hypotheses beyond the addendum's; the analytic statement for complex
`|p| < 1` follows by absolute convergence; not formalised.

[formalises: v60 Theorem 42] -/
theorem theorem42 :
    -∑' n : ℕ, (pp : K⸨X⸩) ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) *
        ∑' m : ℕ, (if n < m then (-1) ^ m * pp ^ (m ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m else 0) =
      ((pp : K⸨X⸩); pp ^ 2)_∞ *
        ∑' k : ℕ, pp ^ (2 * k ^ 2 + 3 * k + 1) /
          (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1))) := by
  have hp0 := pp_ne_zero (K := K)
  have hp1 : Valued.v (pp : K⸨X⸩) ≤ 1 := v_pp_lt_one.le
  have hp2 := v_pp_sq_lt_one (K := K)
  have hQ : ∀ m, ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m ≠ 0 := qPoch_ne_zero' hp2 hp2.le
  have hQv : ∀ m, Valued.v (((pp : K⸨X⸩) ^ 2; pp ^ 2)_m) = 1 := v_qPoch hp2 hp2.le
  -- the double family
  set F : ℕ × ℕ → K⸨X⸩ := fun x ↦ if x.1 < x.2 then (-1) ^ x.2 *
      pp ^ (x.2.choose 2 - (x.1 + 1).choose 2 + (x.2 + 1).choose 2) /
        ((pp : K⸨X⸩) ^ 2; pp ^ 2)_x.2 else 0 with hF
  have hexp : ∀ n m : ℕ, n < m → (pp : K⸨X⸩) ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) * pp ^ (m ^ 2) =
      pp ^ (m.choose 2 - (n + 1).choose 2 + (m + 1).choose 2) := by
    intro n m h
    have h1 : (n + 1).choose 2 ≤ m.choose 2 := Nat.choose_le_choose 2 h
    have h2 := congrArg (Nat.cast : ℕ → ℤ) (choose_two_add_choose_two_succ m)
    push_cast at h2
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hp0]
    congr 1
    push_cast [Nat.cast_sub h1]
    linarith
  have hvF : ∀ x : ℕ × ℕ, Valued.v (F x) ≤ exp (-(x.2 : ℤ)) := by
    intro x
    rw [hF]
    dsimp only
    split_ifs with h
    · rw [map_div₀, map_mul, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, hQv,
        div_one, v_pp_pow, exp_le_exp, neg_le_neg_iff]
      have := choose_two_succ x.2
      push_cast
      omega
    · simp
  have hD : Summable F := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | x.1 + x.2 < 2 * D.toNat}.Finite :=
      ((Set.finite_Iio (2 * D.toNat)).prod (Set.finite_Iio (2 * D.toNat))).subset fun x hx ↦ by
        simp only [Set.mem_ofPred_eq] at hx
        simp only [Set.mem_prod, Set.mem_Iio]
        omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    by_cases h : x.1 < x.2
    · refine (hvF x).trans (exp_le_exp.mpr ?_)
      have h3 : D ≤ (D.toNat : ℤ) := Int.self_le_toNat D
      omega
    · simp [hF, h]
  -- columns (`n` fixed) and rows (`m` fixed)
  have hcol : ∀ n : ℕ, HasSum (fun m ↦ F (n, m)) (∑' m, F (n, m)) := fun n ↦
    (LaurentSeries.summable_of_valuation_le 0 fun m ↦ by simpa using hvF (n, m)).hasSum
  have hrow : ∀ m : ℕ, HasSum (fun n ↦ F (n, m)) (∑ n ∈ range m, F (n, m)) := fun m ↦
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by
      rw [mem_range, not_lt] at hn
      simp [hF, not_lt.mpr hn]
  have h1 := hD.hasSum.prod_fiberwise hcol
  have h2 := ((Equiv.prodComm ℕ ℕ).hasSum_iff.mpr hD.hasSum).prod_fiberwise fun m ↦ hrow m
  -- the left side is `Σ_m c_m p^{m(m+1)/2}/(p²;p²)_m`
  set c : ℕ → K⸨X⸩ := fun m ↦ -(-1) ^ m * wT pp m with hc
  have hL : -∑' n : ℕ, (pp : K⸨X⸩) ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) *
        ∑' m : ℕ, (if n < m then (-1) ^ m * pp ^ (m ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m else 0) =
      ∑' m : ℕ, c m * pp ^ ((m + 1).choose 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m := by
    have e1 : ∀ n : ℕ, (pp : K⸨X⸩) ^ (-(((n + 1).choose 2 : ℕ) : ℤ)) *
        ∑' m : ℕ, (if n < m then (-1) ^ m * pp ^ (m ^ 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m else 0) =
        ∑' m, F (n, m) := by
      intro n
      rw [← tsum_mul_left]
      refine tsum_congr fun m ↦ ?_
      rw [hF]
      dsimp only
      split_ifs with h
      · rw [← hexp n m h]; ring
      · rw [mul_zero]
    simp_rw [e1]
    rw [h1.tsum_eq, ← h2.tsum_eq, ← tsum_neg]
    refine tsum_congr fun m ↦ ?_
    rw [hc]
    dsimp only
    rw [wT, mul_sum, sum_mul, sum_div, ← sum_neg_distrib]
    refine sum_congr rfl fun n hn ↦ ?_
    rw [mem_range] at hn
    simp only [hF, hn, ↓reduceIte, pow_add]
    ring
  -- Lemma P14
  have hcv : ∀ m, Valued.v (c m) ≤ 1 := by
    intro m
    rw [hc]
    dsimp only
    rw [map_mul, Valuation.map_neg, map_pow, Valuation.map_neg, map_one, one_pow, one_mul, wT]
    exact Valuation.map_sum_le _ fun n _ ↦ by
      rw [map_pow]; exact pow_le_one₀ zero_le hp1
  have hP := lemmaP14 c hcv
  -- only odd `N` contribute
  have hinj : Function.Injective fun j : ℕ ↦ 2 * j + 1 := fun a b h ↦ by
    simp only at h; omega
  have hz : ∀ N ∉ Set.range (fun j : ℕ ↦ 2 * j + 1), pp ^ ((N + 1).choose 2) *
      (∑ m ∈ range (N + 1), qChoose pp N m * c m) / ((pp : K⸨X⸩); pp)_N = 0 := by
    intro N hN
    have hG : ∑ m ∈ range (N + 1), qChoose pp N m * c m = 0 := by
      change GT pp N = 0
      obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' N
      · rcases j with _ | j
        · exact GT_zero _
        · rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, GT_succ, qChooseAltSum_odd]
      · exact absurd ⟨j, rfl⟩ hN
    rw [hG, mul_zero, zero_div]
  have hP' := (hinj.hasSum_iff hz).mpr hP
  have hR : HasSum (fun k : ℕ ↦ (pp : K⸨X⸩) ^ (2 * k ^ 2 + 3 * k + 1) /
      (((pp : K⸨X⸩) ^ 2; pp ^ 2)_k * (1 - pp ^ (2 * k + 1))))
      (((-pp : K⸨X⸩); pp)_∞ *
        ∑' m, c m * pp ^ ((m + 1).choose 2) / ((pp : K⸨X⸩) ^ 2; pp ^ 2)_m) := by
    convert hP' using 2 with j
    simp only [Function.comp_apply]
    have hG : ∑ m ∈ range (2 * j + 1 + 1), qChoose pp (2 * j + 1) m * c m = (pp; pp ^ 2)_j := by
      change GT pp (2 * j + 1) = _
      rw [GT_succ, qChooseAltSum_even]
    have hO : ((pp : K⸨X⸩); pp ^ 2)_j ≠ 0 := qPoch_ne_zero' v_pp_lt_one hp2.le j
    have h1 : (1 : K⸨X⸩) - pp ^ (2 * j + 1) ≠ 0 := by
      intro h
      have := v_one_sub_lt (y := (pp : K⸨X⸩) ^ (2 * j + 1)) (by
        rw [v_pp_pow, ← exp_zero, exp_lt_exp]; omega)
      rw [h, map_zero] at this
      exact zero_ne_one this
    have hc2 : (2 * j + 1 + 1).choose 2 = 2 * j ^ 2 + 3 * j + 1 := by
      rw [choose_two_succ, Nat.choose_two_right]
      have : (2 * j + 1) * (2 * j + 1 - 1) / 2 = 2 * j ^ 2 + j := by
        rw [show (2 * j + 1) * (2 * j + 1 - 1) = 2 * (2 * j ^ 2 + j) by
          rw [Nat.add_sub_cancel]; ring]
        omega
      omega
    rw [hG, qPoch_odd, hc2]
    have := hQ j
    field_simp
  rw [hL, hR.tsum_eq, ← mul_assoc, mul_comm ((pp : K⸨X⸩); pp ^ 2)_∞, euler_odd, one_mul]

end MockTheta.PropN
