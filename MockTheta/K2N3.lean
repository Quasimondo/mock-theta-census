module

public import MockTheta.PropN45
public import QSeries.Identities.ThetaPartialFractions
import Mathlib.Tactic

/-!
# Proposition N (N3) of v28, via identities (I), (II) of v2

Notation of `MockTheta/PropN.lean`: `q = pp`, `M = (−q;q)∞`, `θ₄ = (q;q)∞/(−q;q)∞`,
`f_s* = Σ (−1)ⁿq^{n²+sn}/(−q;q)ₙ`, `R_s = Σ (−1)ⁿq^{n²+sn}/(q;q)ₙ`.

The proof is v2's. The partial fraction expansion
`(q;q)∞/(−xq;q)∞ = Σ_j (−1)^j q^{j(j+1)/2}/((q;q)_j(1 + xq^{j+1}))` holds at `x = qⁿ` for every
`n ∈ ℤ`: it is the limit of the finite identity
`Σ_{j≤N} (−1)^j q^{j(j+1)/2}[N, j]/(1 + xq^{j+1}) = (q;q)_N/(−xq;q)_{N+1}`, proved by induction
on `N` from `[N+1, j+1] = q^{N−j}[N, j] + [N, j+1]`. Summing
`Σ_{n∈ℤ} (−1)ⁿq^{n(n+1)/2+cn}(−q;q)ₙ` with `(−q;q)ₙ = M/(−q^{n+1};q)∞` first over `n` gives
Appell sums `A(−q^k) = (−1)^k A(−1)`, `A(−1) = −½θ₄²`, so the bilateral sum is
`(−1)^c q^{−c}θ₄R_{1−c}/2`; its negative half is `−q^{−c}f_{1−c}*/2`. This gives (II)
`2ψ₁* = f₁* + θ₄R₁` (`c = 0`) and (I) `2ψ₀* = f₀* − θ₄R₀` (`c = 1`), and with (N1), (N2) the
statement (N3).
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.K2N3

open Theorem31 PropN QSeries.Identities

variable {K : Type*} [Field K]

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

lemma k2_pp_ne_zero : (pp : K⸨X⸩) ≠ 0 := by
  intro h; have := v_pp (K := K); rw [h, map_zero] at this; exact exp_ne_zero this.symm

lemma k2_isTopNil : IsTopologicallyNilpotent (pp : K⸨X⸩) :=
  LaurentSeries.isTopologicallyNilpotent_single_one

lemma k2_one_add_ne (h2 : (2 : K) ≠ 0) (k : ℤ) : 1 + (pp : K⸨X⸩) ^ k ≠ 0 :=
  one_add_zpow_ne_zero h2 k2_pp_ne_zero v_pp_lt_one k

/-! ## The finite partial fraction identity -/

/-- `Σ_{j≤N} (−1)^j q^{j(j+1)/2}[N, j]/(1 + q^{n+1}q^j)`. -/
noncomputable def k2_F (N : ℕ) (n : ℤ) : K⸨X⸩ :=
  ∑ j ∈ range (N + 1), (-1) ^ j * pp ^ ((j + 1).choose 2) * qChoose pp N j /
    (1 + pp ^ (n + 1) * pp ^ j)

lemma k2_F_succ (N : ℕ) (n : ℤ) :
    (k2_F (N + 1) n : K⸨X⸩) = k2_F N n - pp ^ (N + 1) * k2_F N (n + 1) := by
  have hp := k2_pp_ne_zero (K := K)
  have e1 : ∀ k : ℕ, (pp : K⸨X⸩) ^ (n + 1) * pp ^ (k + 1) = pp ^ (n + 1 + 1) * pp ^ k := by
    intro k; rw [zpow_add_one₀ hp (n + 1), pow_succ]; ring
  rw [k2_F, sum_range_succ']
  simp only [qChoose_succ_succ', mul_add, add_div, sum_add_distrib]
  have hA : ∑ k ∈ range (N + 1), (-1 : K⸨X⸩) ^ (k + 1) * pp ^ ((k + 1 + 1).choose 2) *
      (pp ^ (N - k) * qChoose pp N k) / (1 + pp ^ (n + 1) * pp ^ (k + 1)) =
      -(pp ^ (N + 1) * k2_F N (n + 1)) := by
    rw [k2_F, mul_sum, ← sum_neg_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hk' : k ≤ N := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have ec : (k + 1 + 1).choose 2 + (N - k) = (k + 1).choose 2 + (N + 1) := by
      have h := Nat.choose_succ_succ (k + 1) 1
      norm_num at h
      omega
    have hpow : (pp : K⸨X⸩) ^ ((k + 1 + 1).choose 2) * pp ^ (N - k) =
        pp ^ ((k + 1).choose 2) * pp ^ (N + 1) := by rw [← pow_add, ← pow_add, ec]
    rw [e1, pow_succ (-1 : K⸨X⸩)]
    linear_combination (-(-1 : K⸨X⸩) ^ k * qChoose pp N k / (1 + pp ^ (n + 1 + 1) * pp ^ k)) *
      hpow
  have hB : ∑ k ∈ range (N + 1), (-1 : K⸨X⸩) ^ (k + 1) * pp ^ ((k + 1 + 1).choose 2) *
      qChoose pp N (k + 1) / (1 + pp ^ (n + 1) * pp ^ (k + 1)) +
      (-1) ^ 0 * pp ^ ((0 + 1).choose 2) * qChoose pp (N + 1) 0 / (1 + pp ^ (n + 1) * pp ^ 0) =
      k2_F N n := by
    conv_rhs => rw [k2_F, sum_range_succ']
    conv_lhs => rw [sum_range_succ, qChoose_eq_zero_of_lt (lt_add_one N)]
    simp
  linear_combination hA + hB

/-- `(−q^{n+1};q)_{N+1}`. -/
noncomputable def k2_P (N : ℕ) (n : ℤ) : K⸨X⸩ := (-(pp ^ (n + 1)); pp)_(N + 1)

lemma k2_P_ne (h2 : (2 : K) ≠ 0) (N : ℕ) (n : ℤ) : (k2_P N n : K⸨X⸩) ≠ 0 := by
  rw [k2_P, qPochhammer]
  refine prod_ne_zero_iff.2 fun i _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add, ← zpow_natCast, ← zpow_add₀ k2_pp_ne_zero]
  exact k2_one_add_ne h2 _

lemma k2_F_eq (h2 : (2 : K) ≠ 0) (N : ℕ) (n : ℤ) :
    (k2_F N n : K⸨X⸩) = (pp; pp)_N / k2_P N n := by
  have hp := k2_pp_ne_zero (K := K)
  induction N generalizing n with
  | zero =>
    simp [k2_F, k2_P, qPochhammer_one]
  | succ N ih =>
    rw [k2_F_succ, ih, ih]
    have h1 : (k2_P (N + 1) n : K⸨X⸩) = k2_P N n * (1 + pp ^ (n + 1) * pp ^ (N + 1)) := by
      rw [k2_P, k2_P, qPochhammer_succ' (n := N + 1)]; ring
    have h3 : (k2_P (N + 1) n : K⸨X⸩) = (1 + pp ^ (n + 1)) * k2_P N (n + 1) := by
      rw [k2_P, k2_P, qPochhammer_succ, zpow_add_one₀ hp (n + 1), neg_mul, sub_neg_eq_add]
    have h4 : ((pp : K⸨X⸩); pp)_(N + 1) = (pp; pp)_N * (1 - pp * pp ^ N) := qPochhammer_succ'
    have hP := k2_P_ne h2 N n
    have hP' := k2_P_ne h2 N (n + 1)
    have hP'' := k2_P_ne h2 (N + 1) n
    rw [eq_div_iff hP'', h4]
    have e1' : ((pp : K⸨X⸩); pp)_N / k2_P N n * k2_P (N + 1) n =
        (pp; pp)_N * (1 + pp ^ (n + 1) * pp ^ (N + 1)) := by
      rw [h1]; field_simp
    have e3' : ((pp : K⸨X⸩); pp)_N / k2_P N (n + 1) * k2_P (N + 1) n =
        (pp; pp)_N * (1 + pp ^ (n + 1)) := by
      rw [h3]; field_simp
    linear_combination e1' - pp ^ (N + 1) * e3'

/-! ## The partial fraction expansion at `x = qⁿ`, `n ∈ ℤ` -/

lemma k2_v_inv_one_add (h2 : (2 : K) ≠ 0) (k : ℤ) : Valued.v ((1 + (pp : K⸨X⸩) ^ k)⁻¹) ≤ 1 := by
  have hp := k2_pp_ne_zero (K := K)
  rw [map_inv₀]
  refine inv_le_one_of_one_le₀ ?_
  rcases lt_trichotomy k 0 with hk | rfl | hk
  · have hv : Valued.v ((pp : K⸨X⸩) ^ (-k)) < 1 := by
      rw [valuation_zpow_of_eq v_pp, ← exp_zero, exp_lt_exp]; omega
    have e : 1 + (pp : K⸨X⸩) ^ k = pp ^ k * (1 + pp ^ (-k)) := by
      rw [mul_add, mul_one, ← zpow_add₀ hp, add_neg_cancel, zpow_zero, add_comm]
    have hv1 : Valued.v (1 + (pp : K⸨X⸩) ^ (-k)) = 1 := by
      rw [← sub_neg_eq_add]; exact v_one_sub_lt (by rwa [Valuation.map_neg])
    rw [e, map_mul, hv1, mul_one, valuation_zpow_of_eq v_pp, ← exp_zero, exp_le_exp]
    omega
  · rw [zpow_zero, show (1 + 1 : K⸨X⸩) = HahnSeries.C (2 : K) by rw [map_ofNat]; norm_num]
    have h : (HahnSeries.C (2 : K) : K⸨X⸩) ≠ 0 := (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
    have hle : ∀ a : K, Valued.v (HahnSeries.C a : K⸨X⸩) ≤ 1 := by
      intro a
      rw [show (HahnSeries.C a : K⸨X⸩) = HahnSeries.ofPowerSeries ℤ K (PowerSeries.C a) by simp]
      exact (LaurentSeries.val_le_one_iff_eq_coe K _).2 ⟨_, rfl⟩
    have h1 : Valued.v (HahnSeries.C (2 : K) : K⸨X⸩) *
        Valued.v (HahnSeries.C (2⁻¹ : K) : K⸨X⸩) = 1 := by
      rw [← map_mul, ← map_mul, mul_inv_cancel₀ h2, map_one, map_one]
    by_contra hlt
    rw [not_le] at hlt
    have := mul_lt_one_of_lt_of_le hlt (hle (2⁻¹ : K))
    rw [h1] at this
    exact lt_irrefl _ this
  · have hv : Valued.v ((pp : K⸨X⸩) ^ k) < 1 := by
      rw [valuation_zpow_of_eq v_pp, ← exp_zero, exp_lt_exp]; omega
    have hv1 : Valued.v (1 + (pp : K⸨X⸩) ^ k) = 1 := by
      rw [← sub_neg_eq_add]; exact v_one_sub_lt (by rwa [Valuation.map_neg])
    rw [hv1]

/-- `v((a; q)_j − 1) ≤ v(a)` for `v(a) < 1`, `v(q) ≤ 1`. -/
lemma k2_v_poch_sub_one {a : K⸨X⸩} (ha : Valued.v a < 1) (j : ℕ) :
    Valued.v ((a; pp)_j - 1) ≤ Valued.v a := by
  induction j with
  | zero => simp [qPochhammer_zero]
  | succ j ih =>
    rw [qPochhammer_succ', show (a; pp)_j * (1 - a * pp ^ j) - 1 =
      ((a; pp)_j - 1) * (1 - a * pp ^ j) + -(a * pp ^ j) by ring]
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, v_one_sub_lt (lt_of_le_of_lt ?_ ha), mul_one]
      · exact ih
      · rw [map_mul, map_pow]
        exact mul_le_of_le_one_right' (pow_le_one₀ zero_le v_pp_lt_one.le)
    · rw [Valuation.map_neg, map_mul, map_pow]
      exact mul_le_of_le_one_right' (pow_le_one₀ zero_le v_pp_lt_one.le)

lemma k2_choose_ge (j : ℕ) : j ≤ (j + 1).choose 2 := by
  have h := Nat.choose_succ_succ j 1
  norm_num at h
  rcases j with _ | j
  · simp
  · have := Nat.choose_succ_succ j 1; norm_num at this; omega

/-- The terms `(−1)^j q^{j(j+1)/2}/((q;q)_j(1 + q^{n+1}q^j))`. -/
noncomputable def k2_w (n : ℤ) (j : ℕ) : K⸨X⸩ :=
  (-1) ^ j * pp ^ ((j + 1).choose 2) / ((pp; pp)_j * (1 + pp ^ (n + 1) * pp ^ j))

lemma k2_den_eq (n : ℤ) (j : ℕ) :
    (1 + (pp : K⸨X⸩) ^ (n + 1) * pp ^ j) = 1 + pp ^ (n + 1 + j) := by
  rw [← zpow_natCast, ← zpow_add₀ k2_pp_ne_zero]

lemma k2_v_w (h2 : (2 : K) ≠ 0) (n : ℤ) (j : ℕ) :
    Valued.v (k2_w n j : K⸨X⸩) ≤ exp (-((j + 1).choose 2 : ℤ)) := by
  rw [k2_w, div_eq_mul_inv, mul_inv, map_mul, map_mul, map_mul, map_pow, Valuation.map_neg,
    map_one, one_pow, one_mul, map_pow, v_pp, map_inv₀, v_qPoch v_pp_lt_one v_pp_lt_one.le,
    inv_one, one_mul, k2_den_eq, ← exp_nsmul]
  refine mul_le_of_le_one_right' (k2_v_inv_one_add h2 _) |>.trans ?_
  simp

lemma k2_summable_w (h2 : (2 : K) ≠ 0) (n : ℤ) : Summable (k2_w (K := K) n) := by
  refine LaurentSeries.summable_of_valuation_le 0 fun j ↦ (k2_v_w h2 n j).trans ?_
  rw [exp_le_exp]
  have := k2_choose_ge j
  omega

/-- `v(u_N(j) − w(j)) ≤ e^{−(N+1)}`, `u_N(j)` the terms of the finite identity. -/
lemma k2_v_diff (h2 : (2 : K) ≠ 0) (N : ℕ) (n : ℤ) (j : ℕ) :
    Valued.v ((if j < N + 1 then (-1) ^ j * pp ^ ((j + 1).choose 2) * qChoose pp N j /
      (1 + pp ^ (n + 1) * pp ^ j) else 0) - k2_w n j : K⸨X⸩) ≤ exp (-((N : ℤ) + 1)) := by
  have hc := k2_choose_ge j
  split_ifs with hj
  · have hjN : j ≤ N := by omega
    have hq0 := qPoch_ne_zero' (v_pp_lt_one (K := K)) v_pp_lt_one.le j
    have hq1 := qPoch_ne_zero' (v_pp_lt_one (K := K)) v_pp_lt_one.le (N - j)
    have hQ : qChoose (pp : K⸨X⸩) N j * (pp; pp)_j = (pp * pp ^ (N - j); pp)_j := by
      have h := qChoose_mul_qPochhammer_mul_qPochhammer (q := (pp : K⸨X⸩)) hjN
      have h' := qPochhammer_add (a := (pp : K⸨X⸩)) (q := pp) (n := j) (k := N - j)
      rw [show j + (N - j) = N by omega] at h'
      rw [h', mul_comm ((pp; pp)_(N - j))] at h
      exact mul_right_cancel₀ hq1 h
    have e : ((-1) ^ j * pp ^ ((j + 1).choose 2) * qChoose pp N j /
        (1 + pp ^ (n + 1) * pp ^ j) - k2_w n j : K⸨X⸩) =
        (-1) ^ j * pp ^ ((j + 1).choose 2) * ((pp * pp ^ (N - j); pp)_j - 1) /
          ((pp; pp)_j * (1 + pp ^ (n + 1) * pp ^ j)) := by
      rw [k2_w, ← hQ]
      have hd := k2_one_add_ne h2 (n + 1 + j)
      rw [← k2_den_eq] at hd
      field_simp
    rw [e, div_eq_mul_inv, mul_inv, map_mul, map_mul, map_mul, map_mul, map_pow,
      Valuation.map_neg, map_one, one_pow, one_mul, map_inv₀, v_qPoch v_pp_lt_one v_pp_lt_one.le,
      inv_one, one_mul, map_pow, v_pp, k2_den_eq]
    have hvv : Valued.v ((pp : K⸨X⸩) * pp ^ (N - j)) = exp (-(((N - j : ℕ) : ℤ) + 1)) := by
      rw [map_mul, map_pow, v_pp, ← exp_nsmul, ← exp_add]
      congr 1
      simp only [smul_neg, nsmul_eq_mul, mul_one]
      ring
    have hv : Valued.v ((pp : K⸨X⸩) * pp ^ (N - j)) < 1 := by
      rw [hvv, ← exp_zero, exp_lt_exp]; omega
    have h3 := k2_v_poch_sub_one hv j
    have h4 := k2_v_inv_one_add h2 (n + 1 + j)
    rw [hvv] at h3
    calc exp (-1) ^ ((j + 1).choose 2) * Valued.v (((pp : K⸨X⸩) * pp ^ (N - j); pp)_j - 1) *
          Valued.v ((1 + (pp : K⸨X⸩) ^ (n + 1 + j))⁻¹)
        ≤ exp (-1) ^ ((j + 1).choose 2) * exp (-(((N - j : ℕ) : ℤ) + 1)) * 1 := by gcongr
      _ ≤ exp (-((N : ℤ) + 1)) := by
        rw [mul_one, ← exp_nsmul, ← exp_add, exp_le_exp]
        simp only [smul_neg, nsmul_eq_mul, mul_one, Nat.cast_sub hjN]
        omega
  · rw [zero_sub, Valuation.map_neg]
    refine (k2_v_w h2 n j).trans ?_
    rw [exp_le_exp]
    omega

lemma k2_poch_ne (h2 : (2 : K) ≠ 0) (m : ℕ) (n : ℤ) : (-((pp : K⸨X⸩) ^ (n + 1)); pp)_m ≠ 0 := by
  rw [qPochhammer]
  refine prod_ne_zero_iff.2 fun i _ ↦ ?_
  rw [neg_mul, sub_neg_eq_add, ← zpow_natCast, ← zpow_add₀ k2_pp_ne_zero]
  exact k2_one_add_ne h2 _

lemma k2_pochInf_ne (h2 : (2 : K) ≠ 0) (n : ℤ) : (-((pp : K⸨X⸩) ^ (n + 1)); pp)_∞ ≠ 0 := by
  have hp := k2_pp_ne_zero (K := K)
  set m := (n + 1).natAbs + 1
  rw [qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf m k2_isTopNil]
  refine mul_ne_zero (k2_poch_ne h2 m n) (IsUnit.ne_zero (isUnit_qPochhammerInf ?_ k2_isTopNil))
  refine isTopologicallyNilpotent_of_valuation_le ?_
  rw [map_mul, Valuation.map_neg, valuation_zpow_of_eq v_pp, map_pow, v_pp, ← exp_nsmul,
    ← exp_add, exp_le_exp]
  simp only [smul_neg, nsmul_eq_mul, mul_one]
  omega

/-- **The partial fraction expansion** at `x = qⁿ`, every `n ∈ ℤ`:
`Σ_j (−1)^j q^{j(j+1)/2}/((q;q)_j(1 + q^{n+1+j})) = (q;q)∞/(−q^{n+1};q)∞`. -/
theorem k2_hasSum_pf (h2 : (2 : K) ≠ 0) (n : ℤ) :
    HasSum (k2_w n) ((pp; pp)_∞ / (-((pp : K⸨X⸩) ^ (n + 1)); pp)_∞) := by
  have hS := (k2_summable_w (K := K) h2 n).hasSum
  set S := ∑' j, k2_w (K := K) n j
  -- the finite sums tend to `S`
  have hu : ∀ N : ℕ, HasSum (fun j ↦ if j < N + 1 then (-1) ^ j * pp ^ ((j + 1).choose 2) *
      qChoose pp N j / (1 + pp ^ (n + 1) * pp ^ j) else (0 : K⸨X⸩)) (k2_F N n) := by
    intro N
    rw [k2_F]
    convert hasSum_sum_of_ne_finset_zero (s := range (N + 1))
      (f := fun j ↦ if j < N + 1 then (-1) ^ j * pp ^ ((j + 1).choose 2) *
        qChoose pp N j / (1 + pp ^ (n + 1) * pp ^ j) else (0 : K⸨X⸩))
      (fun j hj ↦ by rw [mem_range] at hj; simp [hj]) using 1
    all_goals first
      | infer_instance
      | exact sum_congr rfl fun j hj ↦ by rw [mem_range] at hj; simp [hj]
  have hT : Tendsto (fun N : ℕ ↦ (k2_F N n : K⸨X⸩)) atTop (𝓝 S) := by
    have h0 : Tendsto (fun N : ℕ ↦ (k2_F N n : K⸨X⸩) - S) atTop (𝓝 0) := by
      refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
      filter_upwards [eventually_ge_atTop D.toNat] with N hN
      refine (valuation_le_of_hasSum' ((hu N).sub hS) _ fun j ↦ k2_v_diff h2 N n j).trans ?_
      rw [exp_le_exp]
      omega
    simpa using h0.add_const S
  -- the right-hand sides tend to `(q;q)∞/(−q^{n+1};q)∞`
  have hR : Tendsto (fun N : ℕ ↦ (k2_F N n : K⸨X⸩)) atTop
      (𝓝 ((pp; pp)_∞ / (-((pp : K⸨X⸩) ^ (n + 1)); pp)_∞)) := by
    simp only [k2_F_eq h2, k2_P]
    exact (tendsto_qPochhammer_qPochhammerInf k2_isTopNil).div
      ((tendsto_qPochhammer_qPochhammerInf k2_isTopNil).comp (tendsto_add_atTop_nat 1))
      (k2_pochInf_ne h2 n)
  rw [← tendsto_nhds_unique hT hR]
  exact hS

/-! ## Appell sums at `w = −q^k` -/

/-- `A(−1) = −½θ₄²`. -/
noncomputable def k2_A0 : K⸨X⸩ := -((pp; pp)_∞ ^ 2 / (2 * (-pp; pp)_∞ ^ 2))

/-- `A(−q^k) = Σ_m (−1)^m q^{m(m−1)/2}q^{km}/(1 + q^m) = (−1)^k A(−1)`, from
`A(w) + A(wq) = j(w; q)` and `j(−q^k; q) = 0`. -/
lemma k2_hasSum_A (h2 : (2 : K) ≠ 0) (k : ℤ) :
    HasSum (fun m : ℤ ↦ (-1) ^ m * (pp : K⸨X⸩) ^ zChoose2 m * (pp ^ k) ^ m / (1 + pp ^ m))
      ((-1) ^ k * k2_A0) := by
  have hp := k2_pp_ne_zero (K := K)
  have h1 : (-1 : K⸨X⸩) ≠ 0 := by norm_num
  have hθ := fun k ↦ hasSum_thetaCoeff_zpow (K := K) hp k2_isTopNil k
  have hsum : ∀ k : ℤ, ∀ m : ℤ,
      (-1) ^ m * (pp : K⸨X⸩) ^ zChoose2 m * (pp ^ k) ^ m / (1 + pp ^ m) +
        (-1) ^ m * pp ^ zChoose2 m * (pp ^ (k + 1)) ^ m / (1 + pp ^ m) =
      thetaCoeff pp m * (pp ^ k) ^ m := by
    intro k m
    have hd := k2_one_add_ne h2 m
    rw [thetaCoeff, ← zpow_mul, ← zpow_mul, add_mul, one_mul, zpow_add₀ hp]
    field_simp
  induction k using Int.induction_on with
  | zero =>
    simpa [k2_A0] using hasSum_appell_neg_one h2 hp v_pp_lt_one
  | succ k ih =>
    have h := (hθ k).sub ih
    rw [zero_sub] at h
    rw [zpow_add_one₀ h1]
    convert h using 1
    · funext m; rw [← hsum k m]; ring
    · ring
  | pred k ih =>
    have h := (hθ (-(k : ℤ) - 1)).sub ih
    rw [zero_sub] at h
    convert h using 1
    · funext m; rw [← hsum (-(k : ℤ) - 1) m, sub_add_cancel]; ring
    · rw [zpow_sub_one₀ h1]; field_simp

/-- The column sums: `Σ_{n∈ℤ} (−1)ⁿq^{n(n+1)/2+cn}/(1 + q^{n+1}q^j)
= (−1)^{c+1}q^{j(j+1)/2−c(j+1)}A(−1)`. -/
lemma k2_hasSum_col (h2 : (2 : K) ≠ 0) (c j : ℕ) :
    HasSum (fun n : ℤ ↦ (-1) ^ n * (pp : K⸨X⸩) ^ (zTri n + c * n) / (1 + pp ^ (n + 1) * pp ^ j))
      ((-1) ^ (c + 1) * pp ^ (zChoose2 (j + 1) - c * (j + 1)) * k2_A0) := by
  have hp := k2_pp_ne_zero (K := K)
  have h1 : (-1 : K⸨X⸩) ≠ 0 := by norm_num
  set b : ℤ := (j : ℤ) + 1
  have hA := (k2_hasSum_A h2 ((c : ℤ) - j)).mul_left
    ((-1) ^ (j + 1) * (pp : K⸨X⸩) ^ (zChoose2 (j + 1) - c * (j + 1)))
  rw [← (Equiv.addRight b).hasSum_iff] at hA
  convert hA using 1
  · funext n
    simp only [Function.comp_apply, Equiv.coe_addRight]
    have hd := k2_one_add_ne h2 (n + b)
    have e1 : (1 + (pp : K⸨X⸩) ^ (n + 1) * pp ^ j) = 1 + pp ^ (n + b) := by
      rw [← zpow_natCast, ← zpow_add₀ hp]; congr 2; simp only [b]; ring
    have e2 : zTri n + c * n = zChoose2 (n + b) + ((c : ℤ) - j) * (n + b) +
        (zChoose2 (j + 1) - c * (j + 1)) := by
      have := zTri_mul_two n
      have := zChoose2_mul_two (n + b)
      have := zChoose2_mul_two ((j : ℤ) + 1)
      simp only [b] at *
      nlinarith
    have hb' : (-1 : K⸨X⸩) ^ (j + 1) * (-1) ^ b = 1 := by
      rw [show b = ((j + 1 : ℕ) : ℤ) by simp [b], zpow_natCast, ← pow_add, ← two_mul, pow_mul]
      norm_num
    rw [e1, e2, zpow_add₀ hp, zpow_add₀ hp, ← zpow_mul, zpow_add₀ h1 n b]
    linear_combination (-((-1 : K⸨X⸩) ^ n * pp ^ zChoose2 (n + b) *
      pp ^ (((c : ℤ) - j) * (n + b)) * pp ^ (zChoose2 ((j : ℤ) + 1) - c * (j + 1)) /
        (1 + pp ^ (n + b)))) * hb'
  · have hs : (-1 : K⸨X⸩) ^ (j + 1) * (-1) ^ ((c : ℤ) - j) = (-1) ^ (c + 1) := by
      rw [← zpow_natCast, ← zpow_natCast (n := c + 1), ← zpow_add₀ h1]
      congr 1; push_cast; ring
    linear_combination (-((pp : K⸨X⸩) ^ (zChoose2 ((j : ℤ) + 1) - c * (j + 1)) * k2_A0)) * hs

/-! ## The bilateral sum -/

/-- `G_c = Σ_{k≥0} (−1)^k q^{k(k+1)/2+ck}(−q;q)_k` (`ψ₁* = G₀`, `ψ₀* = qG₁`). -/
noncomputable def k2_G (c : ℕ) : K⸨X⸩ :=
  ∑' k : ℕ, (-1) ^ k * pp ^ (zTri k + c * k) * (-pp; pp)_k

/-- `Σ_{m≥0} (−1)^m q^{m(m+1)−c(m+1)}/(−q;q)_m` (`= q^{−c}f*_{1−c}` for `c ≤ 1`). -/
noncomputable def k2_f (c : ℕ) : K⸨X⸩ :=
  ∑' m : ℕ, (-1) ^ m * pp ^ ((m : ℤ) * (m + 1) - c * (m + 1)) / (-pp; pp)_m

/-- `Σ_{j≥0} (−1)^j q^{j(j+1)−c(j+1)}/(q;q)_j` (`= q^{−c}R_{1−c}` for `c ≤ 1`). -/
noncomputable def k2_R (c : ℕ) : K⸨X⸩ :=
  ∑' j : ℕ, (-1) ^ j * pp ^ ((j : ℤ) * (j + 1) - c * (j + 1)) / (pp; pp)_j

lemma k2_v_negpp : Valued.v (-(pp : K⸨X⸩)) < 1 := by
  rw [Valuation.map_neg]; exact v_pp_lt_one

lemma k2_v_sign (k : ℕ) : Valued.v ((-1 : K⸨X⸩) ^ k) = 1 := by
  rw [map_pow, Valuation.map_neg, map_one, one_pow]

lemma k2_v_sign' (k : ℤ) : Valued.v ((-1 : K⸨X⸩) ^ k) = 1 := by
  rw [map_zpow₀, Valuation.map_neg, map_one, one_zpow]

lemma k2_summable_quad {b : ℕ → K⸨X⸩} (hb : ∀ m, Valued.v (b m) = 1) (c : ℕ) :
    Summable (fun m : ℕ ↦ (-1) ^ m * (pp : K⸨X⸩) ^ ((m : ℤ) * (m + 1) - c * (m + 1)) / b m) := by
  refine LaurentSeries.summable_of_valuation_le (((c : ℤ) + 1) ^ 2) fun m ↦ ?_
  rw [map_div₀, map_mul, k2_v_sign, one_mul, hb, div_one, valuation_zpow_of_eq v_pp, exp_le_exp]
  nlinarith [sq_nonneg ((m : ℤ) - c), sq_nonneg (m : ℤ), sq_nonneg (c : ℤ)]

lemma k2_summable_G (c : ℕ) : Summable (fun k : ℕ ↦
    (-1) ^ k * (pp : K⸨X⸩) ^ (zTri k + c * k) * (-pp; pp)_k) := by
  refine LaurentSeries.summable_of_valuation_le 0 fun k ↦ ?_
  rw [map_mul, map_mul, k2_v_sign, one_mul, v_qPoch k2_v_negpp v_pp_lt_one.le, mul_one,
    valuation_zpow_of_eq v_pp, exp_le_exp]
  have := zTri_mul_two (k : ℤ)
  have hk : (0 : ℤ) ≤ (k : ℤ) * ((k : ℤ) - 1) := by
    rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    · exact mul_nonneg (by positivity) (by omega)
  nlinarith

/-- `(−q^{−m};q)_{m+1} = 2q^{−m(m+1)/2}(−q;q)_m`. -/
lemma k2_poch_neg (m : ℕ) : (-((pp : K⸨X⸩) ^ (-(m : ℤ))); pp)_(m + 1) =
    2 * pp ^ (-zTri m) * (-pp; pp)_m := by
  have hp := k2_pp_ne_zero (K := K)
  induction m with
  | zero => simp [qPochhammer_one, zTri]; norm_num
  | succ m ih =>
    rw [qPochhammer_succ, show -((pp : K⸨X⸩) ^ (-((m + 1 : ℕ) : ℤ))) * pp =
      -(pp ^ (-(m : ℤ))) by rw [neg_mul, ← zpow_add_one₀ hp]; congr 2; push_cast; ring, ih,
      qPochhammer_succ']
    have e : zTri ((m + 1 : ℕ) : ℤ) = zTri m + (m + 1) := by
      have h1 := zTri_mul_two ((m + 1 : ℕ) : ℤ)
      have h2 := zTri_mul_two (m : ℤ)
      push_cast at h1 ⊢
      nlinarith
    rw [e, neg_add, zpow_add₀ hp, show (-((m : ℤ) + 1)) = -(((m + 1 : ℕ) : ℤ)) by push_cast; ring,
      zpow_neg, zpow_natCast]
    have h0 : (pp : K⸨X⸩) ^ (m + 1) ≠ 0 := pow_ne_zero _ hp
    field_simp
    ring

lemma k2_zTri_nat (j : ℕ) : zTri (j : ℤ) = ((j + 1).choose 2 : ℕ) := by
  rw [zTri_eq, zChoose2_natCast]
  have h := Nat.choose_succ_succ j 1
  norm_num at h
  rw [h]; push_cast; ring

lemma k2_tendsto_E (c : ℕ) : Tendsto (fun x : ℤ × ℕ ↦ zTri x.1 + c * x.1 + zTri (x.2 : ℤ))
    cofinite atTop := by
  have hF : Tendsto (fun x : ℤ × ℤ ↦ zTri x.1 + c * x.1 + zTri x.2) cofinite atTop := by
    refine tendsto_cofinite_int_prod 2 ((2 * c + 2) ^ 2 + 4) (by norm_num) fun x ↦ ?_
    have h1 := abs_sub_le_sq_add_mul x.1 (2 * c + 1)
    have h2 := abs_sub_le_sq_add_mul x.2 1
    have h3 := zTri_mul_two x.1
    have h4 := zTri_mul_two x.2
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ 2 * c + 1)] at h1
    norm_num at h2
    nlinarith
  have hi : Function.Injective (fun x : ℤ × ℕ ↦ (x.1, (x.2 : ℤ))) := by
    intro x y h
    simp only [Prod.mk.injEq, Nat.cast_inj] at h
    exact Prod.ext h.1 h.2
  exact hF.comp hi.tendsto_cofinite

/-- `e_c(n) = (−1)ⁿq^{n(n+1)/2+cn}`. -/
noncomputable def k2_e (c : ℕ) (n : ℤ) : K⸨X⸩ := (-1) ^ n * pp ^ (zTri n + c * n)

/-- The double family `e_c(n)·(−1)^j q^{j(j+1)/2}/((q;q)_j(1 + q^{n+1+j}))`. -/
noncomputable def k2_fam (c : ℕ) (x : ℤ × ℕ) : K⸨X⸩ := k2_e c x.1 * k2_w x.1 x.2

lemma k2_summable_fam (h2 : (2 : K) ≠ 0) (c : ℕ) : Summable (k2_fam (K := K) c) := by
  refine summable_of_valuation_le_exp_mul (d := 1) le_rfl _ (k2_tendsto_E c) fun x ↦ ?_
  rw [k2_fam, k2_e, map_mul, map_mul, k2_v_sign', one_mul, valuation_zpow_of_eq v_pp]
  calc exp (-(1 * (zTri x.1 + c * x.1))) * Valued.v (k2_w x.1 x.2 : K⸨X⸩)
      ≤ exp (-(1 * (zTri x.1 + c * x.1))) * exp (-((x.2 + 1).choose 2 : ℤ)) := by
        gcongr; exact k2_v_w h2 x.1 x.2
    _ = exp (-(1 * (zTri x.1 + c * x.1 + zTri (x.2 : ℤ)))) := by
        rw [← exp_add, k2_zTri_nat]; congr 1; ring

lemma k2_hasSum_cols (h2 : (2 : K) ≠ 0) (c : ℕ) :
    HasSum (fun n : ℤ ↦ k2_e c n * ((pp; pp)_∞ / (-((pp : K⸨X⸩) ^ (n + 1)); pp)_∞))
      ((-1) ^ (c + 1) * k2_A0 * k2_R c) := by
  have hp := k2_pp_ne_zero (K := K)
  have hs := k2_summable_fam (K := K) h2 c
  have hR := hs.hasSum.prod_fiberwise fun n ↦ (k2_hasSum_pf h2 n).mul_left (k2_e c n)
  have hcol : ∀ j : ℕ, HasSum (fun n : ℤ ↦ k2_fam (K := K) c (n, j))
      ((-1) ^ j * (pp : K⸨X⸩) ^ ((j + 1).choose 2) / (pp; pp)_j *
        ((-1) ^ (c + 1) * pp ^ (zChoose2 ((j : ℤ) + 1) - c * (j + 1)) * k2_A0)) := by
    intro j
    have hq := qPoch_ne_zero' (v_pp_lt_one (K := K)) v_pp_lt_one.le j
    refine ((k2_hasSum_col h2 c j).mul_left
      ((-1) ^ j * (pp : K⸨X⸩) ^ ((j + 1).choose 2) / (pp; pp)_j)).congr_fun fun n ↦ ?_
    have hd := k2_one_add_ne h2 (n + 1 + j)
    rw [← k2_den_eq] at hd
    simp only [k2_fam, k2_e, k2_w]
    field_simp
  have hC := ((Equiv.prodComm ℕ ℤ).hasSum_iff.mpr hs.hasSum).prod_fiberwise hcol
  have hRs : HasSum (fun j : ℕ ↦ (-1) ^ j * (pp : K⸨X⸩) ^ ((j : ℤ) * (j + 1) - c * (j + 1)) /
      (pp; pp)_j) (k2_R c) :=
    (k2_summable_quad (fun m ↦ v_qPoch v_pp_lt_one v_pp_lt_one.le m) c).hasSum
  have hSval : ∑' x, k2_fam (K := K) c x = (-1) ^ (c + 1) * k2_A0 * k2_R c := by
    refine hC.unique ((hRs.mul_left ((-1) ^ (c + 1) * k2_A0)).congr_fun fun j ↦ ?_)
    have hq := qPoch_ne_zero' (v_pp_lt_one (K := K)) v_pp_lt_one.le j
    have ee : (pp : K⸨X⸩) ^ ((j + 1).choose 2) *
        pp ^ (zChoose2 ((j : ℤ) + 1) - c * (j + 1)) = pp ^ ((j : ℤ) * (j + 1) - c * (j + 1)) := by
      rw [← zpow_natCast, ← zpow_add₀ hp]
      congr 1
      have h1 := zChoose2_mul_two ((j : ℤ) + 1)
      have h3 := k2_zTri_nat j
      have h4 := zTri_mul_two (j : ℤ)
      linarith
    rw [← ee]
    field_simp
  rw [← hSval]
  exact hR

lemma k2_hasSum_pos (h2 : (2 : K) ≠ 0) (c : ℕ) :
    HasSum (fun k : ℕ ↦ k2_e c k * (Mq / (-((pp : K⸨X⸩) ^ ((k : ℤ) + 1)); pp)_∞)) (k2_G c) := by
  have hp := k2_pp_ne_zero (K := K)
  refine (k2_summable_G (K := K) c).hasSum.congr_fun fun k ↦ ?_
  have hk := qPoch_ne_zero' (k2_v_negpp (K := K)) v_pp_lt_one.le k
  have hD := k2_pochInf_ne h2 (k : ℤ)
  have eM : (Mq : K⸨X⸩) = (-pp; pp)_k * (-((pp : K⸨X⸩) ^ ((k : ℤ) + 1)); pp)_∞ := by
    rw [Mq, qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf k k2_isTopNil, zpow_add_one₀ hp,
      zpow_natCast]
    congr 2; ring
  rw [k2_e, eM, zpow_natCast]
  field_simp

lemma k2_hasSum_neg (h2 : (2 : K) ≠ 0) (c : ℕ) :
    HasSum (fun m : ℕ ↦ k2_e c (-((m : ℤ) + 1)) *
      (Mq / (-((pp : K⸨X⸩) ^ (-((m : ℤ) + 1) + 1)); pp)_∞)) (-(k2_f c / 2)) := by
  have hp := k2_pp_ne_zero (K := K)
  have h1 : (-1 : K⸨X⸩) ≠ 0 := by norm_num
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  have hM : (Mq : K⸨X⸩) ≠ 0 := Mq_ne_zero
  have hf := (k2_summable_quad (fun m ↦ v_qPoch (k2_v_negpp (K := K)) v_pp_lt_one.le m)
    c).hasSum.div_const 2
  refine hf.neg.congr_fun fun m ↦ ?_
  have hm := qPoch_ne_zero' (k2_v_negpp (K := K)) v_pp_lt_one.le m
  have eD : (-((pp : K⸨X⸩) ^ (-((m : ℤ) + 1) + 1)); pp)_∞ =
      2 * pp ^ (-zTri m) * (-pp; pp)_m * Mq := by
    rw [show -((m : ℤ) + 1) + 1 = -(m : ℤ) by ring,
      qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf (m + 1) k2_isTopNil, k2_poch_neg, Mq]
    congr 2
    rw [neg_mul, ← zpow_natCast, ← zpow_add₀ hp]
    push_cast; ring_nf; simp
  have ez : zTri (-((m : ℤ) + 1)) = zTri m := by
    have := zTri_mul_two (-((m : ℤ) + 1)); have := zTri_mul_two (m : ℤ); nlinarith
  have hs1 : (-1 : K⸨X⸩) ^ (-((m : ℤ) + 1)) = -(-1) ^ m := by
    rw [zpow_neg, zpow_add_one₀ h1, zpow_natCast]
    field_simp
    rw [← pow_mul, mul_comm m 2, pow_mul]
    norm_num
  have ex : (pp : K⸨X⸩) ^ (zTri (-((m : ℤ) + 1)) + c * -((m : ℤ) + 1)) =
      pp ^ ((m : ℤ) * (m + 1) - c * (m + 1)) * pp ^ (-zTri m) := by
    rw [← zpow_add₀ hp, ez]
    congr 1
    have := zTri_mul_two (m : ℤ)
    linarith
  have hz : (pp : K⸨X⸩) ^ (-zTri m) ≠ 0 := zpow_ne_zero _ hp
  rw [k2_e, eD, hs1, ex]
  field_simp

/-- **The bilateral identity**: `2G_c = Σ_m (−1)^m q^{m(m+1)−c(m+1)}/(−q;q)_m
+ (−1)^c θ₄ Σ_j (−1)^j q^{j(j+1)−c(j+1)}/(q;q)_j`, from
`Σ_{n∈ℤ} (−1)ⁿq^{n(n+1)/2+cn}(−q;q)ₙ = (−1)^c θ₄ q^{−c}R_{1−c}/2`. -/
theorem k2_bilateral (h2 : (2 : K) ≠ 0) (c : ℕ) :
    2 * k2_G c = k2_f c + (-1) ^ c * theta4 * k2_R (K := K) c := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  have hP : ((pp : K⸨X⸩); pp)_∞ ≠ 0 := (isUnit_qPochhammerInf k2_isTopNil k2_isTopNil).ne_zero
  have hM : (Mq : K⸨X⸩) ≠ 0 := Mq_ne_zero
  have hH : HasSum (fun n : ℤ ↦ k2_e c n * (Mq / (-((pp : K⸨X⸩) ^ (n + 1)); pp)_∞))
      (Mq / (pp; pp)_∞ * ((-1) ^ (c + 1) * k2_A0 * k2_R c)) := by
    refine ((k2_hasSum_cols h2 c).mul_left (Mq / (pp; pp)_∞)).congr_fun fun n ↦ ?_
    have hD := k2_pochInf_ne h2 n
    field_simp
  have hall := (HasSum.of_nat_of_neg_add_one
    (f := fun n : ℤ ↦ k2_e c n * (Mq / (-((pp : K⸨X⸩) ^ (n + 1)); pp)_∞))
    (k2_hasSum_pos h2 c) (k2_hasSum_neg h2 c)).unique hH
  have hv : (Mq : K⸨X⸩) / (pp; pp)_∞ * ((-1) ^ (c + 1) * k2_A0 * k2_R c) =
      (-1) ^ c * theta4 * k2_R c / 2 := by
    rw [theta4, k2_A0, ← Mq, pow_succ]
    field_simp
  rw [hv] at hall
  have h2inv : (2 : K⸨X⸩) * 2⁻¹ = 1 := mul_inv_cancel₀ h2'
  linear_combination 2 * hall + (theta4 * k2_R c * (-1) ^ c + k2_f c) * h2inv

/-! ## Identities (I), (II) of v2 and (N3) -/

/-- `ψ₀* = Σ_{n≥0} (−1)ⁿq^{(n+1)(n+2)/2}(−q;q)ₙ`. -/
noncomputable def psiStar0 : K⸨X⸩ :=
  ∑' n : ℕ, (-1) ^ n * (pp : K⸨X⸩) ^ ((n + 2).choose 2) * (-pp; pp)_n

lemma k2_G_zero : k2_G (K := K) 0 = psiStar1 := by
  rw [k2_G, psiStar1]
  refine tsum_congr fun k ↦ ?_
  rw [Nat.cast_zero, zero_mul, add_zero, k2_zTri_nat, zpow_natCast]

lemma k2_G_one : (pp : K⸨X⸩) * k2_G 1 = psiStar0 := by
  rw [k2_G, psiStar0, ← tsum_mul_left]
  refine tsum_congr fun k ↦ ?_
  have e : (pp : K⸨X⸩) * pp ^ (zTri k + ((1 : ℕ) : ℤ) * k) = pp ^ ((k + 2).choose 2) := by
    rw [← zpow_one_add₀ k2_pp_ne_zero, ← zpow_natCast]
    congr 1
    have h1 := k2_zTri_nat (k + 1)
    have h3 := zTri_mul_two (k : ℤ)
    have h4 := zTri_mul_two ((k + 1 : ℕ) : ℤ)
    push_cast at h1 h3 h4 ⊢
    linarith
  rw [← e]; ring

lemma k2_f_zero : k2_f (K := K) 0 = fStar 1 := by
  rw [k2_f, fStar]
  refine tsum_congr fun m ↦ ?_
  have e : (pp : K⸨X⸩) ^ ((m : ℤ) * (m + 1) - ((0 : ℕ) : ℤ) * (m + 1)) = pp ^ (m ^ 2 + 1 * m) := by
    rw [← zpow_natCast]; congr 1; push_cast; ring
  rw [e]

lemma k2_R_zero : k2_R (K := K) 0 = Rs 1 := by
  rw [k2_R, Rs]
  refine tsum_congr fun m ↦ ?_
  have e : (pp : K⸨X⸩) ^ ((m : ℤ) * (m + 1) - ((0 : ℕ) : ℤ) * (m + 1)) = pp ^ (m ^ 2 + 1 * m) := by
    rw [← zpow_natCast]; congr 1; push_cast; ring
  rw [e]

lemma k2_f_one : (pp : K⸨X⸩) * k2_f 1 = fStar 0 := by
  rw [k2_f, fStar, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have e : (pp : K⸨X⸩) * pp ^ ((m : ℤ) * (m + 1) - ((1 : ℕ) : ℤ) * (m + 1)) =
      pp ^ (m ^ 2 + 0 * m) := by
    rw [← zpow_one_add₀ k2_pp_ne_zero, ← zpow_natCast]; congr 1; push_cast; ring
  rw [← e]; ring

lemma k2_R_one : (pp : K⸨X⸩) * k2_R 1 = Rs 0 := by
  rw [k2_R, Rs, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  have e : (pp : K⸨X⸩) * pp ^ ((m : ℤ) * (m + 1) - ((1 : ℕ) : ℤ) * (m + 1)) =
      pp ^ (m ^ 2 + 0 * m) := by
    rw [← zpow_one_add₀ k2_pp_ne_zero, ← zpow_natCast]; congr 1; push_cast; ring
  rw [← e]; ring

/-- **Identity (II)** of v2: `2ψ₁* = f₁* + θ₄R₁`.

Scope: Laurent series in `q` over a field `K` with `2 ≠ 0` (`X`-adic topology); `ψ₁*` as
`psiStar1`, `f₁*`, `R₁`, `θ₄` as in `MockTheta/PropN.lean`. (Not a numbered result: identity
(II) of v2 §2, used for Proposition N (N3) of v28.) -/
theorem identity_II (h2 : (2 : K) ≠ 0) :
    2 * psiStar1 (K := K) = fStar 1 + theta4 * Rs 1 := by
  have h := k2_bilateral h2 0
  rw [k2_G_zero, k2_f_zero, k2_R_zero, pow_zero, one_mul] at h
  exact h

/-- **Identity (I)** of v2: `2ψ₀* = f₀* − θ₄R₀`, `ψ₀* = Σ (−1)ⁿq^{(n+1)(n+2)/2}(−q;q)ₙ`.

Scope: Laurent series in `q` over a field `K` with `2 ≠ 0` (`X`-adic topology); `ψ₀*` as
`psiStar0`, `f₀*`, `R₀`, `θ₄` as in `MockTheta/PropN.lean`. (Not a numbered result: identity
(I) of v2 §2, used for Proposition N (N3) of v28.) -/
theorem identity_I (h2 : (2 : K) ≠ 0) :
    2 * psiStar0 (K := K) = fStar 0 - theta4 * Rs 0 := by
  have h := congrArg ((pp : K⸨X⸩) * ·) (k2_bilateral h2 1)
  rw [← k2_G_one, ← k2_f_one, ← k2_R_one]
  linear_combination h

/-- **Proposition N (N3)** (v28): `M·ψ₁*` is the part of (N1) (`s = 1`) with `k` even, and
`M·ψ₀*` is the part of (N1) for `Q₀` (`s = 0`) with `k` odd:
`M·ψ₁* = Σ_{n≥0, k even} (−1)ⁿq^{Q₁(n,k)}/(q;q)ₖ`, `M·ψ₀* = Σ_{n≥0, k odd} (−1)ⁿq^{Q₀(n,k)}/(q;q)ₖ`,
`Q_s(n,k) = n² + sn + nk + k(k+1)/2`.

Scope: Laurent series in `q` over a field `K` with `2 ≠ 0` (`X`-adic topology); the parts as
unordered sums over `ℕ × ℕ` of the (N1) terms with the other terms replaced by `0`; `ψ₀*` as
`psiStar0`. Proved from (N1), (N2) and identities (I), (II) of v2 (`identity_I`,
`identity_II`), as in v28. The analytic statement for complex `|q| < 1` follows by absolute
convergence; not formalised.

[formalises: v28 Proposition N (N3)] -/
theorem propN_N3 (h2 : (2 : K) ≠ 0) :
    HasSum (fun x : ℕ × ℕ ↦ if Even x.2 then (-1) ^ x.1 *
        (pp : K⸨X⸩) ^ (x.1 ^ 2 + 1 * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2
        else 0) (Mq * psiStar1) ∧
    HasSum (fun x : ℕ × ℕ ↦ if Odd x.2 then (-1) ^ x.1 *
        (pp : K⸨X⸩) ^ (x.1 ^ 2 + 0 * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2
        else 0) (Mq * psiStar0) := by
  have h2' : (2 : K⸨X⸩) ≠ 0 := by
    rw [← map_ofNat (HahnSeries.C (Γ := ℤ) (R := K)) 2]
    exact (map_ne_zero_iff _ HahnSeries.C_injective).2 h2
  constructor
  · have h := ((propN_N1 (K := K) 1).add (propN_N2 1)).div_const 2
    have e : (Mq * fStar 1 + Mq * theta4 * Rs 1) / 2 = Mq * psiStar1 (K := K) := by
      have := identity_II h2
      field_simp
      linear_combination -(Mq : K⸨X⸩) * this
    rw [e] at h
    refine h.congr_fun fun x ↦ ?_
    split_ifs with he
    · rw [pow_add (-1 : K⸨X⸩) x.1 x.2, he.neg_one_pow]; field_simp; ring
    · rw [pow_add (-1 : K⸨X⸩) x.1 x.2, (Nat.not_even_iff_odd.1 he).neg_one_pow]; ring
  · have h := ((propN_N1 (K := K) 0).sub (propN_N2 0)).div_const 2
    have e : (Mq * fStar 0 - Mq * theta4 * Rs 0) / 2 = Mq * psiStar0 (K := K) := by
      have := identity_I h2
      field_simp
      linear_combination -(Mq : K⸨X⸩) * this
    rw [e] at h
    refine h.congr_fun fun x ↦ ?_
    split_ifs with ho
    · rw [pow_add (-1 : K⸨X⸩) x.1 x.2, ho.neg_one_pow]; field_simp; ring
    · rw [pow_add (-1 : K⸨X⸩) x.1 x.2, (Nat.not_odd_iff_even.1 ho).neg_one_pow]; ring

/-- **Proposition N** (v28), whole: (N1), (N2) (`propN_N1`, `propN_N2`, both `s`), (N3)
(`propN_N3`), (N4) (`propN_N4`) and (N5) (`propN_N5`).

Scope: Laurent series in `q` over a field `K` with `2 ≠ 0` (needed for (N3) only; the other parts
hold for every field), `X`-adic topology, the double sums unordered sums over `ℕ × ℕ` and
`ℤ × ℕ`, the parts of (N3) as sums of the (N1) terms with the other terms replaced by `0`. The
analytic statement for complex `|q| < 1` follows by absolute convergence; not formalised.

[formalises: v28 Proposition N] -/
theorem propN_whole (h2 : (2 : K) ≠ 0) :
    (∀ s : ℕ, HasSum (fun x : ℕ × ℕ ↦ (-1) ^ x.1 *
        (pp : K⸨X⸩) ^ (x.1 ^ 2 + s * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2)
      (Mq * fStar s)) ∧
    (∀ s : ℕ, HasSum (fun x : ℕ × ℕ ↦ (-1) ^ (x.1 + x.2) *
        (pp : K⸨X⸩) ^ (x.1 ^ 2 + s * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2)
      (Mq * theta4 * Rs s)) ∧
    (HasSum (fun x : ℕ × ℕ ↦ if Even x.2 then (-1) ^ x.1 *
        (pp : K⸨X⸩) ^ (x.1 ^ 2 + 1 * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2
        else 0) (Mq * psiStar1) ∧
    HasSum (fun x : ℕ × ℕ ↦ if Odd x.2 then (-1) ^ x.1 *
        (pp : K⸨X⸩) ^ (x.1 ^ 2 + 0 * x.1 + x.1 * x.2 + (x.2 + 1).choose 2) / (pp; pp)_x.2
        else 0) (Mq * psiStar0)) ∧
    (HasSum (termN4 (K := K) 1)
      (-theta4 * ∑' m : ℕ, (-1) ^ m * (pp : K⸨X⸩) ^ (m ^ 2 + m) / (pp; pp)_(2 * m + 1)) ∧
    HasSum (termN4 (K := K) 0)
      (theta4 * ∑' m : ℕ, (-1) ^ m * (pp : K⸨X⸩) ^ (m ^ 2 + m) / (pp; pp)_(2 * m))) ∧
    (Summable (termN5 (K := K)) ∧
      psiStar1 (K := K) = (pp ^ 2; pp ^ 2)_∞ * ∑' x, termN5 x) :=
  ⟨propN_N1, propN_N2, propN_N3 h2, propN_N4, propN_N5⟩

end MockTheta.K2N3
