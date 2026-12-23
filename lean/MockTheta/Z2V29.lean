module

public import QSeries.Identities.FalseTheta
public import MockTheta.ForMathlib.ValuedNonarchimedean
import RogersRamanujan.NumberTheory.QTheory.Basic
import Mathlib.Tactic

/-!
# v29: Proposition C2 (iv), the partial sums `sₙ`

`sₙ = Σ_{j ≤ n} (−1)ʲ(−q; q)ⱼ` with `(−q; q)_{−m} = q^{m(m−1)/2}/(2(−q; q)_{m−1})` for `m ≥ 1`,
in `K⸨X⸩` for a base `q` with `v(q) < 1` (in place of `|q| < 1`). For `n < 0`, `sₙ` is
`−½` times a tail of `σ₋ = Σ_k (−1)ᵏq^{k(k+1)/2}/(−q; q)ₖ`, and `σ₋` is Rogers' false theta series
(`QSeries.Identities.falseTheta`). For `n → +∞`, `s₂ₘ` and `s₂ₘ₊₁` converge to two limits whose
difference is `(−q; q)∞ = lim (−q; q)ₙ ≠ 0`.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped QTheory LaurentSeries

namespace MockTheta.Z2C2

open QSeries.Identities

variable {K : Type*} [Field K]

/-- `(−q; q)ⱼ` for `j ∈ ℤ`: `(−q; q)_{−m} = q^{m(m−1)/2}/(2(−q; q)_{m−1})` for `m ≥ 1`. -/
noncomputable def zf_pZ (q : K⸨X⸩) (j : ℤ) : K⸨X⸩ :=
  if 0 ≤ j then (-q; q)_(j.toNat) else q ^ ((-j).toNat.choose 2) / (2 * (-q; q)_((-j).toNat - 1))

/-- `sₙ = Σ_{j ≤ n} (−1)ʲ(−q; q)ⱼ`, the term `i` being `j = n − i`. -/
noncomputable def zf_s (q : K⸨X⸩) (n : ℤ) : K⸨X⸩ :=
  ∑' i : ℕ, (-1 : K⸨X⸩) ^ (n - i) * zf_pZ q (n - i)

lemma zf_term_neg (q : K⸨X⸩) (N i : ℕ) :
    (-1 : K⸨X⸩) ^ ((-(N : ℤ) - 1) - i) * zf_pZ q ((-(N : ℤ) - 1) - i) =
      -(1 / 2) * falseThetaT q 1 (N + i) := by
  have hj : (-(N : ℤ) - 1) - i = -((N + i + 1 : ℕ) : ℤ) := by push_cast; ring
  have hn : ¬ (0 : ℤ) ≤ -((N + i + 1 : ℕ) : ℤ) := by omega
  simp only [hj, zf_pZ, hn, ite_false]
  rw [neg_neg, Int.toNat_natCast, zpow_neg, zpow_natCast,
    Nat.add_sub_cancel, falseThetaT, ← inv_pow, inv_neg, inv_one, pow_succ]
  ring

lemma zf_term_nonneg (q : K⸨X⸩) {n i : ℕ} (h : i ≤ n) :
    (-1 : K⸨X⸩) ^ ((n : ℤ) - i) * zf_pZ q ((n : ℤ) - i) = (-1) ^ (n - i) * (-q; q)_(n - i) := by
  have hj : (n : ℤ) - i = ((n - i : ℕ) : ℤ) := by omega
  have h0 : (0 : ℤ) ≤ ((n - i : ℕ) : ℤ) := by positivity
  simp only [hj, zf_pZ, h0, ite_true]
  rw [Int.toNat_natCast, zpow_natCast]

lemma zf_tendsto_of_summable_diff {a : ℕ → K⸨X⸩} (h : Summable fun k ↦ a (k + 1) - a k) :
    Tendsto a atTop (𝓝 (a 0 + ∑' k, (a (k + 1) - a k))) := by
  have h1 := h.hasSum.tendsto_sum_nat
  simp_rw [sum_range_sub] at h1
  have := (tendsto_const_nhds (x := a 0)).add h1
  simpa using this

lemma zf_poch_diff (q : K⸨X⸩) (k : ℕ) : (-q; q)_(k + 1) - (-q; q)_k = (-q; q)_k * q ^ (k + 1) := by
  rw [qPochhammer_succ']; ring

section

variable {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1))
include hq

lemma zf_summable_ft : Summable (falseThetaT q 1) :=
  LaurentSeries.summable_of_valuation_le 0 fun m ↦ by
    simpa using ft_v_T hq (w := 1) (k := 0) (by simp) m

/-- For `n < 0`, `n = −N − 1`: `sₙ = −½·Σ_{k ≥ N} (−1)ᵏq^{k(k+1)/2}/(−q; q)ₖ`. -/
theorem zf_s_neg (N : ℕ) :
    HasSum (fun i : ℕ ↦ (-1 : K⸨X⸩) ^ ((-(N : ℤ) - 1) - i) * zf_pZ q ((-(N : ℤ) - 1) - i))
      (zf_s q (-(N : ℤ) - 1)) ∧
    zf_s q (-(N : ℤ) - 1) =
      -(1 / 2) * ∑' k : ℕ, (-1) ^ (N + k) * q ^ ((N + k) * (N + k + 1) / 2) / (-q; q)_(N + k) := by
  have h0 : Summable fun i : ℕ ↦ falseThetaT q 1 (N + i) := by
    have := (summable_nat_add_iff (f := falseThetaT q 1) N).2 (zf_summable_ft hq)
    simpa only [add_comm] using this
  have hs : Summable fun i : ℕ ↦ -(1 / 2 : K⸨X⸩) * falseThetaT q 1 (N + i) := h0.mul_left _
  have e : (fun i : ℕ ↦ (-1 : K⸨X⸩) ^ ((-(N : ℤ) - 1) - i) * zf_pZ q ((-(N : ℤ) - 1) - i)) =
      fun i ↦ -(1 / 2) * falseThetaT q 1 (N + i) := funext (zf_term_neg q N)
  refine ⟨by rw [e, zf_s, e]; exact hs.hasSum, ?_⟩
  rw [zf_s, e, tsum_mul_left]
  congr 1
  refine tsum_congr fun k ↦ ?_
  rw [falseThetaT, Nat.choose_two_right, Nat.add_sub_cancel, mul_comm (N + k + 1)]

/-- `s₋₁ = −½σ₋` and `σ₋ = Σ_n q^{n(3n+1)/2}(1 − q^{2n+1})` (Rogers). -/
theorem zf_s_neg_one :
    zf_s q (-1) = -(1 / 2) * ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m ∧
    ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m =
      ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1)) := by
  refine ⟨?_, (falseTheta (ft_v_q_lt hq)).2.2⟩
  have := (zf_s_neg hq 0).2
  simp only [Nat.cast_zero, neg_zero, zero_sub, zero_add] at this
  exact this

lemma zf_summable_s (n : ℕ) :
    Summable fun i : ℕ ↦ (-1 : K⸨X⸩) ^ ((n : ℤ) - i) * zf_pZ q ((n : ℤ) - i) := by
  refine (summable_nat_add_iff (n + 1)).1 ?_
  refine ((zf_s_neg hq 0).1.summable).congr fun i ↦ ?_
  congr 2 <;> push_cast <;> ring

/-- For `n ≥ 0`: `sₙ = s₋₁ + Σ_{j ≤ n} (−1)ʲ(−q; q)ⱼ`. -/
lemma zf_s_nonneg (n : ℕ) :
    zf_s q n = (∑ j ∈ range (n + 1), (-1) ^ j * (-q; q)_j) + zf_s q (-1) := by
  rw [zf_s, ← (zf_summable_s hq n).sum_add_tsum_nat_add (n + 1)]
  congr 1
  · rw [← sum_range_reflect]
    refine sum_congr rfl fun i hi ↦ ?_
    have := mem_range.1 hi
    rw [zf_term_nonneg q (by omega), show n - (n + 1 - 1 - i) = i by omega]
  · rw [zf_s]
    refine tsum_congr fun i ↦ ?_
    congr 2 <;> push_cast <;> ring

lemma zf_v_poch_mul (k e : ℕ) (h : k ≤ e) :
    Valued.v ((-q; q)_k * q ^ e) ≤ exp (-(k : ℤ) + 0) := by
  rw [map_mul, ft_v_negq_poch hq, one_mul]
  refine (ft_v_pow hq e).trans (exp_le_exp.mpr ?_)
  omega

/-- **Proposition C2 (iv)**, the limits: `s₂ₘ → L₀`, `s₂ₘ₊₁ → L₁`, `(−q; q)ₙ → P`, `L₀ − L₁ = P`
and `P ≠ 0`, so `(sₙ)` does not converge. -/
theorem zf_s_limits : ∃ L₀ L₁ P : K⸨X⸩,
    Tendsto (fun m : ℕ ↦ zf_s q (2 * m : ℕ)) atTop (𝓝 L₀) ∧
    Tendsto (fun m : ℕ ↦ zf_s q (2 * m + 1 : ℕ)) atTop (𝓝 L₁) ∧
    Tendsto (fun n : ℕ ↦ (-q; q)_n) atTop (𝓝 P) ∧ L₀ - L₁ = P ∧ P ≠ 0 := by
  -- the products
  have hP : Summable fun k : ℕ ↦ (-q; q)_(k + 1) - (-q; q)_k :=
    LaurentSeries.summable_of_valuation_le 0 fun k ↦ by
      rw [zf_poch_diff q]; exact zf_v_poch_mul hq k (k + 1) (by omega)
  have tP := zf_tendsto_of_summable_diff hP
  set P := (-q; q)_0 + ∑' k, ((-q; q)_(k + 1) - (-q; q)_k)
  -- the even partial sums
  have hstep : ∀ m : ℕ, zf_s q (2 * (m + 1) : ℕ) - zf_s q (2 * m : ℕ) =
      (-q; q)_(2 * m + 1) * q ^ (2 * m + 2) := fun m ↦ by
    have o1 : (-1 : K⸨X⸩) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
    have e2 : (-1 : K⸨X⸩) ^ (2 * m + 1 + 1) = 1 := Even.neg_one_pow ⟨m + 1, by ring⟩
    have hp := qPochhammer_succ' (a := -q) (q := q) (n := 2 * m + 1)
    rw [zf_s_nonneg hq, zf_s_nonneg hq, show 2 * (m + 1) + 1 = 2 * m + 1 + 1 + 1 by ring,
      sum_range_succ, sum_range_succ, o1, e2, hp]
    ring
  have hE : Summable fun m : ℕ ↦ zf_s q (2 * (m + 1) : ℕ) - zf_s q (2 * m : ℕ) :=
    LaurentSeries.summable_of_valuation_le 0 fun m ↦ by
      rw [hstep]; exact (zf_v_poch_mul hq (2 * m + 1) (2 * m + 2) (by omega)).trans
        (exp_le_exp.mpr (by push_cast; omega))
  have tE := zf_tendsto_of_summable_diff (a := fun m : ℕ ↦ zf_s q (2 * m : ℕ)) hE
  set L₀ := zf_s q ((2 * 0 : ℕ) : ℤ) + ∑' m, (zf_s q (2 * (m + 1) : ℕ) - zf_s q (2 * m : ℕ))
  have hodd : ∀ m : ℕ, zf_s q (2 * m + 1 : ℕ) = zf_s q (2 * m : ℕ) - (-q; q)_(2 * m + 1) :=
    fun m ↦ by
      have o1 : (-1 : K⸨X⸩) ^ (2 * m + 1) = -1 := Odd.neg_one_pow ⟨m, rfl⟩
      rw [zf_s_nonneg hq, zf_s_nonneg hq, sum_range_succ (n := 2 * m + 1), o1]
      ring
  have tO : Tendsto (fun m : ℕ ↦ (-q; q)_(2 * m + 1)) atTop (𝓝 P) :=
    tP.comp (tendsto_atTop_mono (fun m ↦ show m ≤ 2 * m + 1 by omega) tendsto_id)
  refine ⟨L₀, L₀ - P, P, tE, ?_, tP, by ring, ?_⟩
  · simp_rw [hodd]; exact tE.sub tO
  · intro h0
    have hv : Valued.v (∑' k, ((-q; q)_(k + 1) - (-q; q)_k)) ≤ exp (-1) := by
      refine valuation_le_of_hasSum_exp hP.hasSum (-1) fun k ↦ ?_
      rw [zf_poch_diff, map_mul, ft_v_negq_poch hq, one_mul]
      exact (ft_v_pow hq (k + 1)).trans (exp_le_exp.mpr (by push_cast; omega))
    have h1 : (1 : K⸨X⸩) = -∑' k, ((-q; q)_(k + 1) - (-q; q)_k) := by
      have : P = 0 := h0
      simp only [P, qPochhammer_zero] at this
      linear_combination this
    have h2 : Valued.v (1 : K⸨X⸩) ≤ exp (-1) := by rw [h1, Valuation.map_neg]; exact hv
    rw [map_one, ← exp_zero, exp_le_exp] at h2
    omega

end

/-- **Proposition C2 (iv)** (v29). `sₙ = Σ_{j ≤ n} (−1)ʲ(−q; q)ⱼ` with
`(−q; q)_{−m} = q^{m(m−1)/2}/(2(−q; q)_{m−1})`. For `n = −N − 1 < 0` the series converges and
`sₙ = −½·Σ_{k ≥ −n−1} (−1)ᵏq^{k(k+1)/2}/(−q; q)ₖ`, a tail of `σ₋`; `s₋₁ = −½σ₋` and
`σ₋ = Σ_n q^{n(3n+1)/2}(1 − q^{2n+1})` (Rogers' false theta identity, `falseTheta`). For
`n → +∞`: `s₂ₘ → L₀`, `s₂ₘ₊₁ → L₁`, `L₀ − L₁ = (−q; q)∞ := lim (−q; q)ₙ ≠ 0`, so `sₙ` does not
converge.

Scope: formal Laurent series `K⸨X⸩` (`K` any field) with a base `q` of valuation `v(q) < 1`, in
place of complex `|q| < 1`; `(−q; q)∞` is the `X`-adic limit of `(−q; q)ₙ`.

[formalises: v29 Proposition C2 (iv)] -/
theorem propositionC2_iv {q : K⸨X⸩} (hq1 : Valued.v q < 1) :
    (∀ N : ℕ, HasSum (fun i : ℕ ↦ (-1 : K⸨X⸩) ^ ((-(N : ℤ) - 1) - i) *
        zf_pZ q ((-(N : ℤ) - 1) - i)) (zf_s q (-(N : ℤ) - 1)) ∧
      zf_s q (-(N : ℤ) - 1) =
        -(1 / 2) * ∑' k : ℕ, (-1) ^ (N + k) * q ^ ((N + k) * (N + k + 1) / 2) / (-q; q)_(N + k)) ∧
    (zf_s q (-1) = -(1 / 2) * ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m ∧
      ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m =
        ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))) ∧
    ∃ L₀ L₁ P : K⸨X⸩,
      Tendsto (fun m : ℕ ↦ zf_s q (2 * m : ℕ)) atTop (𝓝 L₀) ∧
      Tendsto (fun m : ℕ ↦ zf_s q (2 * m + 1 : ℕ)) atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ ↦ (-q; q)_n) atTop (𝓝 P) ∧ L₀ - L₁ = P ∧ P ≠ 0 :=
  have hq := le_exp_neg_one_of_lt_one hq1
  ⟨zf_s_neg hq, zf_s_neg_one hq, zf_s_limits hq⟩

/-! ## (ii) and (iii): the Laurent coefficients of `D` -/

section D

lemma zf_v_C_le (c : K) : Valued.v (HahnSeries.C c : K⸨X⸩) ≤ 1 := by
  rw [← exp_zero, ← neg_zero, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  simp [HahnSeries.C_apply, HahnSeries.coeff_single_of_ne hn.ne]

lemma zf_v_two (h2 : (2 : K) ≠ 0) : Valued.v (2 : K⸨X⸩) = 1 := by
  have e : (2 : K⸨X⸩) = HahnSeries.C (2 : K) := by simp [map_ofNat]
  have h1 := zf_v_C_le (K := K) 2
  have h3 := zf_v_C_le (K := K) 2⁻¹
  have h4 : (HahnSeries.C (2 : K) : K⸨X⸩) * HahnSeries.C 2⁻¹ = 1 := by
    rw [← map_mul, mul_inv_cancel₀ h2, map_one]
  have h5 := congrArg Valued.v h4
  rw [map_mul, map_one] at h5
  rw [e]
  refine le_antisymm h1 ?_
  by_contra hlt
  rw [not_le] at hlt
  have : Valued.v (HahnSeries.C (2 : K) : K⸨X⸩) * Valued.v (HahnSeries.C 2⁻¹ : K⸨X⸩) < 1 :=
    mul_lt_one_of_lt_of_le hlt h3
  rw [h5] at this
  exact lt_irrefl _ this

/-- `b_m = q^{m(m+1)/2}(−q; q)_m` for `m ∈ ℤ`, i.e. `b_{−k−1} = q^{k(k+1)}/(2(−q; q)_k)`: the
coefficients of the bilateral series `B(z) = Σ_{m ∈ ℤ} b_m z^m`. -/
noncomputable def zf_b (q : K⸨X⸩) : ℤ → K⸨X⸩
  | (n : ℕ) => q ^ ((n + 1).choose 2) * (-q; q)_n
  | Int.negSucc k => q ^ (k * (k + 1)) / (2 * (-q; q)_k)

/-- `f_j = q^{j(j+1)/2}(−q; q)_j`, the coefficients of `F(z) = Σ_j f_j z^j`. -/
noncomputable def zf_f (q : K⸨X⸩) (j : ℕ) : K⸨X⸩ := q ^ ((j + 1).choose 2) * (-q; q)_j

/-- The term `j` of the coefficient of `zⁿ` in `D(z) = B(z)F(zq) − B(zq)F(z)`:
`b_{n−j}f_j q^j − b_{n−j}q^{n−j}f_j`. -/
noncomputable def zf_dt (q : K⸨X⸩) (n : ℤ) (j : ℕ) : K⸨X⸩ :=
  zf_b q (n - j) * zf_f q j * (q ^ j - q ^ (n - j))

/-- The coefficient of `zⁿ` in `D(z) = B(z)F(zq) − B(zq)F(z)`. -/
noncomputable def zf_d (q : K⸨X⸩) (n : ℤ) : K⸨X⸩ := ∑' j : ℕ, zf_dt q n j

lemma zf_two_tri (x : ℤ) : 2 * (x * (x + 1) / 2) = x * (x + 1) :=
  Int.mul_ediv_cancel' (Int.even_mul_succ_self x).two_dvd

lemma zf_two_E (x : ℤ) : 2 * (x * (x + 3) / 2) = x * (x + 3) := by
  have : Even (x * (x + 3)) := by
    have := Int.even_mul_succ_self x
    have e : x * (x + 3) = x * (x + 1) + 2 * x := by ring
    rw [e]; exact this.add (even_two_mul x)
  exact Int.mul_ediv_cancel' this.two_dvd

variable {q : K⸨X⸩} {a : ℕ} (ha : 1 ≤ a) (hq : Valued.v q = exp (-(a : ℤ))) (h2 : (2 : K) ≠ 0)

include ha hq in
lemma zf_hq1' : Valued.v q ≤ exp (-1) := by
  rw [hq, exp_le_exp]; omega

include hq in
lemma zf_q_ne : q ≠ 0 := by
  intro h; rw [h, map_zero] at hq; exact exp_ne_zero hq.symm

include hq in
lemma zf_v_zpow (m : ℤ) : Valued.v (q ^ m) = exp (-(a : ℤ) * m) := by
  rw [map_zpow₀, hq, ← exp_zsmul]; congr 1; simp; ring

include hq in
lemma zf_v_pow (m : ℕ) : Valued.v (q ^ m) = exp (-(a : ℤ) * m) := by
  rw [← zpow_natCast, zf_v_zpow hq]

include ha hq in
lemma zf_v_poch (n : ℕ) : Valued.v ((-q; q)_n) = 1 := ft_v_negq_poch (zf_hq1' ha hq) n

include ha hq in
lemma zf_poch_ne (n : ℕ) : (-q; q)_n ≠ 0 := ft_negq_poch_ne (zf_hq1' ha hq) n

include ha hq h2 in
lemma zf_v_b_neg (k : ℕ) : Valued.v (zf_b q (Int.negSucc k)) = exp (-(a : ℤ) * (k * (k + 1))) := by
  rw [zf_b, map_div₀, map_mul, zf_v_two h2, zf_v_poch ha hq, zf_v_pow hq, one_mul, div_one]
  push_cast; rfl

include ha hq in
lemma zf_v_b_nonneg (n : ℕ) : Valued.v (zf_b q n) ≤ 1 := by
  rw [show zf_b q (n : ℤ) = q ^ ((n + 1).choose 2) * (-q; q)_n from rfl, map_mul,
    zf_v_poch ha hq, mul_one, zf_v_pow hq, ← exp_zero, exp_le_exp]
  have : (0 : ℤ) ≤ a * ((n + 1).choose 2) := by positivity
  nlinarith

include ha hq h2 in
lemma zf_v_b (m : ℤ) : Valued.v (zf_b q m) ≤ 1 := by
  rcases m with n | k
  · exact zf_v_b_nonneg ha hq n
  · rw [zf_v_b_neg ha hq h2, ← exp_zero, exp_le_exp]
    have : (0 : ℤ) ≤ a * (k * (k + 1)) := by positivity
    linarith

include ha hq in
lemma zf_v_f (j : ℕ) : Valued.v (zf_f q j) ≤ exp (-(j : ℤ)) := by
  rw [zf_f, map_mul, zf_v_poch ha hq, mul_one, zf_v_pow hq, exp_le_exp]
  have h1 := ft_choose_ge j
  have : (j : ℤ) ≤ ((j + 1).choose 2 : ℕ) := by exact_mod_cast h1
  have : (j : ℤ) ≤ a * ((j + 1).choose 2 : ℕ) := by nlinarith
  linarith

include ha hq h2 in
/-- `v(b_m q^m) ≤ e^a` for every `m ∈ ℤ`. -/
lemma zf_v_bq (m : ℤ) : Valued.v (zf_b q m * q ^ m) ≤ exp (a : ℤ) := by
  rw [map_mul, zf_v_zpow hq]
  rcases m with n | k
  · refine (mul_le_mul' (zf_v_b_nonneg ha hq n) le_rfl).trans ?_
    have : (0 : ℤ) ≤ a * n := by positivity
    rw [one_mul, exp_le_exp]; simp only [Int.ofNat_eq_natCast]; nlinarith
  · rw [zf_v_b_neg ha hq h2, ← exp_add, exp_le_exp, Int.negSucc_eq]
    have : (0 : ℤ) ≤ a * ((k : ℤ) * k) := by positivity
    nlinarith

include ha hq h2 in
lemma zf_v_dt (n : ℤ) (j : ℕ) : Valued.v (zf_dt q n j) ≤ exp (-(j : ℤ) + a) := by
  have hb := zf_v_b ha hq h2 (n - j)
  have hbq := zf_v_bq ha hq h2 (n - j)
  have hf := zf_v_f ha hq j
  have e : zf_dt q n j = zf_f q j * (zf_b q (n - j) * q ^ j - zf_b q (n - j) * q ^ (n - j)) := by
    rw [zf_dt]; ring
  rw [e, map_mul, exp_add]
  refine mul_le_mul' hf ?_
  refine (Valuation.map_sub _ _ _).trans (max_le ?_ hbq)
  rw [map_mul]
  refine (mul_le_mul' hb (le_of_eq (zf_v_pow hq j))).trans ?_
  rw [one_mul, exp_le_exp]; nlinarith

include ha hq h2 in
lemma zf_summable_dt (n : ℤ) : Summable (zf_dt q n) :=
  LaurentSeries.summable_of_valuation_le a fun j ↦ zf_v_dt ha hq h2 n j

lemma zf_b_nat (n : ℕ) : zf_b q (n : ℤ) = q ^ ((n + 1).choose 2) * (-q; q)_n := rfl

lemma zf_b_negSucc (k : ℕ) : zf_b q (Int.negSucc k) = q ^ (k * (k + 1)) / (2 * (-q; q)_k) := rfl

include ha hq h2 in
/-- `b_m = (q^m + q^{2m})·b_{m−1}` for every `m ∈ ℤ` (`L·B = 0` on coefficients). -/
lemma zf_b_rec (m : ℤ) : zf_b q m = (q ^ m + q ^ (2 * m)) * zf_b q (m - 1) := by
  have hq0 := zf_q_ne hq
  rcases m with (_ | n) | k <;> try simp only [Int.ofNat_eq_natCast]
  · have e0 : zf_b q ((0 : ℕ) : ℤ) = 1 := by
      rw [zf_b_nat]; simp
    have e1 : zf_b q (Int.negSucc 0) = 1 / 2 := by
      rw [zf_b_negSucc]; simp
    have h2' : (2 : K⸨X⸩) ≠ 0 := by
      intro h; have := zf_v_two (K := K) h2; rw [h, map_zero] at this; exact zero_ne_one this
    rw [show ((0 : ℕ) : ℤ) - 1 = Int.negSucc 0 from rfl, e0, e1]
    simp only [Nat.cast_zero, mul_zero, zpow_zero]
    field_simp
    norm_num
  · rw [show (((n + 1 : ℕ) : ℤ)) - 1 = ((n : ℕ) : ℤ) by push_cast; ring]
    rw [zf_b_nat, zf_b_nat,
      show (2 : ℤ) * ((n + 1 : ℕ) : ℤ) = ((2 * (n + 1) : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, zpow_natCast, qPochhammer_succ', Nat.choose_succ_succ' (n + 1),
      Nat.choose_one_right]
    ring
  · have i1 : Int.negSucc k - 1 = Int.negSucc (k + 1) := by
      rw [Int.negSucc_eq, Int.negSucc_eq]; push_cast; ring
    have i2 : (2 : ℤ) * Int.negSucc k = -((2 * (k + 1) : ℕ) : ℤ) := by
      rw [Int.negSucc_eq]; push_cast; ring
    rw [i1, i2, zpow_negSucc, zpow_neg, zpow_natCast,
      zf_b_negSucc, zf_b_negSucc, qPochhammer_succ']
    have hP := zf_poch_ne ha hq k
    have hP1 := zf_poch_ne ha hq (k + 1)
    rw [qPochhammer_succ'] at hP1
    have h1 : (1 - -q * q ^ k) ≠ 0 := right_ne_zero_of_mul hP1
    have h2' : (2 : K⸨X⸩) ≠ 0 := by
      intro h; have := zf_v_two (K := K) h2; rw [h, map_zero] at this; exact zero_ne_one this
    have e : (1 - -q * q ^ k) = 1 + q ^ (k + 1) := by ring
    rw [e] at h1 ⊢
    field_simp
    ring

/-- `g_j = q^j b_{n−j} f_j`, the telescoping quantity. -/
noncomputable def zf_tg (q : K⸨X⸩) (n : ℤ) (j : ℕ) : K⸨X⸩ := q ^ j * zf_b q (n - j) * zf_f q j

lemma zf_f_succ (j : ℕ) : zf_f q (j + 1) = (q ^ (j + 1) + q ^ (2 * (j + 1))) * zf_f q j := by
  rw [zf_f, zf_f, qPochhammer_succ', Nat.choose_succ_succ' (j + 1), Nat.choose_one_right]
  ring

include ha hq h2 in
lemma zf_tele (n : ℤ) (j : ℕ) :
    zf_dt q n (j + 1) + q ^ (n + 1) * zf_dt q (n - 1) j = zf_tg q n (j + 1) - zf_tg q n j := by
  have hq0 := zf_q_ne hq
  set B := q ^ (n - 1 - j)
  have e1 : n - ((j + 1 : ℕ) : ℤ) = n - 1 - j := by push_cast; ring
  have hb := zf_b_rec ha hq h2 (n - j)
  rw [show n - (j : ℤ) - 1 = n - 1 - j by ring] at hb
  have p1 : q ^ (n - (j : ℤ)) = q * B := by
    rw [show n - (j : ℤ) = 1 + (n - 1 - j) by ring, zpow_add₀ hq0, zpow_one]
  have p2 : q ^ (2 * (n - (j : ℤ))) = (q * B) ^ 2 := by rw [mul_comm, zpow_mul, p1]; norm_cast
  have p3 : q ^ (n + 1) = q ^ 2 * q ^ j * B := by
    rw [show n + 1 = (2 + j : ℤ) + (n - 1 - j) by ring, zpow_add₀ hq0]
    norm_cast; rw [pow_add]
  rw [p1, p2] at hb
  simp only [zf_dt, zf_tg, e1]
  rw [zf_f_succ, hb, p3, show q ^ (n - 1 - (j : ℤ)) = B from rfl, pow_succ, mul_pow, sq]
  ring

include ha hq h2 in
/-- `d_n + q^{n+1}d_{n−1} = −qⁿb_n` (Proposition C1 on coefficients). -/
lemma zf_d_rec (n : ℤ) : zf_d q n + q ^ (n + 1) * zf_d q (n - 1) = -(q ^ n * zf_b q n) := by
  have hs := zf_summable_dt ha hq h2 n
  have hs' := zf_summable_dt ha hq h2 (n - 1)
  have hs1 := (summable_nat_add_iff 1).2 hs
  have hT : Summable fun j ↦ zf_tg q n (j + 1) - zf_tg q n j :=
    (hs1.add (hs'.mul_left (q ^ (n + 1)))).congr fun j ↦ zf_tele ha hq h2 n j
  have hlim : Filter.Tendsto (zf_tg q n) Filter.atTop (𝓝 0) := by
    refine LaurentSeries.tendsto_zero_of_valuation_le fun D ↦ ?_
    filter_upwards [Filter.eventually_ge_atTop D.toNat] with j hj
    rw [zf_tg, map_mul, map_mul]
    have := zf_v_b ha hq h2 (n - j)
    have hf := zf_v_f ha hq j
    have hp : Valued.v (q ^ j) ≤ 1 := by
      rw [zf_v_pow hq, ← exp_zero, exp_le_exp]; have : (0 : ℤ) ≤ a * j := by positivity
      linarith
    calc Valued.v (q ^ j) * Valued.v (zf_b q (n - j)) * Valued.v (zf_f q j)
        ≤ 1 * 1 * exp (-(j : ℤ)) := mul_le_mul' (mul_le_mul' hp this) hf
      _ ≤ exp (-D) := by rw [one_mul, one_mul, exp_le_exp]; omega
  have hsum : HasSum (fun j ↦ zf_tg q n (j + 1) - zf_tg q n j) (-zf_tg q n 0) := by
    have h1 := hT.hasSum.tendsto_sum_nat
    simp_rw [sum_range_sub] at h1
    have h3 := hlim.sub (tendsto_const_nhds (x := zf_tg q n 0))
    rw [zero_sub] at h3
    have := tendsto_nhds_unique h1 h3
    rw [← this]; exact hT.hasSum
  have e0 : zf_dt q n 0 = zf_b q n * (1 - q ^ n) := by
    simp [zf_dt, zf_f]
  have eg : zf_tg q n 0 = zf_b q n := by simp [zf_tg, zf_f]
  rw [zf_d, zf_d, hs.tsum_eq_zero_add, e0, ← tsum_mul_left, add_assoc,
    ← hs1.tsum_add (hs'.mul_left _)]
  rw [tsum_congr fun j ↦ zf_tele ha hq h2 n j, hsum.tsum_eq, eg]
  ring

lemma zf_two_choose (m : ℕ) : (2 * ((m + 1).choose 2 : ℕ) : ℤ) = m * (m + 1) := by
  have h := Nat.choose_two_right (m + 1)
  have h2 : 2 * ((m + 1) * (m + 1 - 1) / 2) = (m + 1) * (m + 1 - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
  rw [h]
  have : (m + 1 - 1) = m := by omega
  rw [this] at h2 ⊢
  exact_mod_cast (by rw [h2]; ring : 2 * ((m + 1) * m / 2) = m * (m + 1))

lemma zf_pZ_nat (q : K⸨X⸩) (n : ℕ) : zf_pZ q n = (-q; q)_n := by
  simp [zf_pZ]

lemma zf_pZ_negSucc (q : K⸨X⸩) (k : ℕ) :
    zf_pZ q (Int.negSucc k) = q ^ ((k + 1).choose 2) / (2 * (-q; q)_k) := by
  have : ¬ (0 : ℤ) ≤ Int.negSucc k := by omega
  simp only [zf_pZ, this, ite_false, Int.neg_negSucc]
  rfl

include ha hq in
lemma zf_summable_s_int (n : ℤ) :
    Summable fun i : ℕ ↦ (-1 : K⸨X⸩) ^ (n - i) * zf_pZ q (n - i) := by
  rcases n with n | N
  · exact zf_summable_s (zf_hq1' ha hq) n
  · rw [Int.negSucc_eq]
    have := (zf_s_neg (zf_hq1' ha hq) N).1.summable
    simpa [sub_eq_add_neg, add_comm] using this

include ha hq in
lemma zf_s_rec (n : ℤ) : zf_s q n = (-1) ^ n * zf_pZ q n + zf_s q (n - 1) := by
  rw [zf_s, (zf_summable_s_int ha hq n).tsum_eq_zero_add, zf_s]
  simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
  congr 1
  refine tsum_congr fun i ↦ ?_
  rw [show n - (i + 1 : ℤ) = n - 1 - i by ring]

include hq in
/-- `qⁿb_n = q^{n(n+3)/2}·(−q; q)_n` for `n ∈ ℤ`. -/
lemma zf_b_pZ (n : ℤ) : q ^ n * zf_b q n = q ^ (n * (n + 3) / 2) * zf_pZ q n := by
  have hq0 := zf_q_ne hq
  have hE := zf_two_E n
  rcases n with n | k
  · simp only [Int.ofNat_eq_natCast]
    rw [zf_b_nat, zf_pZ_nat]
    have hc := zf_two_choose n
    have e : (n : ℤ) * (n + 3) / 2 = (((n + 1).choose 2 + n : ℕ) : ℤ) := by
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      simp only [Int.ofNat_eq_natCast] at hE
      rw [hE]; push_cast at hc ⊢; linear_combination -hc
    rw [e, zpow_natCast, zpow_natCast, pow_add]; ring
  · rw [zf_b_negSucc, zf_pZ_negSucc]
    have hc := zf_two_choose k
    have e : q ^ Int.negSucc k * q ^ (k * (k + 1)) =
        q ^ (Int.negSucc k * (Int.negSucc k + 3) / 2) * q ^ ((k + 1).choose 2) := by
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      rw [mul_add, mul_add (2 : ℤ), hE, Int.negSucc_eq]
      push_cast at hc ⊢
      linear_combination -hc
    rw [mul_div_assoc', e, mul_div_assoc]

include ha hq h2 in
/-- **(ii)** on coefficients: `d_n = −(−1)ⁿq^{n(n+3)/2}sₙ` for every `n ∈ ℤ`. -/
theorem zf_d_eq (n : ℤ) : zf_d q n = -((-1) ^ n * q ^ (n * (n + 3) / 2) * zf_s q n) := by
  have hq0 := zf_q_ne hq
  set r : ℤ → K⸨X⸩ := fun n ↦ zf_d q n + (-1) ^ n * q ^ (n * (n + 3) / 2) * zf_s q n with hr
  -- `r_n = −q^{n+1}r_{n−1}`
  have hrec : ∀ n, r n = -(q ^ (n + 1) * r (n - 1)) := by
    intro n
    have h1 := zf_d_rec ha hq h2 n
    have h3 := zf_s_rec ha hq n
    have h4 := zf_b_pZ hq n
    have hE1 : q ^ (n + 1) * q ^ ((n - 1) * (n - 1 + 3) / 2) = q ^ (n * (n + 3) / 2) := by
      rw [← zpow_add₀ hq0]
      congr 1
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      rw [mul_add, zf_two_E, zf_two_E]; ring
    have hs1 : (-1 : K⸨X⸩) ^ n = -(-1) ^ (n - 1) := by
      rw [zpow_sub₀ (by norm_num), zpow_one]; field_simp
    have hsq : (-1 : K⸨X⸩) ^ n * (-1) ^ n = 1 := by rw [← mul_zpow]; norm_num
    simp only [hr]
    rw [h3]
    linear_combination h1 + (q ^ (n * (n + 3) / 2) * zf_pZ q n) * hsq - h4 +
      ((-1) ^ (n - 1) * zf_s q (n - 1)) * hE1 + (q ^ (n * (n + 3) / 2) * zf_s q (n - 1)) * hs1
  -- `w_n = v(r_n)·e^{a·n(n+3)/2}` is constant
  set w : ℤ → ℤᵐ⁰ := fun n ↦ Valued.v (r n) * exp ((a : ℤ) * (n * (n + 3) / 2)) with hw
  have hw1 : ∀ n, w n = w (n - 1) := by
    intro n
    simp only [hw]
    rw [hrec n, Valuation.map_neg, map_mul, zf_v_zpow hq, mul_comm (exp _), mul_assoc, ← exp_add]
    congr 2
    have h1 := zf_two_E n
    have h2 := zf_two_E (n - 1)
    refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
    linear_combination (a : ℤ) * h1 - (a : ℤ) * h2
  have hwk : ∀ k : ℕ, w n = w (n - k) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [ih, hw1 (n - k)]; push_cast; ring_nf
  -- the bound far to the left
  have hbound : ∀ M : ℕ, w (Int.negSucc M) ≤ exp (1 - (M : ℤ)) := by
    intro M
    set N := Int.negSucc M
    have hN : N = -(M : ℤ) - 1 := by simp only [N, Int.negSucc_eq]; ring
    have hEN := zf_two_E N
    -- `d_N`
    have hd : Valued.v (zf_d q N) ≤ exp (-(a : ℤ) * ((M + 1) * (M - 1))) := by
      refine valuation_le_of_hasSum_exp (zf_summable_dt ha hq h2 N).hasSum _ fun j ↦ ?_
      have hK : N - j = Int.negSucc (M + j) := by rw [hN, Int.negSucc_eq]; push_cast; ring
      rw [zf_dt, hK, map_mul, map_mul, zf_v_b_neg ha hq h2]
      have hf : Valued.v (zf_f q j) ≤ 1 := (zf_v_f ha hq j).trans (by
        rw [← exp_zero, exp_le_exp]; omega)
      have hdiff : Valued.v (q ^ j - q ^ Int.negSucc (M + j)) ≤ exp ((a : ℤ) * (M + j + 1)) := by
        refine (Valuation.map_sub _ _ _).trans (max_le ?_ ?_)
        · rw [zf_v_pow hq, exp_le_exp]
          have : (0 : ℤ) ≤ a * j := by positivity
          have : (0 : ℤ) ≤ a * (M + 1) := by positivity
          nlinarith
        · rw [zf_v_zpow hq, exp_le_exp, Int.negSucc_eq]; push_cast; ring_nf; rfl
      calc _ ≤ exp (-(a : ℤ) * (((M + j : ℕ) : ℤ) * ((M + j : ℕ) + 1))) * 1 *
            exp ((a : ℤ) * (M + j + 1)) := mul_le_mul' (mul_le_mul' le_rfl hf) hdiff
        _ ≤ _ := by
          rw [mul_one, ← exp_add, exp_le_exp]
          push_cast
          have : (0 : ℤ) ≤ a * j * (2 * M + j) := by positivity
          nlinarith
    -- `s_N`
    have hsN : Valued.v (zf_s q N) ≤ exp (-(M : ℤ)) := by
      refine valuation_le_of_hasSum_exp (zf_summable_s_int ha hq N).hasSum _ fun i ↦ ?_
      have hK : N - i = Int.negSucc (M + i) := by rw [hN, Int.negSucc_eq]; push_cast; ring
      rw [hK, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul,
        zf_pZ_negSucc, map_div₀, map_mul, zf_v_two h2, zf_v_poch ha hq, one_mul, div_one,
        zf_v_pow hq, exp_le_exp]
      have := ft_choose_ge (M + i)
      have h' : ((M : ℤ)) ≤ (((M + i + 1).choose 2 : ℕ) : ℤ) := by exact_mod_cast (by omega)
      nlinarith
    simp only [hw]
    refine (mul_le_mul' (Valuation.map_add _ _ _) le_rfl).trans ?_
    rcases le_total (Valued.v (zf_d q N))
      (Valued.v ((-1) ^ N * q ^ (N * (N + 3) / 2) * zf_s q N)) with hle | hle
    swap
    · rw [max_eq_left hle]
      refine (mul_le_mul' hd le_rfl).trans ?_
      rw [← exp_add, exp_le_exp]
      refine le_of_mul_le_mul_left ?_ (two_pos (α := ℤ))
      rw [mul_add, show (2 : ℤ) * (a * (N * (N + 3) / 2)) = a * (2 * (N * (N + 3) / 2)) by ring,
        hEN, hN]
      have h1 : (1 : ℤ) ≤ a := by exact_mod_cast ha
      have h0 : (0 : ℤ) ≤ M := by positivity
      have h3 : (M : ℤ) * (M + 1) ≤ a * (M * (M + 1)) := by
        have : (0 : ℤ) ≤ M * (M + 1) := by positivity
        nlinarith
      nlinarith [sq_nonneg ((M : ℤ) - 1)]
    · rw [max_eq_right hle]
      rw [map_mul, map_mul, map_zpow₀, Valuation.map_neg, map_one, one_zpow, one_mul,
        zf_v_zpow hq, mul_comm, ← mul_assoc, ← exp_add]
      have e : (a : ℤ) * (N * (N + 3) / 2) + -(a : ℤ) * (N * (N + 3) / 2) = 0 := by ring
      rw [e, exp_zero, one_mul]
      exact hsN.trans (by rw [exp_le_exp]; omega)
  -- conclusion
  have hw0 : w n = 0 := by
    by_contra hne
    obtain ⟨D, hD⟩ : ∃ D : ℤ, w n = exp D := ⟨log (w n), (exp_log hne).symm⟩
    have a1 := abs_nonneg n
    have a2 := abs_nonneg D
    have a3 := le_abs_self n
    have a4 := neg_abs_le n
    have a5 := le_abs_self D
    have a6 := neg_abs_le D
    set M : ℕ := (|n| + |D| + 2).toNat
    have hk : n - ((n + M + 1).toNat : ℕ) = Int.negSucc M := by
      rw [Int.negSucc_eq]
      rw [Int.toNat_of_nonneg (by omega)]; ring
    have := hwk ((n + M + 1).toNat)
    rw [hk] at this
    have hb := hbound M
    rw [← this, hD, exp_le_exp] at hb
    omega
  have : Valued.v (r n) = 0 := by
    simp only [hw] at hw0
    exact (mul_eq_zero.1 hw0).resolve_right (exp_ne_zero)
  rw [Valuation.zero_iff] at this
  simp only [hr] at this
  linear_combination this

include ha hq in
/-- **(iii)** on coefficients: the coefficient of `zⁿ` in
`−Σ_{k≥0} (−1)ᵏzᵏq^{k(k+3)/2}B(zq^{k+1})` is `−(−1)ⁿq^{n(n+3)/2}sₙ`, the series over `k`
converging. -/
lemma zf_iii_coeff (n : ℤ) :
    HasSum (fun k : ℕ ↦ -((-1 : K⸨X⸩) ^ (k : ℤ) * q ^ ((k : ℤ) * (k + 3) / 2) *
        ((q ^ ((k : ℤ) + 1)) ^ (n - k) * zf_b q (n - k))))
      (-((-1) ^ n * q ^ (n * (n + 3) / 2) * zf_s q n)) := by
  have hq0 := zf_q_ne hq
  have hs := (zf_summable_s_int ha hq n).hasSum.mul_left (-((-1) ^ n * q ^ (n * (n + 3) / 2)))
  rw [zf_s]
  convert hs using 1
  · funext k
    have hb := zf_b_pZ hq (n - k)
    have e1 : (q ^ ((k : ℤ) + 1)) ^ (n - k) = q ^ ((k : ℤ) * (n - k)) * q ^ (n - k) := by
      rw [← zpow_mul, ← zpow_add₀ hq0]; ring_nf
    have e2 : q ^ ((k : ℤ) * (k + 3) / 2) * q ^ ((k : ℤ) * (n - k)) *
        q ^ ((n - k) * (n - k + 3) / 2) = q ^ (n * (n + 3) / 2) := by
      rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
      congr 1
      have h1 := zf_two_E (k : ℤ)
      have h2 := zf_two_E (n - k)
      have h3 := zf_two_E n
      refine mul_left_cancel₀ (two_ne_zero (α := ℤ)) ?_
      linear_combination h1 + h2 - h3
    have e3 : (-1 : K⸨X⸩) ^ (k : ℤ) = (-1) ^ n * (-1) ^ (n - k) := by
      have hsq : (-1 : K⸨X⸩) ^ (n - k) * (-1) ^ (n - k) = 1 := by rw [← mul_zpow]; norm_num
      have : (-1 : K⸨X⸩) ^ n = (-1) ^ (k : ℤ) * (-1) ^ (n - k) := by
        rw [← zpow_add₀ (by norm_num)]; ring_nf
      rw [this, mul_assoc, hsq, mul_one]
    rw [e1, e3, mul_assoc (q ^ ((k : ℤ) * (n - k))), hb, ← e2]
    ring
  · ring

/-- `g_m`, the coefficients of `G(z) = B(z) − F(z)`: `g_m = 0` for `m ≥ 0`, `g_m = b_m` for
`m < 0`. -/
noncomputable def zf_gc (q : K⸨X⸩) (m : ℤ) : K⸨X⸩ := if 0 ≤ m then 0 else zf_b q m

include ha hq h2 in
/-- **(i)** on coefficients: the coefficient of `zⁿ` in `G(z)F(zq) − G(zq)F(z)` is `d_n`. -/
lemma zf_i_coeff (n : ℤ) :
    HasSum (fun j : ℕ ↦ zf_gc q (n - j) * zf_f q j * q ^ j - zf_gc q (n - j) * q ^ (n - j) *
      zf_f q j) (zf_d q n) := by
  set h : ℕ → K⸨X⸩ := fun j ↦ if 0 ≤ n - j then zf_dt q n j else 0
  have hsplit : ∀ j, zf_dt q n j = (zf_gc q (n - j) * zf_f q j * q ^ j -
      zf_gc q (n - j) * q ^ (n - j) * zf_f q j) + h j := by
    intro j
    simp only [h, zf_gc, zf_dt]
    split_ifs <;> ring
  have hfin : ∀ j ∉ range (n.toNat + 1), h j = 0 := by
    intro j hj
    simp only [mem_range, not_lt] at hj
    simp only [h]
    split_ifs with hh
    · exfalso; omega
    · rfl
  have hh0 : ∑ j ∈ range (n.toNat + 1), h j = 0 := by
    rcases lt_or_ge n 0 with hn | hn
    · refine sum_eq_zero fun j _ ↦ ?_
      have : ¬ (0 : ℤ) ≤ n - j := by omega
      simp only [h, this, ite_false]
    obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, (Int.toNat_of_nonneg hn).symm⟩
    simp only [Int.toNat_natCast]
    have e : ∀ j ∈ range (N + 1), h j = zf_f q (N - j) * zf_f q j * (q ^ j - q ^ (N - j)) := by
      intro j hj
      have hj' := mem_range.1 hj
      simp only [h, zf_dt]
      have h0 : (0 : ℤ) ≤ N - j := by omega
      simp only [h0, ite_true]
      rw [show (N : ℤ) - j = ((N - j : ℕ) : ℤ) by omega, zf_b_nat, zpow_natCast]
      rfl
    rw [sum_congr rfl e]
    have hS : ∑ j ∈ range (N + 1), zf_f q (N - j) * zf_f q j * (q ^ j - q ^ (N - j)) =
        -∑ j ∈ range (N + 1), zf_f q (N - j) * zf_f q j * (q ^ j - q ^ (N - j)) := by
      rw [← sum_neg_distrib, ← sum_range_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      have := mem_range.1 hj
      rw [show N + 1 - 1 - j = N - j by omega, show N - (N - j) = j by omega]
      ring
    have h2' : (2 : K⸨X⸩) ≠ 0 := by
      intro hh; have := zf_v_two (K := K) h2; rw [hh, map_zero] at this; exact zero_ne_one this
    have : (2 : K⸨X⸩) * ∑ j ∈ range (N + 1), zf_f q (N - j) * zf_f q j * (q ^ j - q ^ (N - j))
        = 0 := by linear_combination hS
    exact (mul_eq_zero.1 this).resolve_left h2'
  have hhs : HasSum h 0 := by
    rw [← hh0]; exact hasSum_sum_of_ne_finset_zero hfin
  have hd := (zf_summable_dt ha hq h2 n).hasSum
  have hg : Summable fun j : ℕ ↦ zf_gc q (n - j) * zf_f q j * q ^ j -
      zf_gc q (n - j) * q ^ (n - j) * zf_f q j :=
    ((zf_summable_dt ha hq h2 n).sub hhs.summable).congr fun j ↦ by rw [hsplit j]; ring
  have e : zf_d q n = ∑' j : ℕ, ((zf_gc q (n - j) * zf_f q j * q ^ j -
      zf_gc q (n - j) * q ^ (n - j) * zf_f q j) + h j) := by
    unfold zf_d; exact tsum_congr hsplit
  rw [e, (hg.hasSum.add hhs).tsum_eq, add_zero]
  exact hg.hasSum

include ha hq h2 in
/-- **Proposition C2** (v29), (i)–(iii) on Laurent coefficients in `z`. Here
`B(z) = Σ_{m∈ℤ} b_m zᵐ` with `b_m = q^{m(m+1)/2}(−q; q)_m` (`zf_b`, with
`(−q; q)_{−m} = q^{m(m−1)/2}/(2(−q; q)_{m−1})`), `F(z) = Σ_j f_j zʲ` (`zf_f`), `G = B − F`
(`zf_gc`), and `d_n` (`zf_d`) is the coefficient of `zⁿ` in `D(z) = B(z)F(zq) − B(zq)F(z)`,
the convergent sum `Σ_j (b_{n−j}f_j q^j − b_{n−j}q^{n−j}f_j)`. Then
(i) `d_n` is also the coefficient of `zⁿ` in `G(z)F(zq) − G(zq)F(z)`;
(ii) `d_n = −(−1)ⁿq^{n(n+3)/2}sₙ`;
(iii) `d_n = −Σ_k (−1)ᵏq^{k(k+3)/2}·(q^{k+1})^{n−k}b_{n−k}`, the coefficient of `zⁿ` in
`−Σ_k (−1)ᵏzᵏq^{k(k+3)/2}B(zq^{k+1})`.

Scope: formal: `z` is a formal variable (bilateral series are their coefficient families
`ℤ → K⸨X⸩`, products of a bilateral and a one-sided series are the convergent Cauchy sums), and
`q ∈ K⸨X⸩` with `v(q) = e^{−a}`, `a ≥ 1`, `char K ≠ 2`, in place of complex `z ≠ 0`, `|q| < 1`.
The step `c = 0` of the proof is a valuation estimate (`zf_d_eq`). The complex-analytic
statement (convergent Laurent series on `z ≠ 0`) is not formalised.

[formalises: v29 Proposition C2 (i, ii and iii)] -/
theorem propositionC2_formal (n : ℤ) :
    HasSum (fun j : ℕ ↦ zf_b q (n - j) * zf_f q j * q ^ j - zf_b q (n - j) * q ^ (n - j) *
      zf_f q j) (zf_d q n) ∧
    HasSum (fun j : ℕ ↦ zf_gc q (n - j) * zf_f q j * q ^ j - zf_gc q (n - j) * q ^ (n - j) *
      zf_f q j) (zf_d q n) ∧
    zf_d q n = -((-1) ^ n * q ^ (n * (n + 3) / 2) * zf_s q n) ∧
    HasSum (fun k : ℕ ↦ -((-1 : K⸨X⸩) ^ (k : ℤ) * q ^ ((k : ℤ) * (k + 3) / 2) *
        ((q ^ ((k : ℤ) + 1)) ^ (n - k) * zf_b q (n - k)))) (zf_d q n) := by
  refine ⟨?_, zf_i_coeff ha hq h2 n, zf_d_eq ha hq h2 n, ?_⟩
  · convert (zf_summable_dt ha hq h2 n).hasSum using 1
    · funext j; rw [zf_dt]; ring
    · rfl
  · rw [zf_d_eq ha hq h2 n]; exact zf_iii_coeff ha hq n

include ha hq h2 in
/-- **Proposition C2** (v29): (i)–(iii) as in `propositionC2_formal` and (iv) as in
`propositionC2_iv`, for the same `q`.

Scope: formal, as in `propositionC2_formal`: `z` a formal variable (Laurent coefficients in `z`
over `K⸨X⸩`) and `q ∈ K⸨X⸩` with `v(q) = e^{−a}`, `a ≥ 1`, `char K ≠ 2`, in place of complex
`z ≠ 0`, `|q| < 1`; `(−q; q)∞` in (iv) is the `X`-adic limit of `(−q; q)ₙ`. The
complex-analytic form is not formalised.

[formalises: v29 Proposition C2] -/
theorem propositionC2 :
    (∀ n : ℤ,
      HasSum (fun j : ℕ ↦ zf_b q (n - j) * zf_f q j * q ^ j - zf_b q (n - j) * q ^ (n - j) *
        zf_f q j) (zf_d q n) ∧
      HasSum (fun j : ℕ ↦ zf_gc q (n - j) * zf_f q j * q ^ j - zf_gc q (n - j) * q ^ (n - j) *
        zf_f q j) (zf_d q n) ∧
      zf_d q n = -((-1) ^ n * q ^ (n * (n + 3) / 2) * zf_s q n) ∧
      HasSum (fun k : ℕ ↦ -((-1 : K⸨X⸩) ^ (k : ℤ) * q ^ ((k : ℤ) * (k + 3) / 2) *
          ((q ^ ((k : ℤ) + 1)) ^ (n - k) * zf_b q (n - k)))) (zf_d q n)) ∧
    (∀ N : ℕ, HasSum (fun i : ℕ ↦ (-1 : K⸨X⸩) ^ ((-(N : ℤ) - 1) - i) *
        zf_pZ q ((-(N : ℤ) - 1) - i)) (zf_s q (-(N : ℤ) - 1)) ∧
      zf_s q (-(N : ℤ) - 1) =
        -(1 / 2) * ∑' k : ℕ, (-1) ^ (N + k) * q ^ ((N + k) * (N + k + 1) / 2) / (-q; q)_(N + k)) ∧
    (zf_s q (-1) = -(1 / 2) * ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m ∧
      ∑' m : ℕ, (-1) ^ m * q ^ (m * (m + 1) / 2) / (-q; q)_m =
        ∑' n : ℕ, q ^ (n * (3 * n + 1) / 2) * (1 - q ^ (2 * n + 1))) ∧
    ∃ L₀ L₁ P : K⸨X⸩,
      Tendsto (fun m : ℕ ↦ zf_s q (2 * m : ℕ)) atTop (𝓝 L₀) ∧
      Tendsto (fun m : ℕ ↦ zf_s q (2 * m + 1 : ℕ)) atTop (𝓝 L₁) ∧
      Tendsto (fun n : ℕ ↦ (-q; q)_n) atTop (𝓝 P) ∧ L₀ - L₁ = P ∧ P ≠ 0 :=
  ⟨fun n ↦ propositionC2_formal ha hq h2 n,
    propositionC2_iv ((zf_hq1' ha hq).trans_lt (by rw [← exp_zero, exp_lt_exp]; omega))⟩

end D

end MockTheta.Z2C2
