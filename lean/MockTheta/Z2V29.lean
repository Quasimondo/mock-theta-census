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

end MockTheta.Z2C2
