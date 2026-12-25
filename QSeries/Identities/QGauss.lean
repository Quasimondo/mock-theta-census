module

public import RogersRamanujan.NumberTheory.QTheory.StrongNonarchimedean
public import Mathlib.RingTheory.LaurentSeries
import RogersRamanujan.NumberTheory.QTheory.Basic
import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# The q-Gauss sum in the limit `b → ∞` (`₁φ₁`) in formal Laurent series

In `K⸨X⸩` (formal Laurent series over any field `K`, with the `X`-adic valuation), for a base `q`
with `v(q) < 1` and `v(A), v(B) ≤ 1`, `v(AB) < 1`:

  `Σ_{i≥0} (A; q)_i (−1)ⁱ q^{i(i−1)/2} Bⁱ / ((q; q)_i (AB; q)_i) = (B; q)_∞ / (AB; q)_∞`

(`hasSum_qGauss_limit`). This is the case `b → ∞` of the q-Gauss sum
`₂φ₁(a, b; c; q, c/(ab)) = (c/a, c/b; q)_∞/(c, c/(ab); q)_∞`, see Gasper–Rahman, *Basic
Hypergeometric Series*, 2nd ed., (1.5.1) and Exercise 1.2 / (II.5). Proof: multiply by
`(AB; q)_∞`, expand `(ABqⁱ; q)_∞` by Euler, and collect along `i + k = N` with the finite identity
`Σ_{i≤N} [N; i]_q (A; q)_i A^{N−i} = 1` (`sum_qChoose_qPochhammer_mul_pow`, any commutative ring).

Also: `v((a; b)_n) = 1` for `v(a) < 1`, `v(b) ≤ 1` (`valuation_qPochhammer`), and the criterion
`tendsto_zero_of_valuation_le` for convergence to `0` in `K⸨X⸩`.

Not covered: the general q-Gauss sum (finite `b`); other complete valued fields.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped QTheory LaurentSeries

namespace QSeries.Identities

/-! ### Finite identities, any commutative ring -/

section finite

variable {R : Type*} [CommRing R]

/-- `Σ_{i≤N} [N; i]_q (A; q)_i A^{N−i} = 1`. -/
theorem sum_qChoose_qPochhammer_mul_pow (q A : R) (N : ℕ) :
    ∑ i ∈ range (N + 1), qChoose q N i * (A; q)_i * A ^ (N - i) = 1 := by
  induction N with
  | zero => simp
  | succ N ih =>
    set K := ∑ i ∈ range (N + 1), q ^ i * qChoose q N i * (A; q)_i * A ^ (N - i) with hK
    have h1 : ∑ j ∈ range (N + 1), qChoose q N j * (A; q)_(j + 1) * A ^ (N - j) = 1 - A * K := by
      rw [← ih, mul_sum, ← sum_sub_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [qPochhammer_succ']
      ring
    have h2 : ∑ j ∈ range (N + 1), q ^ (j + 1) * qChoose q N (j + 1) * (A; q)_(j + 1) *
        A ^ (N - j) + A ^ (N + 1) = A * K := by
      rw [sum_range_succ, qChoose_eq_zero_of_lt (by omega), mul_zero, zero_mul, zero_mul, add_zero,
        hK, sum_range_succ' _ N, mul_add, mul_sum]
      congr 1
      · refine sum_congr rfl fun j hj ↦ ?_
        have := mem_range.1 hj
        rw [show N - j = (N - (j + 1)) + 1 by omega, pow_succ]
        ring
      · simp; ring
    rw [sum_range_succ']
    simp only [qChoose_succ_succ, add_mul, sum_add_distrib, qChoose_zero, qPochhammer_zero,
      Nat.sub_zero, show ∀ j, N + 1 - (j + 1) = N - j from fun j ↦ by omega]
    linear_combination h1 + h2

/-- `C(i + k, 2) = C(i, 2) + C(k, 2) + ik`. -/
theorem choose_two_add (i k : ℕ) : (i + k).choose 2 = i.choose 2 + k.choose 2 + i * k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Nat.choose_succ_succ' (i + k), Nat.choose_one_right, ih,
      Nat.choose_succ_succ' k, Nat.choose_one_right]
    ring

end finite

/-! ### Valuations in `K⸨X⸩` -/

variable {K : Type*} [Field K]

/-- A valued ring is a nonarchimedean ring (local instance). -/
theorem nonarchimedeanRing_of_valued {R Γ₀ : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
    [Valued R Γ₀] : NonarchimedeanRing R where
  is_nonarchimedean U hU := by
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero R Γ₀).mem_iff.mp hU
    exact ⟨⟨Valuation.ltAddSubgroup Valued.v.restrict γ, Valued.isOpen_ball R γ.1⟩, hγ⟩

open scoped Pointwise in
/-- A valued ring is a strongly nonarchimedean ring: the balls `{v x < γ}` with `γ ≤ 1` satisfy
`V·V ⊆ V` (local instance). -/
theorem strongNonarchimedeanRing_of_valued {R Γ₀ : Type*} [Ring R]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued R Γ₀] : StrongNonarchimedeanRing R where
  __ := nonarchimedeanRing_of_valued (R := R) (Γ₀ := Γ₀)
  exists_mul_subset_self U hU := by
    obtain ⟨γ, -, hγ⟩ := (Valued.hasBasis_nhds_zero R Γ₀).mem_iff.mp hU
    have o1 : IsOpen {x : R | Valued.v.restrict x < γ.1} := Valued.isOpen_ball R γ.1
    have o2 : IsOpen {x : R | Valued.v.restrict x < 1} := Valued.isOpen_ball R 1
    refine ⟨{x | Valued.v.restrict x < γ.1} ∩ {x | Valued.v.restrict x < 1}, ?_, o1.inter o2,
      fun x hx ↦ hγ hx.1, ?_⟩
    · refine ⟨?_, ?_⟩
      · change Valued.v.restrict (0 : R) < γ.1
        rw [map_zero]; exact zero_lt_iff.mpr γ.ne_zero
      · change Valued.v.restrict (0 : R) < 1
        rw [map_zero]; exact zero_lt_one
    · rintro _ ⟨x, ⟨hx, hx1⟩, y, ⟨hy, hy1⟩, rfl⟩
      have hx' : Valued.v.restrict x < γ.1 := hx
      have hx1' : Valued.v.restrict x < 1 := hx1
      have hy1' : Valued.v.restrict y < 1 := hy1
      refine ⟨?_, ?_⟩
      · change Valued.v.restrict (x * y) < γ.1
        rw [map_mul]
        calc Valued.v.restrict x * Valued.v.restrict y < γ.1 * 1 :=
              mul_lt_mul'' hx' hy1' zero_le zero_le
          _ = γ.1 := mul_one _
      · change Valued.v.restrict (x * y) < 1
        rw [map_mul]
        calc Valued.v.restrict x * Valued.v.restrict y < 1 * 1 :=
              mul_lt_mul'' hx1' hy1' zero_le zero_le
          _ = 1 := mul_one _

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- A family in `K⸨X⸩` tends to `0` if for every `D` its valuations are eventually `≤ e^{−D}`. -/
theorem tendsto_zero_of_valuation_le {ι : Type*} {l : Filter ι} {f : ι → K⸨X⸩}
    (h : ∀ D : ℤ, ∀ᶠ n in l, Valued.v (f n) ≤ exp (-D)) : Tendsto f l (𝓝 0) := by
  rw [(Valued.hasBasis_nhds_zero K⸨X⸩ ℤᵐ⁰).tendsto_right_iff]
  intro γ _
  obtain ⟨c, hc0, hc⟩ : ∃ c : ℤᵐ⁰, c ≠ 0 ∧
      ∀ x : K⸨X⸩, Valued.v x < c → Valued.v.restrict x < γ.1 :=
    ⟨_, (map_ne_zero _).mpr γ.ne_zero, fun _ hx ↦ (Valued.v.restrict_lt_iff_lt_embedding).2 hx⟩
  filter_upwards [h (-(log c) + 1)] with n hn
  refine hc _ (hn.trans_lt ?_)
  conv_rhs => rw [← exp_log hc0]
  rw [exp_lt_exp]
  omega

/-- In `ℤᵐ⁰`, `x < 1` gives `x ≤ e^{−1}`. -/
theorem le_exp_neg_one_of_lt_one {x : ℤᵐ⁰} (hx : x < 1) : x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · exact zero_le
  rw [← exp_log h0, ← exp_zero, exp_lt_exp] at hx
  rw [← exp_log h0, exp_le_exp]
  omega

/-- `v(qⁿ) ≤ e^{−n}` if `v(q) ≤ e^{−1}`. -/
theorem valuation_pow_le {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) (n : ℕ) :
    Valued.v (q ^ n) ≤ exp (-(n : ℤ)) := by
  rw [map_pow]
  calc Valued.v q ^ n ≤ exp (-1) ^ n := pow_le_pow_left₀ zero_le hq n
    _ = exp (-(n : ℤ)) := by rw [← exp_nsmul]; simp

/-- `q` is topologically nilpotent if `v(q) ≤ e^{−1}`. -/
theorem isTopologicallyNilpotent_of_valuation_le {q : K⸨X⸩} (hq : Valued.v q ≤ exp (-1)) :
    IsTopologicallyNilpotent q := by
  refine tendsto_zero_of_valuation_le fun D ↦ ?_
  filter_upwards [eventually_ge_atTop D.toNat] with n hn
  refine (valuation_pow_le hq n).trans (exp_le_exp.mpr ?_)
  have := Int.self_le_toNat D
  omega

/-- `v((a; b)_n) = 1` if `v(a) < 1` and `v(b) ≤ 1`. -/
theorem valuation_qPochhammer {a b : K⸨X⸩} (ha : Valued.v a < 1) (hb : Valued.v b ≤ 1) (n : ℕ) :
    Valued.v ((a; b)_n) = 1 := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [qPochhammer_succ', map_mul, ih, one_mul, Valuation.map_sub_eq_of_lt_left]
    · simp
    · rw [map_one, map_mul, map_pow]
      exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one₀ zero_le hb)) ha

/-- `v((a; b)_n) ≤ 1` if `v(a) ≤ 1` and `v(b) ≤ 1`. -/
theorem valuation_qPochhammer_le {a b : K⸨X⸩} (ha : Valued.v a ≤ 1) (hb : Valued.v b ≤ 1)
    (n : ℕ) : Valued.v ((a; b)_n) ≤ 1 := by
  induction n with
  | zero => simp [qPochhammer_zero]
  | succ n ih =>
    rw [qPochhammer_succ', map_mul]
    refine mul_le_one' ih (Valuation.map_sub_le _ (by simp) ?_)
    rw [map_mul, map_pow]
    exact mul_le_one' ha (pow_le_one' hb _)

/-! ### The sum -/

lemma le_choose_two_add_one (n : ℕ) : n ≤ n.choose 2 + 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ', Nat.choose_one_right]
    rcases n with _ | n
    · simp
    · omega

/-- **The q-Gauss sum in the limit `b → ∞`** (`₁φ₁`; Gasper–Rahman (II.5)): in `K⸨X⸩`, for
`v(q) < 1`, `v(A), v(B) ≤ 1` and `v(AB) < 1`,
`Σ_i (A; q)_i (−1)ⁱ q^{C(i,2)} Bⁱ/((q; q)_i (AB; q)_i) = (B; q)_∞/(AB; q)_∞`. -/
theorem hasSum_qGauss_limit {q : K⸨X⸩} (hq1' : Valued.v q < 1) {A B : K⸨X⸩}
    (hA : Valued.v A ≤ 1) (hB : Valued.v B ≤ 1) (hAB : Valued.v (A * B) < 1) :
    HasSum (fun i ↦ (A; q)_i * (-1) ^ i * q ^ i.choose 2 * B ^ i / ((q; q)_i * (A * B; q)_i))
      ((B; q)_∞ / (A * B; q)_∞) := by
  have hq := le_exp_neg_one_of_lt_one hq1'
  have hqn := isTopologicallyNilpotent_of_valuation_le hq
  have hq1 : Valued.v q ≤ 1 := hq1'.le
  have hqq : ∀ i, (q; q)_i ≠ 0 := fun i h ↦ by
    simpa [h] using valuation_qPochhammer hq1' hq1 i
  have hABi : ∀ i, (A * B; q)_i ≠ 0 := fun i h ↦ by
    simpa [h] using valuation_qPochhammer hAB hq1 i
  have hABn := isTopologicallyNilpotent_of_valuation_le (le_exp_neg_one_of_lt_one hAB)
  set P := (A * B; q)_∞ with hPdef
  have hP0 : P ≠ 0 := (isUnit_qPochhammerInf hABn hqn).ne_zero
  have hPi : ∀ i, P = (A * B; q)_i * (A * B * q ^ i; q)_∞ := fun i ↦
    qPochhammerInf_eq_qPochhammer_mul_qPochhammerInf i hqn
  set c : ℕ × ℕ → K⸨X⸩ := fun x ↦ (A; q)_x.1 * B ^ x.1 * A ^ x.2 * B ^ x.2 *
    (-1) ^ (x.1 + x.2) / ((q; q)_x.1 * (q; q)_x.2) * q ^ (x.1 + x.2).choose 2 with hc_def
  have hc : Summable c := by
    apply NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    refine tendsto_zero_of_valuation_le fun D ↦ ?_
    have hfin : {x : ℕ × ℕ | ((x.1 + x.2).choose 2 : ℤ) < D}.Finite := by
      refine ((Set.finite_Iio (D.toNat + 1)).prod (Set.finite_Iio (D.toNat + 1))).subset
        fun x hx ↦ ?_
      simp only [Set.mem_ofPred_eq] at hx
      simp only [Set.mem_prod, Set.mem_Iio]
      have := le_choose_two_add_one (x.1 + x.2)
      omega
    filter_upwards [hfin.eventually_cofinite_notMem] with x hx
    simp only [not_lt] at hx
    simp only [hc_def, map_mul, map_div₀, valuation_qPochhammer hq1' hq1, map_pow,
      Valuation.map_neg, map_one, one_pow, mul_one, div_one]
    calc Valued.v ((A; q)_x.1) * Valued.v B ^ x.1 * Valued.v A ^ x.2 * Valued.v B ^ x.2 *
          Valued.v q ^ (x.1 + x.2).choose 2
        ≤ 1 * 1 * 1 * 1 * exp (-(((x.1 + x.2).choose 2 : ℕ) : ℤ)) := by
          gcongr
          · exact valuation_qPochhammer_le hA hq1 _
          · exact pow_le_one' hB _
          · exact pow_le_one' hA _
          · exact pow_le_one' hB _
          · rw [← map_pow]; exact valuation_pow_le hq _
      _ ≤ exp (-D) := by
          rw [one_mul, one_mul, one_mul, one_mul, exp_le_exp]
          omega
  have hrow : ∀ i, HasSum (fun k ↦ c (i, k)) (P * ((A; q)_i * (-1) ^ i * q ^ i.choose 2 * B ^ i /
      ((q; q)_i * (A * B; q)_i))) := by
    intro i
    have e := (hasSum_qPochhammerInf (A * B * q ^ i) hqn).mul_left
      ((A; q)_i * (-1) ^ i * q ^ i.choose 2 * B ^ i / (q; q)_i)
    have hv : P * ((A; q)_i * (-1) ^ i * q ^ i.choose 2 * B ^ i / ((q; q)_i * (A * B; q)_i)) =
        (A; q)_i * (-1) ^ i * q ^ i.choose 2 * B ^ i / (q; q)_i * (A * B * q ^ i; q)_∞ := by
      rw [hPi i]
      have := hABi i
      have := hqq i
      field_simp
    rw [hv]
    convert e using 1
    funext k
    have hk := hqq k
    rw [hc_def, qPochhammerInfInner, (isUnit_iff_ne_zero.mpr hk).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
    rw [choose_two_add, neg_pow (A * B * q ^ i), mul_pow, mul_pow, ← pow_mul, pow_add,
      pow_add, pow_add]
    have := hqq i
    field_simp
  have h1 := hc.hasSum.prod_fiberwise hrow
  have hsig :=
    ((Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ℕ)).hasSum_iff.mpr hc.hasSum).sigma
    fun m ↦ (hasSum_fintype _).congr_fun fun _ ↦ rfl
  have hterm : ∀ N, ∑ x : antidiagonal N, c x = qPochhammerInfInner (-B) q N := by
    intro N
    rw [Finset.sum_coe_sort (antidiagonal N) c, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hN := hqq N
    rw [qPochhammerInfInner, (isUnit_iff_ne_zero.mpr hN).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
    rw [← mul_one ((q; q)_N)⁻¹, ← sum_qChoose_qPochhammer_mul_pow q A N, mul_sum, sum_mul]
    refine sum_congr rfl fun i hi ↦ ?_
    have hi' : i ≤ N := by simp at hi; omega
    have hc' := qChoose_mul_qPochhammer_mul_qPochhammer (q := q) hi'
    have := hqq i
    have := hqq (N - i)
    simp only [hc_def]
    have eB : B ^ i * B ^ (N - i) = B ^ N := by rw [← pow_add]; congr 1; omega
    have hqc : qChoose q N i ≠ 0 := fun h ↦ hN (by rw [← hc', h]; ring)
    rw [show i + (N - i) = N by omega, ← hc', neg_pow B N, ← eB]
    field_simp
  have h2 := hasSum_qPochhammerInf B hqn
  rw [← funext hterm] at h2
  have hL := hsig.unique h2
  rw [hL] at h1
  have h3 := h1.div_const P
  convert h3 using 1
  funext i
  field_simp

end QSeries.Identities
