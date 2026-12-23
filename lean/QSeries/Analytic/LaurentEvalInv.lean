module

public import QSeries.Analytic.LaurentEval
public import QSeries.Analytic.EulerExpansion
public import QSeries.Identities.QGauss
public import RogersRamanujan.NumberTheory.QTheory.BinomialTheorem
public import RogersRamanujan.NumberTheory.QTheory.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Nonarchimedean
import Mathlib.Tactic

/-!
# Evaluating inverses of formal series, and Laurent series with a pole at `0`

With `x = X` the variable of `𝕜⸨X⸩` (`HahnSeries.single 1 1`), `𝕜` a complete normed field,
`‖Q‖ < 1`:

* `hasSum_geom_laurent`: `Σ_k hᵏ = (1 − h)⁻¹` in `K⸨X⸩` for `v(h) ≤ e^{−1}`;
* `LEv.inv_one_sub`: `(1 − h)⁻¹` evaluates to `(1 − w)⁻¹` if `h` (without constant term)
  evaluates to `w` with norm sum `B < 1`;
* `LEv.inv_qPochhammer`, `LEv.inv_qPochhammerInf`: `1/(x; x)_n` and `1/(x; x)_∞` evaluate to
  `1/(Q; Q)_n` and `1/(Q; Q)_∞` (the latter by Euler's `Σ xⁿ/(x; x)_n = 1/(x; x)_∞`, formally
  and analytically);
* `LEv.hasSum_int`: if `xᵐ f` evaluates to `v` at `Q ≠ 0`, the Laurent series `f` (with a pole of
  order `≤ m` at `0`) converges absolutely at `Q`, `Σ_{k∈ℤ} [X^k]f Q^k = v/Qᵐ`.
-/

@[expose] public section

open Finset Filter Topology WithZero
open scoped LaurentSeries QTheory

namespace QSeries.Analytic

open QSeries.Identities

attribute [local instance] nonarchimedeanRing_of_valued strongNonarchimedeanRing_of_valued

/-- **Geometric series** in `K⸨X⸩`: `Σ_k hᵏ = (1 − h)⁻¹` for `v(h) ≤ e^{−1}`. -/
theorem hasSum_geom_laurent {K : Type*} [Field K] {h : K⸨X⸩} (hh : Valued.v h ≤ exp (-1)) :
    HasSum (fun k : ℕ ↦ h ^ k) (1 - h)⁻¹ := by
  have hs : Summable (fun k : ℕ ↦ h ^ k) :=
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero (by
      rw [Nat.cofinite_eq_atTop]; exact isTopologicallyNilpotent_of_valuation_le hh)
  have hS : ∑' k, h ^ k = 1 + h * ∑' k, h ^ k := by
    conv_lhs => rw [hs.tsum_eq_zero_add]
    rw [pow_zero, ← hs.tsum_mul_left]
    simp only [pow_succ']
  have key : (1 - h) * ∑' k, h ^ k = 1 := by linear_combination hS
  rw [← eq_inv_of_mul_eq_one_right key]
  exact hs.hasSum

variable {𝕜 : Type*} [NormedField 𝕜] [CompleteSpace 𝕜]

/-- `(1 − h)⁻¹` evaluated, for `h` without constant term evaluating with norm sum `B < 1`. -/
theorem LEv.inv_one_sub {h : 𝕜⸨X⸩} {Q w : 𝕜} {B : ℝ} (hh : LEv h Q w B) (h0 : h.coeff 0 = 0)
    (hB : B < 1) : LEv ((1 - h)⁻¹) Q (1 - w)⁻¹ (1 - B)⁻¹ := by
  have hv : Valued.v h ≤ exp (-1) := by
    rw [show (-1 : ℤ) = -((1 : ℤ)) by rfl, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
    intro n hn
    rcases lt_or_eq_of_le (show n ≤ 0 by omega) with h1 | rfl
    · exact hh.1 n h1
    · exact h0
  have hB0 := hh.nonneg
  obtain ⟨h1, -, -⟩ := LEv.hasSum (hasSum_geom_laurent hv) (fun k ↦ hh.pow k)
    (summable_geometric_of_lt_one hB0 hB)
  have hw : ‖w‖ < 1 := hh.norm_le.trans_lt hB
  rwa [tsum_geometric_of_norm_lt_one hw, tsum_geometric_of_lt_one hB0 hB] at h1

/-- `1/(x; x)_n` evaluated at `Q`. -/
theorem LEv.inv_qPochhammer {Q : 𝕜} (hQ : ‖Q‖ < 1) (n : ℕ) :
    LEv (((HahnSeries.single 1 1 : 𝕜⸨X⸩); HahnSeries.single 1 1)_n)⁻¹ Q ((Q; Q)_n)⁻¹
      (∏ i ∈ range n, (1 - ‖Q‖ ^ (i + 1))⁻¹) := by
  induction n with
  | zero => simpa [qPochhammer] using LEv.one Q
  | succ n ih =>
    rw [qPochhammer_succ', qPochhammer_succ', mul_inv, mul_inv, prod_range_succ, ← pow_succ',
      ← pow_succ']
    refine ih.mul (LEv.inv_one_sub (LEv.X_pow Q (n + 1)) ?_ ?_)
    · rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one,
        HahnSeries.coeff_single_of_ne (by push_cast; omega)]
    · exact pow_lt_one₀ (norm_nonneg _) hQ (by omega)

lemma v_single_one_le {K : Type*} [Field K] :
    Valued.v (HahnSeries.single 1 1 : K⸨X⸩) ≤ exp (-1) := by
  rw [show (-1 : ℤ) = -((1 : ℤ)) by rfl, LaurentSeries.valuation_le_iff_coeff_lt_eq_zero]
  intro n hn
  rw [HahnSeries.coeff_single_of_ne (by omega)]

lemma exp_neg_one_lt_one : (exp (-1) : ℤᵐ⁰) < 1 := by
  rw [← exp_zero, exp_lt_exp]; omega

/-- `1/(x; x)_∞` evaluated at `Q`. -/
theorem LEv.inv_qPochhammerInf {Q : 𝕜} (hQ : ‖Q‖ < 1) : ∃ B,
    LEv (((HahnSeries.single 1 1 : 𝕜⸨X⸩); HahnSeries.single 1 1)_∞)⁻¹ Q
      (qPochhammerInf Q Q)⁻¹ B := by
  set x : 𝕜⸨X⸩ := HahnSeries.single 1 1
  have hvx : Valued.v x ≤ exp (-1) := v_single_one_le
  have hx : IsTopologicallyNilpotent x := isTopologicallyNilpotent_of_valuation_le hvx
  have hf := hasSum_bInv_qPochhammerInf x x hx hx
  rw [(isUnit_qPochhammerInf hx hx).bInv_eq_inv_unit] at hf
  simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val] at hf
  have hne : ∀ n, (x; x)_n ≠ 0 := fun n h0 ↦ by
    have := valuation_qPochhammer (hvx.trans_lt exp_neg_one_lt_one)
      (hvx.trans exp_neg_one_lt_one.le) n
    rw [h0, map_zero] at this; exact zero_ne_one this
  have hf' : HasSum (fun n ↦ ((x; x)_n)⁻¹ * x ^ n) ((x; x)_∞)⁻¹ := by
    refine hf.congr_fun fun n ↦ ?_
    rw [(isUnit_iff_ne_zero.mpr (hne n)).bInv_eq_inv_unit]
    simp only [IsUnit.unit_spec, Units.val_inv_eq_inv_val]
  set r := ‖Q‖
  have hr0 : 0 ≤ r := norm_nonneg _
  have hl : ∀ n, LEv (((x; x)_n)⁻¹ * x ^ n) Q (((Q; Q)_n)⁻¹ * Q ^ n)
      ((∏ i ∈ range n, (1 - r ^ (i + 1))⁻¹) * r ^ n) := fun n ↦
    (LEv.inv_qPochhammer hQ n).mul (LEv.X_pow Q n)
  have hreal := hasSum_inv_qPochhammerInf (𝕜 := ℝ) (q := r) (by rwa [Real.norm_of_nonneg hr0])
    (y := r) (by rwa [Real.norm_of_nonneg hr0])
  have hB : Summable fun n ↦ (∏ i ∈ range n, (1 - r ^ (i + 1))⁻¹) * r ^ n := by
    refine hreal.summable.congr fun n ↦ ?_
    rw [qPochhammer, div_eq_mul_inv, mul_comm, ← prod_inv_distrib]
    simp only [← pow_succ']
  obtain ⟨h1, -, -⟩ := LEv.hasSum hf' hl hB
  have hval := hasSum_inv_qPochhammerInf hQ hQ
  have : ∑' n, ((Q; Q)_n)⁻¹ * Q ^ n = (qPochhammerInf Q Q)⁻¹ := by
    rw [← hval.tsum_eq]; exact tsum_congr fun n ↦ by rw [div_eq_mul_inv, mul_comm]
  rw [this] at h1
  exact ⟨_, h1⟩

omit [CompleteSpace 𝕜] in
/-- **Laurent series with a pole at `0`**: if `xᵐ f` evaluates to `v` at `Q ≠ 0`, then
`Σ_{k∈ℤ} [X^k]f Q^k = v/Qᵐ`, absolutely. -/
theorem LEv.hasSum_int {f : 𝕜⸨X⸩} {Q v : 𝕜} {B : ℝ} {m : ℕ}
    (hv : LEv ((HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ m * f) Q v B) (hQ : Q ≠ 0) :
    HasSum (fun k : ℤ ↦ f.coeff k * Q ^ k) (v / Q ^ m) ∧
      Summable (fun k : ℤ ↦ ‖f.coeff k * Q ^ k‖) := by
  have hX : (HahnSeries.single 1 1 : 𝕜⸨X⸩) ^ m = HahnSeries.single (m : ℤ) 1 := by
    rw [HahnSeries.single_pow, one_pow, nsmul_eq_mul, mul_one]
  rw [hX] at hv
  have hc : ∀ k : ℤ, (HahnSeries.single (m : ℤ) (1 : 𝕜) * f).coeff (k + m) = f.coeff k :=
    fun k ↦ by rw [HahnSeries.coeff_single_mul_add, one_mul]
  set g : ℕ → ℤ := fun j ↦ (j : ℤ) - m
  have hg : Function.Injective g := fun a b h ↦ by simp only [g] at h; omega
  have hout : ∀ k ∉ Set.range g, f.coeff k = 0 := fun k hk ↦ by
    have hk' : k + m < 0 := by
      by_contra h0
      exact hk ⟨(k + m).toNat, by simp only [g]; omega⟩
    rw [← hc]; exact hv.1 _ hk'
  have hterm : ∀ j : ℕ, f.coeff (g j) * Q ^ (g j) =
      (HahnSeries.single (m : ℤ) (1 : 𝕜) * f).coeff (j : ℤ) * Q ^ j / Q ^ m := fun j ↦ by
    rw [show ((j : ℕ) : ℤ) = g j + m by simp only [g]; ring, hc, zpow_sub₀ hQ, zpow_natCast,
      zpow_natCast]
    ring
  constructor
  · rw [← hg.hasSum_iff fun k hk ↦ by rw [hout k hk, zero_mul]]
    exact (hv.2.2.2.div_const (Q ^ m)).congr_fun fun j ↦ (hterm j).symm ▸ rfl
  · rw [← hg.summable_iff fun k hk ↦ by rw [hout k hk, zero_mul, norm_zero]]
    refine (hv.2.1.div_const ‖Q ^ m‖).congr fun j ↦ ?_
    simp only [Function.comp_apply, hterm, norm_div]

end QSeries.Analytic
