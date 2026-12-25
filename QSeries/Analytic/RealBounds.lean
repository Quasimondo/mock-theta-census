module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic

/-!
# Elementary real estimates for radial limits

Small real-variable facts used for `q`-series as `q = ζ e^{−t}` tends radially to a root of
unity:

* `one_div_one_sub_exp_neg_le`: `1/(1 − e^{−s}) ≤ 1 + 1/s` for `s > 0`;
* `tendsto_one_div_pow_mul_exp_neg_div`: `(1/t)^N e^{−a/t} → 0` as `t → 0⁺`;
* `tendsto_rpow_mul_sub_log`: `t^ρ (A − log t) → 0` as `t → 0⁺`, `ρ > 0`;
* `summable_exp_neg_pow_succ_mul_succ`, `tsum_exp_neg_pow_succ_mul_succ_le`: with `x = e^{−l}`,
  `Σ_{i,j ≥ 0} x^{(i+1)(j+1)} ≤ (1 + log(1 + 1/l))/l` (the generating function of the number of
  divisors, at `x`).

Source: `MockTheta/BlrRadialEst.lean`.
-/

@[expose] public section

namespace QSeries.Analytic

open Filter Topology

/-- `1/(1 − e^{−s}) ≤ 1 + 1/s` for `s > 0`. -/
theorem one_div_one_sub_exp_neg_le {s : ℝ} (hs : 0 < s) :
    1 / (1 - Real.exp (-s)) ≤ 1 + 1 / s := by
  have he : Real.exp (-s) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1 : Real.exp (-s) * (1 + s) ≤ 1 := by
    have := Real.add_one_le_exp s
    calc Real.exp (-s) * (1 + s) ≤ Real.exp (-s) * Real.exp s := by gcongr; linarith
      _ = 1 := by rw [← Real.exp_add]; simp
  rw [div_le_iff₀ (by linarith)]
  have e : (1 + 1 / s) * (1 - Real.exp (-s)) = 1 + (1 - Real.exp (-s) * (1 + s)) / s := by
    field_simp; ring
  rw [e]
  have : 0 ≤ (1 - Real.exp (-s) * (1 + s)) / s := div_nonneg (by linarith) hs.le
  linarith

/-- `(1/t)^N e^{−a/t} → 0` as `t → 0⁺`, for `a > 0`. -/
theorem tendsto_one_div_pow_mul_exp_neg_div (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (1 / t) ^ N * Real.exp (-(a / t))) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
    ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop ha)
  have h2 := h1.const_mul (a⁻¹ ^ N)
  rw [mul_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp only [Function.comp, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_mul,
    div_eq_mul_inv]

/-- `t^ρ (A − log t) → 0` as `t → 0⁺`, for `ρ > 0`. -/
theorem tendsto_rpow_mul_sub_log {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ ρ * (A - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ ρ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto
    rw [Real.zero_rpow hρ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero hρ
  have := (h1.const_mul A).sub h2
  simp only [mul_zero, sub_zero] at this
  exact this.congr fun t ↦ by ring

private lemma exp_neg_divisor_sum {l : ℝ} (hl : 0 < l) :
    Summable (fun p : ℕ × ℕ ↦ Real.exp (-l) ^ ((p.1 + 1) * (p.2 + 1))) ∧
      ∑' p : ℕ × ℕ, Real.exp (-l) ^ ((p.1 + 1) * (p.2 + 1)) ≤
        (1 + Real.log (1 + 1 / l)) / l := by
  set x := Real.exp (-l) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy : ∀ i : ℕ, x ^ (i + 1) = Real.exp (-(l * (i + 1))) := fun i ↦ by
    rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hy1 : ∀ i : ℕ, x ^ (i + 1) < 1 := fun i ↦ pow_lt_one₀ hx0.le hx1 (by omega)
  have hfib : ∀ i : ℕ, HasSum (fun j : ℕ ↦ x ^ ((i + 1) * (j + 1)))
      (x ^ (i + 1) * (1 - x ^ (i + 1))⁻¹) := fun i ↦ by
    have := (hasSum_geometric_of_lt_one (pow_nonneg hx0.le _) (hy1 i)).mul_left (x ^ (i + 1))
    refine this.congr_fun fun j ↦ ?_
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hfle : ∀ i : ℕ, x ^ (i + 1) * (1 - x ^ (i + 1))⁻¹ ≤
      x ^ (i + 1) + l⁻¹ * (x ^ (i + 1) / (i + 1)) := fun i ↦ by
    have hs : (0 : ℝ) < l * (i + 1) := by positivity
    have := one_div_one_sub_exp_neg_le hs
    rw [← hy i, one_div] at this
    calc x ^ (i + 1) * (1 - x ^ (i + 1))⁻¹ ≤ x ^ (i + 1) * (1 + 1 / (l * (i + 1))) := by
          gcongr
      _ = _ := by field_simp
  have hlog := Real.hasSum_pow_div_log_of_abs_lt_one (x := x) (by rwa [abs_of_pos hx0])
  have hgeo : HasSum (fun i : ℕ ↦ x ^ (i + 1)) (x * (1 - x)⁻¹) := by
    have := (hasSum_geometric_of_lt_one hx0.le hx1).mul_left x
    exact this.congr_fun fun i ↦ by rw [pow_succ']
  have hB := hgeo.add (hlog.mul_left l⁻¹)
  have hsum_fib : Summable fun i : ℕ ↦ x ^ (i + 1) * (1 - x ^ (i + 1))⁻¹ :=
    Summable.of_nonneg_of_le (fun i ↦ by
      have := hy1 i; have : 0 ≤ (1 - x ^ (i + 1))⁻¹ := inv_nonneg.mpr (by linarith)
      positivity) hfle hB.summable
  have hS : Summable (fun p : ℕ × ℕ ↦ x ^ ((p.1 + 1) * (p.2 + 1))) := by
    rw [summable_prod_of_nonneg (fun p ↦ by positivity)]
    refine ⟨fun i ↦ (hfib i).summable, ?_⟩
    simpa only [(hfib _).tsum_eq] using hsum_fib
  refine ⟨hS, ?_⟩
  rw [hS.tsum_prod' fun i ↦ (hfib i).summable]
  simp only [(hfib _).tsum_eq]
  refine (hsum_fib.tsum_le_tsum hfle hB.summable).trans ?_
  rw [hB.tsum_eq]
  have h1 : x * (1 - x)⁻¹ ≤ l⁻¹ := by
    have := one_div_one_sub_exp_neg_le hl
    rw [← hx, one_div] at this
    have e : x * (1 - x)⁻¹ = (1 - x)⁻¹ - 1 := by field_simp; ring
    rw [e, ← one_div l]; linarith
  have h2 : -Real.log (1 - x) ≤ Real.log (1 + 1 / l) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr (by linarith)) (by
      have := one_div_one_sub_exp_neg_le hl; rwa [← hx, one_div] at this)
  have : 0 ≤ l⁻¹ := inv_nonneg.mpr hl.le
  calc x * (1 - x)⁻¹ + l⁻¹ * -Real.log (1 - x) ≤ l⁻¹ + l⁻¹ * Real.log (1 + 1 / l) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 this)
    _ = _ := by rw [add_div, one_div l, div_eq_inv_mul]

/-- `Σ_{i,j ≥ 0} e^{−l(i+1)(j+1)}` converges for `l > 0`. -/
theorem summable_exp_neg_pow_succ_mul_succ {l : ℝ} (hl : 0 < l) :
    Summable fun p : ℕ × ℕ ↦ Real.exp (-l) ^ ((p.1 + 1) * (p.2 + 1)) :=
  (exp_neg_divisor_sum hl).1

/-- `Σ_{i,j ≥ 0} e^{−l(i+1)(j+1)} ≤ (1 + log(1 + 1/l))/l` for `l > 0`. -/
theorem tsum_exp_neg_pow_succ_mul_succ_le {l : ℝ} (hl : 0 < l) :
    ∑' p : ℕ × ℕ, Real.exp (-l) ^ ((p.1 + 1) * (p.2 + 1)) ≤ (1 + Real.log (1 + 1 / l)) / l :=
  (exp_neg_divisor_sum hl).2

end QSeries.Analytic
