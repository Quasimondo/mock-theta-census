module

public import MockTheta.BlrRadialBound
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# BLR `k = 1` paper, radial limits: estimates near `t = 0`

From Lemma P339 (1): `‖(Qⁿ; Q)_∞‖ ≤ 2^K exp(−e^{−mnt}/(m² t)) + (1 + 1/t)^K exp(−2^{−m}/(m² t))`
for `Q = ζ e^{−t}` and all `n ≥ 1` (split at `e^{−nt} = 1/2`), and the sum
`Σ_{i,j ≥ 0} x^{(i+1)(j+1)} ≤ (1 + log(1 + 1/l))/l` for `x = e^{−l}`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset

/-- `Q = ζ e^{−t}`. -/
noncomputable def bld_Q (ζ : ℂ) (t : ℝ) : ℂ := ζ * (Real.exp (-t) : ℂ)

variable {m : ℕ} {ζ : ℂ}

lemma bld_norm_Q (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (t : ℝ) :
    ‖bld_Q ζ t‖ = Real.exp (-t) := by
  rw [bld_Q, norm_mul, hζ.norm'_eq_one hm.ne', one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

lemma bld_norm_Q_lt (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t) :
    ‖bld_Q ζ t‖ < 1 := by
  rw [bld_norm_Q hm hζ]; exact Real.exp_lt_one_iff.mpr (by linarith)

lemma bld_tendsto_Q : Tendsto (bld_Q ζ) (𝓝[>] 0) (𝓝 ζ) := by
  change Tendsto (fun t : ℝ ↦ ζ * (Real.exp (-t) : ℂ)) _ _
  have h := ((by fun_prop : Continuous fun t : ℝ ↦ ζ * (Real.exp (-t) : ℂ)).tendsto 0).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  rwa [neg_zero, Real.exp_zero, Complex.ofReal_one, mul_one] at h

/-- `1/(1 − e^{−s}) ≤ 1 + 1/s` for `s > 0`. -/
lemma bld_inv_one_sub_exp_le {s : ℝ} (hs : 0 < s) :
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

/-- **The split bound**:
`‖(Qⁿ; Q)_∞‖ ≤ 2^K e^{−e^{−mnt}/(m² t)} + (1 + 1/t)^K e^{−2^{−m}/(m² t)}`. -/
lemma bld_pinf_split (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ K : ℕ, ∀ t : ℝ, 0 < t → ∀ n : ℕ, 1 ≤ n →
      ‖bld_pinf (bld_Q ζ t) n‖ ≤ 2 ^ K * Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t))) +
        (1 + 1 / t) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) := by
  obtain ⟨C, hC, h⟩ := bld_norm_pinf_le_exp hm hζ
  refine ⟨⌈C⌉₊, fun t ht n hn ↦ ?_⟩
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  set u := Real.exp (-(n * t)) with hu
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by nlinarith)
  have het : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hu1' : u < 1 := hu1.trans_lt het
  set X := Real.exp (-(m * n * t)) / (m ^ 2 * t) with hX
  set L := Real.log (1 / (1 - u)) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by rw [le_div_iff₀ (by linarith)]; linarith)
  have hP' : ‖bld_pinf (bld_Q ζ t) n‖ ≤ Real.exp (-X) * (1 / (1 - u)) ^ ⌈C⌉₊ := by
    calc _ ≤ Real.exp (-X + C * L) := h t ht n hn
      _ ≤ Real.exp (-X + (⌈C⌉₊ : ℝ) * L) := by
          gcongr; exact Nat.le_ceil C
      _ = _ := by
          rw [Real.exp_add, Real.exp_nat_mul, hL, Real.exp_log (by
            exact div_pos one_pos (by linarith))]
  have hX0 : 0 ≤ X := by positivity
  have hs1 : 0 ≤ (1 + 1 / t) ^ ⌈C⌉₊ * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) := by positivity
  have hs2 : 0 ≤ 2 ^ ⌈C⌉₊ * Real.exp (-X) := by positivity
  by_cases hhalf : u ≤ 1 / 2
  · have h2 : 1 / (1 - u) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
    have : Real.exp (-X) * (1 / (1 - u)) ^ ⌈C⌉₊ ≤ Real.exp (-X) * 2 ^ ⌈C⌉₊ := by
      gcongr
    linarith [mul_comm (Real.exp (-X)) (2 ^ ⌈C⌉₊)]
  · push Not at hhalf
    have hum : Real.exp (-(m * n * t)) = u ^ m := by
      rw [hu, ← Real.exp_nat_mul]; congr 1; ring
    have hX' : (1 / 2) ^ m / (m ^ 2 * t) ≤ X := by
      rw [hX, hum]
      have hm' : (0 : ℝ) < m := by exact_mod_cast hm
      gcongr
    have h1u : 1 / (1 - u) ≤ 1 + 1 / t := by
      refine le_trans ?_ (bld_inv_one_sub_exp_le ht)
      gcongr
    have : Real.exp (-X) * (1 / (1 - u)) ^ ⌈C⌉₊ ≤
        Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) * (1 + 1 / t) ^ ⌈C⌉₊ := by
      gcongr
    linarith [mul_comm (Real.exp (-((1 / 2) ^ m / (m ^ 2 * t)))) ((1 + 1 / t) ^ ⌈C⌉₊)]

/-- `(1/t)^N e^{−a/t} → 0` as `t → 0⁺`. -/
lemma bld_tendsto_pow_exp (N : ℕ) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ ↦ (1 / t) ^ N * Real.exp (-(a / t))) (𝓝[>] 0) (𝓝 0) := by
  have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero N).comp
    ((tendsto_inv_nhdsGT_zero (𝕜 := ℝ)).const_mul_atTop ha)
  have h2 := h1.const_mul (a⁻¹ ^ N)
  rw [mul_zero] at h2
  refine h2.congr fun t ↦ ?_
  simp only [Function.comp, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ ha.ne', one_mul,
    div_eq_mul_inv]

/-- `t^ρ (A − log t) → 0` as `t → 0⁺`, `ρ > 0`. -/
lemma bld_tendsto_rpow_log {ρ : ℝ} (hρ : 0 < ρ) (A : ℝ) :
    Tendsto (fun t : ℝ ↦ t ^ ρ * (A - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  have h1 : Tendsto (fun t : ℝ ↦ t ^ ρ) (𝓝[>] 0) (𝓝 0) := by
    have := (Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto
    rw [Real.zero_rpow hρ.ne'] at this
    exact this.mono_left nhdsWithin_le_nhds
  have h2 := tendsto_log_mul_rpow_nhdsGT_zero hρ
  have := (h1.const_mul A).sub h2
  simp only [mul_zero, sub_zero] at this
  exact this.congr fun t ↦ by ring

/-- `Σ_{i,j ≥ 0} x^{(i+1)(j+1)} ≤ (1 + log(1 + 1/l))/l` for `x = e^{−l}`, `l > 0`. -/
lemma bld_Dsum {l : ℝ} (hl : 0 < l) :
    Summable (fun p : ℕ × ℕ ↦ Real.exp (-l) ^ ((p.1 + 1) * (p.2 + 1))) ∧
      ∑' p : ℕ × ℕ, Real.exp (-l) ^ ((p.1 + 1) * (p.2 + 1)) ≤ (1 + Real.log (1 + 1 / l)) / l := by
  set x := Real.exp (-l) with hx
  have hx0 : 0 < x := Real.exp_pos _
  have hx1 : x < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hy : ∀ i : ℕ, x ^ (i + 1) = Real.exp (-(l * (i + 1))) := fun i ↦ by
    rw [hx, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hy1 : ∀ i : ℕ, x ^ (i + 1) < 1 := fun i ↦ pow_lt_one₀ hx0.le hx1 (by omega)
  -- the fibres
  have hfib : ∀ i : ℕ, HasSum (fun j : ℕ ↦ x ^ ((i + 1) * (j + 1)))
      (x ^ (i + 1) * (1 - x ^ (i + 1))⁻¹) := fun i ↦ by
    have := (hasSum_geometric_of_lt_one (pow_nonneg hx0.le _) (hy1 i)).mul_left (x ^ (i + 1))
    refine this.congr_fun fun j ↦ ?_
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hfle : ∀ i : ℕ, x ^ (i + 1) * (1 - x ^ (i + 1))⁻¹ ≤
      x ^ (i + 1) + l⁻¹ * (x ^ (i + 1) / (i + 1)) := fun i ↦ by
    have hs : (0 : ℝ) < l * (i + 1) := by positivity
    have := bld_inv_one_sub_exp_le hs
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
    have := bld_inv_one_sub_exp_le hl
    rw [← hx, one_div] at this
    have e : x * (1 - x)⁻¹ = (1 - x)⁻¹ - 1 := by field_simp; ring
    rw [e, ← one_div l]; linarith
  have h2 : -Real.log (1 - x) ≤ Real.log (1 + 1 / l) := by
    rw [← Real.log_inv]
    exact Real.log_le_log (inv_pos.mpr (by linarith)) (by
      have := bld_inv_one_sub_exp_le hl; rwa [← hx, one_div] at this)
  have : 0 ≤ l⁻¹ := inv_nonneg.mpr hl.le
  calc x * (1 - x)⁻¹ + l⁻¹ * -Real.log (1 - x) ≤ l⁻¹ + l⁻¹ * Real.log (1 + 1 / l) :=
        add_le_add h1 (mul_le_mul_of_nonneg_left h2 this)
    _ = _ := by rw [add_div, one_div l, div_eq_inv_mul]

end MockTheta.BlrRadial
