module

public import MockTheta.BlrRadialSplit
import Mathlib.Tactic

/-!
# BLR `k = 1` paper, radial limits: the part `a, b > m` of `T_δ` tends to `0`

For `Q = ζ e^{−t}`: `Σ_{a,b > m} |Q^{ab} (Q^{a+b+δ}; Q)_∞| → 0` as `t → 0⁺`. With the split bound
of `BlrRadialEst.lean` and `e^{−z} ≤ (β/z)^β` (`β = α/m`, `α = m + 1/2`), each term is at most
`M₁(t) e^{−t(i+1)(j+1)/4} + ε(t) e^{−t(i+1)(j+1)}` (`a = i + m + 1`, `b = j + m + 1`), and
`M₁(t) ≍ t^{β}`, `Σ e^{−l(i+1)(j+1)} ≤ (1 + log(1 + 1/l))/l`.
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset

/-- `ε(t) = (1 + 1/t)^K e^{−2^{−m}/(m² t)}`. -/
noncomputable def bld_eps (K m : ℕ) (t : ℝ) : ℝ :=
  (1 + 1 / t) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t)))

/-- `M₁(t) = 2^K (β m² t)^β e^{t(α² + αδ)}`, `α = m + 1/2`, `β = α/m`. -/
noncomputable def bld_M1 (K m δ : ℕ) (t : ℝ) : ℝ :=
  2 ^ K * (((m : ℝ) + 1 / 2) / m * m ^ 2 * t) ^ (((m : ℝ) + 1 / 2) / m) *
    Real.exp (t * (((m : ℝ) + 1 / 2) ^ 2 + ((m : ℝ) + 1 / 2) * δ))

/-- `e^{−z} ≤ (β/z)^β` for `z, β > 0`. -/
lemma bld_exp_neg_le_rpow {z β : ℝ} (hz : 0 < z) (hβ : 0 < β) :
    Real.exp (-z) ≤ (β / z) ^ β := by
  have h1 : z / β ≤ Real.exp (z / β) := by
    have := Real.add_one_le_exp (z / β); linarith
  have h2 : (z / β) ^ β ≤ Real.exp z := by
    calc (z / β) ^ β ≤ Real.exp (z / β) ^ β :=
          Real.rpow_le_rpow (by positivity) h1 hβ.le
      _ = Real.exp z := by rw [← Real.exp_mul, div_mul_cancel₀ _ hβ.ne']
  rw [Real.exp_neg, show β / z = (z / β)⁻¹ by rw [inv_div], Real.inv_rpow (by positivity)]
  exact inv_anti₀ (by positivity) h2

lemma bld_exponent_ineq {t : ℝ} (ht : 0 ≤ t) {m : ℕ} (hm : 0 < m) (δ i j : ℕ) :
    -(t * (((i + m + 1) * (j + m + 1) : ℕ) : ℝ)) +
        ((m : ℝ) + 1 / 2) / m * (m * ((i + m + (j + m) + 2 + δ : ℕ) : ℝ) * t) ≤
      t * (((m : ℝ) + 1 / 2) ^ 2 + ((m : ℝ) + 1 / 2) * δ) - t / 4 * ((i + 1) * (j + 1)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have e : ((m : ℝ) + 1 / 2) / m * (m * ((i + m + (j + m) + 2 + δ : ℕ) : ℝ) * t) =
      ((m : ℝ) + 1 / 2) * ((i + m + (j + m) + 2 + δ : ℕ) : ℝ) * t := by field_simp
  rw [e]
  push_cast
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith [mul_nonneg ht (mul_nonneg hi hj), mul_nonneg ht hi, mul_nonneg ht hj]

variable {m : ℕ} {ζ : ℂ}

/-- **The bound for one term** of the part `a, b > m`. -/
lemma bld_term_bound (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {K : ℕ}
    (hK : ∀ t : ℝ, 0 < t → ∀ n : ℕ, 1 ≤ n →
      ‖bld_pinf (bld_Q ζ t) n‖ ≤ 2 ^ K * Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t))) +
        (1 + 1 / t) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))))
    {t : ℝ} (ht : 0 < t) (δ i j : ℕ) :
    ‖bld_g δ (bld_Q ζ t) (i + m) (j + m)‖ ≤
      bld_M1 K m δ t * Real.exp (-(t / 4)) ^ ((i + 1) * (j + 1)) +
        bld_eps K m t * Real.exp (-t) ^ ((i + 1) * (j + 1)) := by
  set n := i + m + (j + m) + 2 + δ with hn
  set N := (i + m + 1) * (j + m + 1) with hN
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set z := Real.exp (-(m * n * t)) / (m ^ 2 * t) with hz
  have hz0 : 0 < z := by positivity
  set α : ℝ := (m : ℝ) + 1 / 2 with hα
  set β : ℝ := α / m with hβ
  have hβ0 : 0 < β := by positivity
  have hP := hK t ht n (by omega)
  have hr : ‖bld_Q ζ t ^ N‖ = Real.exp (-t) ^ N := by rw [norm_pow, bld_norm_Q hm hζ]
  have hg : ‖bld_g δ (bld_Q ζ t) (i + m) (j + m)‖ =
      Real.exp (-t) ^ N * ‖bld_pinf (bld_Q ζ t) n‖ := by
    rw [bld_g, norm_mul, hr]
  rw [hg]
  have hrN : Real.exp (-t) ^ N = Real.exp (-(t * (N : ℝ))) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  -- the `ε` part
  have h1 : Real.exp (-t) ^ N * bld_eps K m t ≤
      bld_eps K m t * Real.exp (-t) ^ ((i + 1) * (j + 1)) := by
    have hle : Real.exp (-t) ^ N ≤ Real.exp (-t) ^ ((i + 1) * (j + 1)) :=
      pow_le_pow_of_le_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)).le
        (by rw [hN]; exact Nat.mul_le_mul (by omega) (by omega))
    have heps : 0 ≤ bld_eps K m t := by unfold bld_eps; positivity
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left hle heps
  -- the main part
  have hzb : Real.exp (-z) ≤ (β * m ^ 2 * t) ^ β * Real.exp (β * (m * n * t)) := by
    refine (bld_exp_neg_le_rpow hz0 hβ0).trans_eq ?_
    rw [show β * (m * n * t) = (m * n * t) * β by ring, Real.exp_mul,
      ← Real.mul_rpow (by positivity) (Real.exp_pos _).le]
    congr 1
    rw [hz, div_div_eq_mul_div, Real.exp_neg, div_inv_eq_mul]
    ring
  have h2 : Real.exp (-t) ^ N * (2 ^ K * Real.exp (-z)) ≤
      bld_M1 K m δ t * Real.exp (-(t / 4)) ^ ((i + 1) * (j + 1)) := by
    calc Real.exp (-t) ^ N * (2 ^ K * Real.exp (-z))
        ≤ Real.exp (-t) ^ N * (2 ^ K * ((β * m ^ 2 * t) ^ β * Real.exp (β * (m * n * t)))) := by
          gcongr
      _ = 2 ^ K * (β * m ^ 2 * t) ^ β *
            Real.exp (-(t * (N : ℝ)) + β * (m * n * t)) := by
          rw [hrN, Real.exp_add]; ring
      _ ≤ 2 ^ K * (β * m ^ 2 * t) ^ β *
            Real.exp (t * (α ^ 2 + α * δ) - t / 4 * ((i + 1) * (j + 1))) := by
          gcongr
          exact bld_exponent_ineq ht.le hm δ i j
      _ = _ := by
          have hM : bld_M1 K m δ t = 2 ^ K * (β * m ^ 2 * t) ^ β *
              Real.exp (t * (α ^ 2 + α * δ)) := rfl
          rw [hM, sub_eq_add_neg, Real.exp_add, ← Real.exp_nat_mul]
          have e : -(t / 4 * ((i + 1) * (j + 1))) =
              (((i + 1) * (j + 1) : ℕ) : ℝ) * -(t / 4) := by push_cast; ring
          rw [e]; ring
  have hsplit : Real.exp (-t) ^ N * ‖bld_pinf (bld_Q ζ t) n‖ ≤
      Real.exp (-t) ^ N * (2 ^ K * Real.exp (-z)) + Real.exp (-t) ^ N * bld_eps K m t := by
    rw [← mul_add]
    gcongr
    exact hP
  linarith

/-- `M₁(t) · (1 + log(1 + 4/t))/(t/4) ≤ c₁ t^{1/(2m)} (1 + log 5 − log t)` for `0 < t < 1`. -/
lemma bld_M1_le (hm : 0 < m) (K δ : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    bld_M1 K m δ t * ((1 + Real.log (1 + 1 / (t / 4))) / (t / 4)) ≤
      4 * 2 ^ K * ((((m : ℝ) + 1 / 2) / m * m ^ 2) ^ (((m : ℝ) + 1 / 2) / m) *
        Real.exp (((m : ℝ) + 1 / 2) ^ 2 + ((m : ℝ) + 1 / 2) * δ)) *
        (t ^ (((m : ℝ) + 1 / 2) / m - 1) * (1 + Real.log 5 - Real.log t)) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set α : ℝ := (m : ℝ) + 1 / 2 with hα
  set β : ℝ := α / m with hβ
  have hM : bld_M1 K m δ t = 2 ^ K * (β * m ^ 2 * t) ^ β * Real.exp (t * (α ^ 2 + α * δ)) := rfl
  have hlog : Real.log (1 + 1 / (t / 4)) ≤ Real.log 5 - Real.log t := by
    rw [← Real.log_div (by norm_num) ht.ne']
    refine Real.log_le_log (by positivity) ?_
    rw [one_div_div]
    have e : (5 : ℝ) / t - (1 + 4 / t) = (1 - t) / t := by field_simp; ring
    have : 0 ≤ (1 - t) / t := div_nonneg (by linarith) ht.le
    linarith
  have hA : 0 ≤ 1 + Real.log 5 - Real.log t := by
    have := Real.log_nonpos ht.le ht1.le
    have := Real.log_nonneg (show (1 : ℝ) ≤ 5 by norm_num); linarith
  have hexp : Real.exp (t * (α ^ 2 + α * δ)) ≤ Real.exp (α ^ 2 + α * δ) := by
    gcongr
    have : 0 ≤ α ^ 2 + α * δ := by positivity
    nlinarith
  have hrp : (β * m ^ 2 * t) ^ β = (β * m ^ 2) ^ β * t ^ β :=
    Real.mul_rpow (by positivity) ht.le
  have hsub : t ^ (β - 1) = t ^ β / t := Real.rpow_sub_one ht.ne' β
  rw [hM, hrp, hsub]
  have h1 : (1 + Real.log (1 + 1 / (t / 4))) / (t / 4) ≤ (1 + Real.log 5 - Real.log t) * 4 / t := by
    rw [div_div_eq_mul_div]
    gcongr
    linarith
  have h2 : 0 ≤ (1 + Real.log (1 + 1 / (t / 4))) / (t / 4) := by
    have : 0 ≤ Real.log (1 + 1 / (t / 4)) := Real.log_nonneg (by
      have : 0 ≤ 1 / (t / 4) := by positivity
      linarith)
    positivity
  calc 2 ^ K * ((β * m ^ 2) ^ β * t ^ β) * Real.exp (t * (α ^ 2 + α * δ)) *
        ((1 + Real.log (1 + 1 / (t / 4))) / (t / 4))
      ≤ 2 ^ K * ((β * m ^ 2) ^ β * t ^ β) * Real.exp (α ^ 2 + α * δ) *
        ((1 + Real.log 5 - Real.log t) * 4 / t) := by gcongr
    _ = _ := by field_simp

/-- `ε(t) · (1 + log(1 + 1/t))/t ≤ 2^{K+1} (1/t)^{K+2} e^{−a/t}` for `0 < t < 1`. -/
lemma bld_eps_le (K : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t < 1) :
    bld_eps K m t * ((1 + Real.log (1 + 1 / t)) / t) ≤
      2 ^ (K + 1) * ((1 / t) ^ (K + 2) * Real.exp (-((1 / 2) ^ m / m ^ 2 / t))) := by
  have hlog : Real.log (1 + 1 / t) ≤ 1 / t := by
    have := Real.log_le_sub_one_of_pos (show 0 < 1 + 1 / t by positivity); linarith
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hb : 1 + 1 / t ≤ 2 * (1 / t) := by linarith
  have hl0 : 0 ≤ Real.log (1 + 1 / t) := Real.log_nonneg (by linarith)
  unfold bld_eps
  rw [div_div]
  calc (1 + 1 / t) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) * ((1 + Real.log (1 + 1 / t)) / t)
      ≤ (2 * (1 / t)) ^ K * Real.exp (-((1 / 2) ^ m / (m ^ 2 * t))) * ((2 * (1 / t)) / t) := by
        gcongr; linarith
    _ = _ := by ring

/-- **The part `a, b > m` tends to `0`**, uniformly in `‖x‖ ≤ 1`. -/
lemma bld_interior (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) (δ : ℕ) :
    ∃ F : ℝ → ℝ, Tendsto F (𝓝[>] 0) (𝓝 0) ∧ ∀ t : ℝ, 0 < t → t < 1 → ∀ x : ℂ, ‖x‖ ≤ 1 →
      ‖∑' p : ℕ × ℕ, x ^ (p.1 + m + δ) * bld_g δ (bld_Q ζ t) (p.1 + m) (p.2 + m)‖ ≤ F t := by
  obtain ⟨K, hK⟩ := bld_pinf_split hm hζ
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set c1 : ℝ := 4 * 2 ^ K * ((((m : ℝ) + 1 / 2) / m * m ^ 2) ^ (((m : ℝ) + 1 / 2) / m) *
        Real.exp (((m : ℝ) + 1 / 2) ^ 2 + ((m : ℝ) + 1 / 2) * δ))
  have hρ : 0 < ((m : ℝ) + 1 / 2) / m - 1 := by
    rw [div_sub_one hm'.ne']; exact div_pos (by linarith) hm'
  refine ⟨fun t ↦ c1 * (t ^ (((m : ℝ) + 1 / 2) / m - 1) * (1 + Real.log 5 - Real.log t)) +
    2 ^ (K + 1) * ((1 / t) ^ (K + 2) * Real.exp (-((1 / 2) ^ m / m ^ 2 / t))), ?_, ?_⟩
  · have := ((bld_tendsto_rpow_log hρ (1 + Real.log 5)).const_mul c1).add
      ((bld_tendsto_pow_exp (K + 2) (show (0 : ℝ) < (1 / 2) ^ m / m ^ 2 by positivity)).const_mul
        (2 ^ (K + 1)))
    simpa using this
  · intro t ht ht1 x hx
    obtain ⟨hs4, hS4⟩ := bld_Dsum (show 0 < t / 4 by positivity)
    obtain ⟨hs1, hS1⟩ := bld_Dsum ht
    have hsum := (hs4.mul_left (bld_M1 K m δ t)).add (hs1.mul_left (bld_eps K m t))
    refine (tsum_of_norm_bounded hsum.hasSum fun p ↦ ?_).trans ?_
    · rw [norm_mul, norm_pow]
      exact (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)).trans
        (bld_term_bound hm hζ hK ht δ p.1 p.2)
    · rw [hs4.mul_left _ |>.tsum_add (hs1.mul_left _), tsum_mul_left, tsum_mul_left]
      have hM0 : 0 ≤ bld_M1 K m δ t := by unfold bld_M1; positivity
      have he0 : 0 ≤ bld_eps K m t := by unfold bld_eps; positivity
      have a1 := mul_le_mul_of_nonneg_left hS4 hM0
      have a2 := mul_le_mul_of_nonneg_left hS1 he0
      have b1 := bld_M1_le hm K δ ht ht1
      have b2 := bld_eps_le (m := m) K ht ht1
      linarith

end MockTheta.BlrRadial
