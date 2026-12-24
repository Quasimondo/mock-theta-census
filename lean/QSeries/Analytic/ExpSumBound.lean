module

public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.ExpDecay
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic

/-!
# Polynomially weighted exponential sums and the upper incomplete gamma function

Elementary bounds of the kind used to show that modular, mock modular and false theta functions
grow at most like `y^{−B}·e^{D/y}` near the real axis.

* `rpow_le_mul_exp`: `x^A ≤ (1 + ⌈A⌉!)·eˣ` for `x ≥ 0`, `A ≥ 0`;
* `tsum_rpow_mul_exp_le`: `Σ_{n≥0} (n+1)^A·e^{−cy(n+1)} ≤ C·y^{−(A+1)}` for `0 < y` (`A ≥ 0`,
  `c > 0`), with summability;
* `upperGamma s u = Γ(s, u) = ∫_u^∞ t^{s−1}e^{−t} dt` and `upperGamma_le`:
  `0 ≤ Γ(s, u) ≤ C·(1 + u^{s−1})·e^{−u}` for `u > 0`.
-/

@[expose] public section

namespace QSeries.Analytic

open Real Set MeasureTheory Filter
open scoped Nat

noncomputable section

/-- `x^A ≤ (1 + ⌈A⌉!)·eˣ` for `x ≥ 0`, `A ≥ 0`. -/
lemma rpow_le_mul_exp {A x : ℝ} (hA : 0 ≤ A) (hx : 0 ≤ x) :
    x ^ A ≤ (1 + (⌈A⌉₊ ! : ℝ)) * Real.exp x := by
  set N := ⌈A⌉₊
  have hN : A ≤ N := Nat.le_ceil A
  have h1 : x ^ A ≤ 1 + x ^ N := by
    rcases le_total x 1 with h | h
    · have : x ^ A ≤ 1 := Real.rpow_le_one hx h hA
      linarith [pow_nonneg hx N]
    · have : x ^ A ≤ x ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le h hN
      rw [Real.rpow_natCast] at this; linarith
  have h2 : x ^ N ≤ (N ! : ℝ) * Real.exp x := by
    have := Real.pow_div_factorial_le_exp x hx N
    rwa [div_le_iff₀ (by positivity), mul_comm] at this
  have h3 : 1 ≤ Real.exp x := Real.one_le_exp hx
  nlinarith [Real.exp_pos x]

/-- `Σ_{n≥0} (n+1)^A·e^{−cy(n+1)} ≤ C·y^{−(A+1)}` for all `y > 0`, `A ≥ 0`, `c > 0`. -/
theorem tsum_rpow_mul_exp_le {A c : ℝ} (hA : 0 ≤ A) (hc : 0 < c) :
    ∃ C : ℝ, ∀ y : ℝ, 0 < y →
      Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ A * Real.exp (-(c * y * (n + 1)))) ∧
      ∑' n : ℕ, ((n : ℝ) + 1) ^ A * Real.exp (-(c * y * (n + 1))) ≤ C * y ^ (-(A + 1)) := by
  set M : ℝ := 1 + (⌈A⌉₊ ! : ℝ)
  have hM : 0 < M := by positivity
  refine ⟨M * (2 / c) ^ A * (2 / c), fun y hy ↦ ?_⟩
  set s := c * y / 2
  have hs : 0 < s := by positivity
  -- termwise bound
  have hb : ∀ n : ℕ, ((n : ℝ) + 1) ^ A * Real.exp (-(c * y * (n + 1))) ≤
      M * (2 / (c * y)) ^ A * Real.exp (-s) ^ (n + 1) := by
    intro n
    have hx : 0 ≤ s * ((n : ℝ) + 1) := by positivity
    have h := rpow_le_mul_exp hA hx
    rw [Real.mul_rpow hs.le (by positivity)] at h
    have hsA : 0 < s ^ A := Real.rpow_pos_of_pos hs A
    have e1 : ((n : ℝ) + 1) ^ A ≤ M * (2 / (c * y)) ^ A * Real.exp (s * (n + 1)) := by
      have : (2 / (c * y)) ^ A = (s ^ A)⁻¹ := by
        rw [← Real.inv_rpow hs.le]; congr 1; simp only [s]; field_simp
      rw [this]
      rw [mul_comm (s ^ A)] at h
      calc ((n : ℝ) + 1) ^ A = ((n : ℝ) + 1) ^ A * s ^ A * (s ^ A)⁻¹ := by field_simp
        _ ≤ M * Real.exp (s * (n + 1)) * (s ^ A)⁻¹ := by gcongr
        _ = _ := by ring
    have e2 : Real.exp (-s) ^ (n + 1) = Real.exp (s * (n + 1)) * Real.exp (-(c * y * (n + 1))) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]; push_cast; congr 1; simp only [s]; ring
    rw [e2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right e1 (Real.exp_pos _).le
  have hq0 : 0 ≤ Real.exp (-s) := (Real.exp_pos _).le
  have hq1 : Real.exp (-s) < 1 := by
    have := Real.exp_lt_exp.2 (show -s < 0 by linarith); simpa using this
  have hg : Summable fun n : ℕ ↦ M * (2 / (c * y)) ^ A * Real.exp (-s) ^ (n + 1) :=
    ((summable_nat_add_iff 1).2 (summable_geometric_of_lt_one hq0 hq1)).mul_left _
  have hsum : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) ^ A * Real.exp (-(c * y * (n + 1)))) :=
    Summable.of_nonneg_of_le (fun n ↦ by positivity) hb hg
  refine ⟨hsum, (hsum.tsum_le_tsum hb hg).trans ?_⟩
  rw [tsum_mul_left]
  have hgeo : ∑' n : ℕ, Real.exp (-s) ^ (n + 1) ≤ 1 / s := by
    simp_rw [pow_succ]
    rw [tsum_mul_right, tsum_geometric_of_lt_one hq0 hq1]
    have h1 : s * Real.exp (-s) ≤ 1 - Real.exp (-s) := by
      have := Real.add_one_le_exp s
      have he : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
      nlinarith
    rw [inv_mul_eq_div, div_le_div_iff₀ (by linarith) hs]
    nlinarith
  have hyA : (2 / (c * y)) ^ A = (2 / c) ^ A * y ^ (-A) := by
    rw [div_mul_eq_div_div, Real.div_rpow (by positivity) hy.le, Real.rpow_neg hy.le,
      div_eq_mul_inv]
  calc M * (2 / (c * y)) ^ A * ∑' n : ℕ, Real.exp (-s) ^ (n + 1)
      ≤ M * (2 / (c * y)) ^ A * (1 / s) := by gcongr
    _ = M * (2 / c) ^ A * (2 / c) * y ^ (-(A + 1)) := by
      rw [hyA, Real.rpow_neg hy.le, Real.rpow_neg hy.le, Real.rpow_add hy, Real.rpow_one]
      simp only [s]; field_simp

/-- The upper incomplete gamma function `Γ(s, u) = ∫_u^∞ t^{s−1}e^{−t} dt`. -/
def upperGamma (s u : ℝ) : ℝ := ∫ t in Ioi u, t ^ (s - 1) * Real.exp (-t)

/-- `0 ≤ Γ(s, u) ≤ C·(1 + u^{s−1})·e^{−u}` for all `u > 0`. -/
theorem upperGamma_le (s : ℝ) :
    ∃ C : ℝ, ∀ u : ℝ, 0 < u →
      0 ≤ upperGamma s u ∧ upperGamma s u ≤ C * (1 + u ^ (s - 1)) * Real.exp (-u) := by
  set p := |s - 1|
  set M : ℝ := 1 + (⌈p⌉₊ ! : ℝ)
  have hM : 0 < M := by positivity
  set K : ℝ := 2 ^ p * (1 + 2 ^ p * M)
  have hK : 1 ≤ K := by
    have h1 : (1 : ℝ) ≤ 2 ^ p := Real.one_le_rpow (by norm_num) (abs_nonneg _)
    have h2 : 0 ≤ 2 ^ p * M := by positivity
    nlinarith
  refine ⟨2 * K, fun u hu ↦ ⟨setIntegral_nonneg measurableSet_Ioi fun t ht ↦ by
    have : 0 < t := hu.trans ht
    positivity, ?_⟩⟩
  -- pointwise bound on `t > u`
  set g : ℝ → ℝ := fun t ↦ K * (u ^ (s - 1) * Real.exp (-1 * t) +
    Real.exp (-u / 2) * Real.exp (-(1 / 2) * t))
  have hpt : ∀ t ∈ Ioi u, t ^ (s - 1) * Real.exp (-t) ≤ g t := by
    intro t ht
    have ht' : u < t := ht
    have htp : 0 < t := hu.trans ht'
    have hus : 0 ≤ u ^ (s - 1) := by positivity
    have hE : 0 ≤ Real.exp (-u / 2) * Real.exp (-(1 / 2) * t) := by positivity
    rcases le_or_gt s 1 with hs | hs
    · have h1 : t ^ (s - 1) ≤ u ^ (s - 1) :=
        Real.rpow_le_rpow_of_nonpos hu ht'.le (by linarith)
      have h2 : t ^ (s - 1) * Real.exp (-t) ≤ u ^ (s - 1) * Real.exp (-1 * t) := by
        rw [neg_one_mul]; gcongr
      simp only [g]
      nlinarith [mul_nonneg hus (Real.exp_pos (-1 * t)).le]
    · have hp : p = s - 1 := abs_of_pos (by linarith)
      -- `t^{s−1} ≤ 2^p·(u^p + (t−u)^p)` and `(t−u)^p ≤ 2^p·M·e^{(t−u)/2}`
      have hmax : t ^ p ≤ 2 ^ p * (u ^ p + (t - u) ^ p) := by
        have hm : t ≤ 2 * max u (t - u) := by
          rcases le_total u (t - u) with h | h
          · rw [max_eq_right h]; linarith
          · rw [max_eq_left h]; linarith
        have hm0 : 0 ≤ max u (t - u) := le_max_of_le_left hu.le
        calc t ^ p ≤ (2 * max u (t - u)) ^ p :=
              Real.rpow_le_rpow htp.le hm (abs_nonneg _)
          _ = 2 ^ p * (max u (t - u)) ^ p := Real.mul_rpow (by norm_num) hm0
          _ ≤ 2 ^ p * (u ^ p + (t - u) ^ p) := by
            gcongr
            rcases le_total u (t - u) with h | h
            · rw [max_eq_right h]; have := Real.rpow_nonneg hu.le p; linarith
            · rw [max_eq_left h]
              have := Real.rpow_nonneg (by linarith : (0 : ℝ) ≤ t - u) p; linarith
      have htu : (t - u) ^ p ≤ 2 ^ p * M * Real.exp ((t - u) / 2) := by
        have h := rpow_le_mul_exp (abs_nonneg (s - 1)) (by linarith : (0 : ℝ) ≤ (t - u) / 2)
        rw [Real.div_rpow (by linarith) (by norm_num)] at h
        have h2p : 0 < (2 : ℝ) ^ p := by positivity
        rw [div_le_iff₀ h2p] at h
        linarith
      have he1 : Real.exp ((t - u) / 2) * Real.exp (-t) =
          Real.exp (-u / 2) * Real.exp (-(1 / 2) * t) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have hupos : 0 ≤ u ^ p := by positivity
      have h2p : 0 ≤ (2 : ℝ) ^ p := by positivity
      have hexp := (Real.exp_pos (-t)).le
      simp only [g]
      rw [neg_one_mul, ← hp]
      calc t ^ p * Real.exp (-t) ≤ 2 ^ p * (u ^ p + (t - u) ^ p) * Real.exp (-t) := by
            gcongr
        _ ≤ 2 ^ p * (u ^ p + 2 ^ p * M * Real.exp ((t - u) / 2)) * Real.exp (-t) := by gcongr
        _ = 2 ^ p * (u ^ p * Real.exp (-t)) +
            2 ^ p * (2 ^ p * M) * (Real.exp (-u / 2) * Real.exp (-(1 / 2) * t)) := by
          rw [← he1]; ring
        _ ≤ K * (u ^ p * Real.exp (-t) + Real.exp (-u / 2) * Real.exp (-(1 / 2) * t)) := by
          have hA := mul_nonneg hupos hexp
          have hB : 0 ≤ Real.exp (-u / 2) * Real.exp (-(1 / 2) * t) := by positivity
          set X := u ^ p * Real.exp (-t)
          set E := Real.exp (-u / 2) * Real.exp (-(1 / 2) * t)
          rw [show K * (X + E) = 2 ^ p * X + 2 ^ p * (2 ^ p * M) * E +
            (2 ^ p * (2 ^ p * M) * X + 2 ^ p * E) by simp only [K]; ring]
          have := mul_nonneg (mul_nonneg h2p (mul_nonneg h2p hM.le)) hA
          have := mul_nonneg h2p hB
          linarith
  have hgi : IntegrableOn g (Ioi u) :=
    ((exp_neg_integrableOn_Ioi u one_pos).const_mul _ |>.add
      ((exp_neg_integrableOn_Ioi u (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _)).const_mul K
  have hle : upperGamma s u ≤ ∫ t in Ioi u, g t := by
    refine integral_mono_of_nonneg ?_ hgi ?_
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      have : 0 < t := hu.trans ht
      simp only [Pi.zero_apply]; positivity
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall hpt)
  have i1 := exp_neg_integrableOn_Ioi u one_pos
  have i2 := exp_neg_integrableOn_Ioi u (by norm_num : (0 : ℝ) < 1 / 2)
  have hint : ∫ t in Ioi u, g t = K * (u ^ (s - 1) * Real.exp (-u) +
      Real.exp (-u / 2) * (2 * Real.exp (-u / 2))) := by
    simp only [g]
    rw [integral_const_mul, integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul,
      integral_const_mul, integral_exp_mul_Ioi (by norm_num), integral_exp_mul_Ioi (by norm_num)]
    congr 2
    · simp
    · congr 1; field_simp
  have he : Real.exp (-u / 2) * Real.exp (-u / 2) = Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have hus : 0 ≤ u ^ (s - 1) := by positivity
  rw [hint] at hle
  have hE := (Real.exp_pos (-u)).le
  calc upperGamma s u ≤ _ := hle
    _ = K * (u ^ (s - 1) + 2) * Real.exp (-u) := by rw [← he]; ring
    _ ≤ 2 * K * (1 + u ^ (s - 1)) * Real.exp (-u) := by
      gcongr ?_ * _
      nlinarith

end

end QSeries.Analytic
