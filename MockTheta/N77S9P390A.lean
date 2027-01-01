module

public import MockTheta.N77S9P390D
import Mathlib.Tactic

/-!
# v281 Lemma P390 for `1.04 ≤ ε < π/2`

For these directions the bound is analytic. With `s = sin ε`, `c = cos ε`, `a₁ = π/(2c)`:

* `g₁(b) ≤ π²/(6s)` (`n74_k_g_le`);
* `g₂(a) ≤ Li₂(e^{−s a₁})/s ≤ e^{−s a₁}/((1 − e^{−s a₁}) s)` for `a ≥ a₁`
  (`n77_s9_g2_le_tail`): the integrand `−log|1 + e^{−uz}|` is `≤ 0` for `u ≤ a₁`
  (`Re e^{−uz} = e^{−su} cos(cu) ≥ 0`) and `≤ D(s, u)` beyond;
* `a² − ab + b²/2 ≥ a²/2 ≥ a₁²/2`.

At `ε ≥ 1.04` (`s ≥ 0.8623`, `c ≤ 0.5063`) this gives `Λ ≤ −2.074 + 1.908 + 0.099 < −0.02`.
-/

@[expose] public section

open Complex Filter Topology MeasureTheory Set QSeries.Ball QSeries.Ball.CBall
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N74

/-- `Re Li₂(y) ≤ y/(1 − y)` for `0 ≤ y < 1`. -/
lemma n77_s9_Li2_re_le {y : ℝ} (h0 : 0 ≤ y) (h1 : y < 1) :
    (MockTheta.V210.Li2 (y : ℂ)).re ≤ y / (1 - y) := by
  have hs := n74_k_Li2_hasSum (w := (y : ℂ)) (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h0]; exact h1.le)
  have hre := Complex.hasSum_re hs
  have e : ∀ m : ℕ, ((y : ℂ) ^ (m + 1) / ((m : ℂ) + 1) ^ 2).re =
      y ^ (m + 1) / ((m : ℝ) + 1) ^ 2 := by
    intro m
    have : (y : ℂ) ^ (m + 1) / ((m : ℂ) + 1) ^ 2 = ((y ^ (m + 1) / ((m : ℝ) + 1) ^ 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.ofReal_re]
  simp only [e] at hre
  have hg := (hasSum_geometric_of_lt_one h0 h1).mul_left y
  have hle : ∀ m : ℕ, y ^ (m + 1) / ((m : ℝ) + 1) ^ 2 ≤ y * y ^ m := by
    intro m
    rw [← pow_succ']
    apply div_le_self (pow_nonneg h0 _)
    have : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    nlinarith
  have := hasSum_le hle hre hg
  rw [div_eq_mul_inv]; exact this

/-- **The tail bound for `g₂`**: for `Re z > 0`, `Im z = −c < 0` and `a ≥ a₁ = π/(2c)`,
`g₂(a) ≤ Re Li₂(e^{−Re z·a₁})/Re z`. -/
lemma n77_s9_g2_le_tail {z : ℂ} (hz : 0 < z.re) {c : ℝ} (hc : 0 < c) (hzi : z.im = -c)
    {a : ℝ} (ha : π / (2 * c) ≤ a) :
    n74_k_g2 z a ≤ (MockTheta.V210.Li2 (Real.exp (-(z.re * (π / (2 * c)))) : ℂ)).re / z.re := by
  set a1 := π / (2 * c) with ha1def
  have ha1 : 0 < a1 := by positivity
  have ha0 : 0 ≤ a := ha1.le.trans ha
  rw [n74_k_g2_eq_gη]
  unfold n74_k_gη
  have hi1 := n74_k_intble_re (η := -1) (by simp) hz ha1.le
  have hi2 := n74_k_intble_re (η := -1) (by simp) hz ha0
  have hi12 := hi1.symm.trans hi2
  rw [← intervalIntegral.integral_add_adjacent_intervals hi1 hi12]
  have hpos : 0 ≤ ∫ u in (0 : ℝ)..a1, Real.log ‖1 - (-1 : ℂ) * cexp (-(u * z))‖ := by
    refine intervalIntegral.integral_nonneg ha1.le (fun u hu ↦ ?_)
    apply Real.log_nonneg
    have hw : 1 - (-1 : ℂ) * cexp (-(u * z)) = 1 + cexp (-(u * z)) := by ring
    rw [hw]
    have hre : 0 ≤ (cexp (-(u * z))).re := by
      rw [Complex.exp_re]
      apply mul_nonneg (Real.exp_pos _).le
      apply Real.cos_nonneg_of_mem_Icc
      have him : (-((u : ℂ) * z)).im = u * c := by simp [hzi]
      rw [him]
      have hu1 : u * c ≤ π / 2 := by
        have := mul_le_mul_of_nonneg_right hu.2 hc.le
        rw [ha1def, div_mul_eq_mul_div, mul_div_mul_right _ _ hc.ne'] at this
        linarith
      have hu0 : 0 ≤ u * c := mul_nonneg hu.1 hc.le
      constructor <;> linarith [Real.pi_pos]
    calc (1 : ℝ) ≤ (1 + cexp (-(u * z))).re := by simp only [add_re, one_re]; linarith
      _ ≤ ‖1 + cexp (-(u * z))‖ := Complex.re_le_norm _
  have hD1 := n74_k_D_intble hz ha1.le
  have hD2 := n74_k_D_intble hz ha0
  have hD12 := hD1.symm.trans hD2
  have h2 : -∫ u in a1..a, Real.log ‖1 - (-1 : ℂ) * cexp (-(u * z))‖ ≤
      ∫ u in a1..a, n74_k_D z.re u := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on ha hi12.neg hD12 (fun u hu ↦ ?_)
    have hu0 : 0 < u := ha1.trans_le hu.1
    exact (neg_le_abs _).trans (n74_k_abs_log_le_D (η := -1) (by simp) hz hu0)
  have h3 : ∫ u in a1..a, n74_k_D z.re u =
      (MockTheta.V210.Li2 (Real.exp (-(z.re * a1)) : ℂ)).re / z.re -
        (MockTheta.V210.Li2 (Real.exp (-(z.re * a)) : ℂ)).re / z.re := by
    rw [← intervalIntegral.integral_interval_sub_left hD2 hD1, n74_k_intD_eq hz ha0,
      n74_k_intD_eq hz ha1.le]
    ring
  have h4 := (n74_k_Li2_real (x := Real.exp (-(z.re * a))) (Real.exp_pos _).le
    (Real.exp_le_one_iff.2 (by nlinarith))).2
  have h5 : 0 ≤ (MockTheta.V210.Li2 (Real.exp (-(z.re * a)) : ℂ)).re / z.re := div_nonneg h4 hz.le
  linarith

/-- A ball check of `cos(p/10⁴) ≤ cHi/S` and `sLo/S ≤ sin(p/10⁴)`. -/
def n77_s9_trigOK (p : ℕ) (cHi sLo : ℤ) : Bool :=
  (expB8 (mulI (ofRat p 10000))).any fun E ↦ decide (E.re + E.rad ≤ cHi ∧ sLo ≤ E.im - E.rad)

lemma n77_s9_trigOK_spec {p : ℕ} {cHi sLo : ℤ} (h : n77_s9_trigOK p cHi sLo = true) :
    Real.cos ((p : ℝ) / 10000) ≤ (cHi : ℝ) / S ∧ (sLo : ℝ) / S ≤ Real.sin ((p : ℝ) / 10000) := by
  unfold n77_s9_trigOK at h
  rcases hE : expB8 (mulI (ofRat p 10000)) with _ | E
  · rw [hE] at h
    change false = true at h
    exact (Bool.false_ne_true h).elim
  · rw [hE] at h
    change decide (E.re + E.rad ≤ cHi ∧ sLo ≤ E.im - E.rad) = true at h
    simp only [decide_eq_true_eq] at h
    obtain ⟨-, c1, s1, -⟩ := n77_s9_cos_sin_bounds hE
    have hS := S_pos
    refine ⟨c1.trans (div_le_div_of_nonneg_right (by exact_mod_cast h.1) hS.le),
      le_trans (div_le_div_of_nonneg_right (by exact_mod_cast h.2) hS.le) s1⟩

lemma n77_s9_trig104 :
    Real.cos 1.04 ≤ 0.5063 ∧ 0.8623 ≤ Real.sin 1.04 := by
  have h := n77_s9_trigOK_spec (p := 10400) (cHi := 9339586524519145983)
    (sLo := 15906627414759746359) (by decide +kernel)
  have e : ((10400 : ℕ) : ℝ) / 10000 = 1.04 := by norm_num
  rw [e] at h
  have hS : (S : ℝ) = 18446744073709551616 := by norm_num [S]
  rw [hS] at h
  constructor
  · linarith [h.1, (by norm_num : ((9339586524519145983 : ℤ) : ℝ) / 18446744073709551616 ≤ 0.5063)]
  · linarith [h.2, (by norm_num : (0.8623 : ℝ) ≤ ((15906627414759746359 : ℤ) : ℝ) /
      18446744073709551616)]

/-- **v281 Lemma P390 for `1.04 ≤ ε < π/2`.** -/
theorem n77_s9_P390_high {ε : ℝ} (h1 : 1.04 ≤ ε) (h2 : ε < π / 2) {a b : ℝ}
    (ha : π / (2 * Real.cos ε) ≤ a) (hb : 0 ≤ b) :
    n77_s9_Lam a b ε ≤ 1.01 * Real.cos ε - 0.02 := by
  have hpi1 := Real.pi_gt_d4
  have hpi2 := Real.pi_lt_d4
  obtain ⟨hc104, hs104⟩ := n77_s9_trig104
  set s := Real.sin ε with hsdef
  set c := Real.cos ε with hcdef
  have hc0 : 0 < c := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  have hcle : c ≤ 0.5063 :=
    (Real.cos_le_cos_of_nonneg_of_le_pi (by norm_num) (by linarith) h1).trans hc104
  have hsge : 0.8623 ≤ s :=
    hs104.trans (Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h2.le h1)
  have hs0 : 0 < s := by linarith
  have hzre : (n77_s9_z ε).re = s := rfl
  have hzim : (n77_s9_z ε).im = -c := rfl
  set a1 := π / (2 * c) with ha1def
  -- `a₁ ≥ 3.102`
  have ha1 : 3.102 ≤ a1 := by
    rw [ha1def, le_div_iff₀ (by positivity)]; nlinarith
  have ha0 : 0 ≤ a := by linarith
  -- the three bounds
  have hg1 : n74_k_g1 (n77_s9_z ε) b ≤ π ^ 2 / (6 * s) := by
    rw [n74_k_g1_eq_gη]; exact n74_k_g_le (by simp) (by rw [hzre]; exact hs0) hb
  have hg2 := n77_s9_g2_le_tail (z := n77_s9_z ε) (by rw [hzre]; exact hs0) hc0 hzim ha
  rw [hzre] at hg2
  set y := Real.exp (-(s * a1)) with hydef
  have hy0 : 0 ≤ y := (Real.exp_pos _).le
  -- `y ≤ 0.0784`
  have hy : y ≤ 0.0784 := by
    have hsa : 2.67 ≤ s * a1 := by nlinarith
    have hq := Real.quadratic_le_exp_of_nonneg (x := 0.6675) (by norm_num)
    have h4 : Real.exp 2.67 = Real.exp 0.6675 ^ 4 := by
      rw [← Real.exp_nat_mul]; norm_num
    have hq4 : (1 + 0.6675 + 0.6675 ^ 2 / 2 : ℝ) ^ 4 ≤ Real.exp 0.6675 ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hq 4
    have hE : 12.76 ≤ Real.exp 2.67 := by rw [h4]; linarith [hq4, (by norm_num :
      (12.76 : ℝ) ≤ (1 + 0.6675 + 0.6675 ^ 2 / 2) ^ 4)]
    have hmono : y ≤ Real.exp (-2.67) := Real.exp_le_exp.2 (by linarith)
    have : Real.exp (-2.67) = (Real.exp 2.67)⁻¹ := Real.exp_neg _
    rw [this] at hmono
    have : (Real.exp 2.67)⁻¹ ≤ 0.0784 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hy1 : y < 1 := by linarith
  have hLi := n77_s9_Li2_re_le hy0 hy1
  have hT : (MockTheta.V210.Li2 (y : ℂ)).re / s ≤ 0.0987 := by
    rw [div_le_iff₀ hs0]
    have : y / (1 - y) ≤ 0.0851 := by
      rw [div_le_iff₀ (by linarith)]; linarith
    nlinarith
  have hP : π ^ 2 / (6 * s) ≤ 1.908 := by
    rw [div_le_iff₀ (by positivity)]; nlinarith
  have hQ : a1 ^ 2 / 2 ≤ a ^ 2 - a * b + b ^ 2 / 2 := by
    nlinarith [sq_nonneg (a - b)]
  have hA : 2.074 ≤ s / 2 * (a1 ^ 2 / 2) := by nlinarith
  unfold n77_s9_Lam n77_s9_Lz
  rw [hzre]
  have hQ' : s / 2 * (a1 ^ 2 / 2) ≤ s / 2 * (a ^ 2 - a * b + b ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left hQ (by linarith)
  nlinarith

end MockTheta.N77
