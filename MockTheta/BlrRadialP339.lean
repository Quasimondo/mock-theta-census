module

public import MockTheta.BlrRadialEst
import Mathlib.Tactic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# BLR `k = 1` paper, Lemma 8.1: v250 Lemma P339 with the explicit constant and the three regimes

`c_m = 1` for `m ≤ 4` and `c_m = sin(2π/m)` for `m ≥ 5`; for `m ∤ d` and `y ≥ 0`,
`‖1 − ζ^d y‖ ≥ c_m` (if `cos θ ≤ 0` the distance is `≥ 1`; if `cos θ > 0`, which needs `m ≥ 5`, it
is `≥ |sin θ| ≥ sin(2π/m)`). Part (1) then holds with `C = 1_{m ≥ 2}/c_m`, and part (2) (the
regimes A, B, C) follows from part (1).
-/

@[expose] public section

namespace MockTheta.BlrRadial

open Filter Topology Finset Real

/-- `c_m = 1` for `m ≤ 4`, `c_m = sin(2π/m)` for `m ≥ 5`. -/
noncomputable def bld_cm (m : ℕ) : ℝ := if m ≤ 4 then 1 else Real.sin (2 * π / m)

/-- The constant `1_{m ≥ 2}/c_m` of Lemma P339 (1). -/
noncomputable def bld_Cm (m : ℕ) : ℝ := if m = 1 then 0 else (bld_cm m)⁻¹

lemma bld_cm_pos {m : ℕ} (hm : 0 < m) : 0 < bld_cm m := by
  unfold bld_cm
  split_ifs with h
  · exact one_pos
  · have hm' : (4 : ℝ) < m := by exact_mod_cast (by omega : 4 < m)
    apply Real.sin_pos_of_pos_of_lt_pi (by positivity)
    rw [div_lt_iff₀ (by linarith)]; nlinarith [Real.pi_pos]

lemma bld_cm_le_one (m : ℕ) : bld_cm m ≤ 1 := by
  unfold bld_cm; split_ifs
  · exact le_rfl
  · exact Real.sin_le_one _

lemma bld_Cm_nonneg (m : ℕ) : 0 ≤ bld_Cm m := by
  unfold bld_Cm; split_ifs
  · exact le_rfl
  · rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp [bld_cm]
    · exact (inv_pos.mpr (bld_cm_pos h)).le

/-- For `1 ≤ k`, `2k ≤ m`: `sin(2πk/m) ≥ 0`, and `cos(2πk/m) > 0` forces `m > 4` and
`sin(2πk/m) ≥ sin(2π/m)`. -/
lemma bld_trig_half {m k : ℕ} (hk : 1 ≤ k) (hkm : 2 * k ≤ m) :
    0 ≤ Real.sin (2 * π * k / m) ∧
      (0 < Real.cos (2 * π * k / m) → 4 < m ∧ Real.sin (2 * π / m) ≤ Real.sin (2 * π * k / m)) := by
  have hm : 0 < m := by omega
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkm' : 2 * (k : ℝ) ≤ m := by exact_mod_cast hkm
  have hθ0 : 0 ≤ 2 * π * k / m := by positivity
  have hθπ : 2 * π * k / m ≤ π := by
    rw [div_le_iff₀ hm']; nlinarith [Real.pi_pos]
  have h1 : 2 * π / m ≤ 2 * π * k / m := by
    apply div_le_div_of_nonneg_right _ hm'.le; nlinarith [Real.pi_pos]
  refine ⟨Real.sin_nonneg_of_nonneg_of_le_pi hθ0 hθπ, fun hcos ↦ ?_⟩
  have hlt : 2 * π * k / m < π / 2 := by
    by_contra h
    push Not at h
    have := Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [Real.pi_pos])
    linarith
  refine ⟨?_, Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos,
    (by positivity : (0 : ℝ) ≤ 2 * π / m)]) hlt.le h1⟩
  have : 2 * π / m < π / 2 := h1.trans_lt hlt
  rw [div_lt_div_iff₀ hm' two_pos] at this
  have : (4 : ℝ) < m := by nlinarith [Real.pi_pos]
  exact_mod_cast this

/-- For `0 < j < m`: `cos(2πj/m) > 0` forces `m > 4` and `|sin(2πj/m)| ≥ sin(2π/m)`. -/
lemma bld_trig {m j : ℕ} (hj : 0 < j) (hjm : j < m) (hcos : 0 < Real.cos (2 * π * j / m)) :
    4 < m ∧ Real.sin (2 * π / m) ≤ |Real.sin (2 * π * j / m)| := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  rcases le_or_gt (2 * j) m with h | h
  · obtain ⟨h0, h1⟩ := bld_trig_half (by omega) h
    obtain ⟨h2, h3⟩ := h1 hcos
    exact ⟨h2, h3.trans (le_abs_self _)⟩
  · have e : 2 * π * j / m = 2 * π - 2 * π * ((m - j : ℕ) : ℝ) / m := by
      rw [Nat.cast_sub hjm.le]; field_simp; ring
    rw [e, Real.cos_two_pi_sub] at hcos
    rw [e, Real.sin_two_pi_sub, abs_neg]
    obtain ⟨h0, h1⟩ := bld_trig_half (m := m) (k := m - j) (by omega) (by omega)
    obtain ⟨h2, h3⟩ := h1 hcos
    exact ⟨h2, h3.trans (le_abs_self _)⟩

variable {m : ℕ} {ζ : ℂ}

/-- `‖1 − ζ^D y‖ ≥ c_m` for `m ∤ D`, `y ≥ 0`. -/
lemma bld_cm_le (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {D : ℕ} (hD : ¬ m ∣ D) {y : ℝ}
    (hy : 0 ≤ y) : bld_cm m ≤ ‖1 - ζ ^ D * y‖ := by
  obtain ⟨i, him, hcop, hexp⟩ := (Complex.isPrimitiveRoot_iff ζ m hm.ne').mp hζ
  set j := i * D % m with hj
  have hjm : j < m := Nat.mod_lt _ hm
  have hj0 : 0 < j := by
    refine Nat.pos_of_ne_zero fun h ↦ hD ?_
    exact (Nat.Coprime.dvd_of_dvd_mul_left hcop.symm (Nat.dvd_of_mod_eq_zero h))
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hw : ζ ^ D = Complex.exp (((2 * π * j / m : ℝ) : ℂ) * Complex.I) := by
    rw [← hexp, ← Complex.exp_nat_mul]
    have e : (D : ℂ) * (2 * π * Complex.I * (i / m)) =
        ((i * D / m : ℕ) : ℂ) * (2 * π * Complex.I) + ((2 * π * j / m : ℝ) : ℂ) * Complex.I := by
      have := Nat.div_add_mod (i * D) m
      have h' : ((i * D : ℕ) : ℂ) = (m : ℂ) * ((i * D / m : ℕ) : ℂ) + (j : ℂ) := by
        rw [hj]; exact_mod_cast this.symm
      have e1 : (D : ℂ) * (2 * π * Complex.I * (i / m)) =
          2 * π * Complex.I * ((i * D : ℕ) : ℂ) / m := by push_cast; ring
      rw [e1, h']
      push_cast
      field_simp
    rw [e, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hnorm : ‖ζ ^ D‖ = 1 := by rw [norm_pow, hζ.norm'_eq_one hm.ne', one_pow]
  refine le_trans ?_ (bld_cw_le hnorm hy)
  unfold bld_cw
  rw [hw, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  split_ifs with hc
  · obtain ⟨h4, hs⟩ := bld_trig hj0 hjm hc
    unfold bld_cm; simp only [show ¬ m ≤ 4 by omega, ↓reduceIte]; exact hs
  · exact bld_cm_le_one m

/-- `‖(Qⁿ; Q)_∞‖ ≤ exp(−e^{−mnt}/(m² t) + C_m log(1/(1 − e^{−nt})))`, `C_m = 1_{m≥2}/c_m`. -/
lemma bld_norm_pinf_le_exp_Cm (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖bld_pinf (bld_Q ζ t) n‖ ≤ Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t)) +
      bld_Cm m * Real.log (1 / (1 - Real.exp (-(n * t))))) := by
  have hQ := bld_norm_Q_lt hm hζ ht
  rw [bld_norm_pinf_eq_exp hQ hn]
  gcongr
  have hcD : ∀ D : ℕ, ¬ m ∣ D → ∀ y : ℝ, 0 ≤ y → ‖1 - ζ ^ D * y‖⁻¹ ≤ bld_Cm m := by
    intro D hD y hy
    unfold bld_Cm
    simp only [show m ≠ 1 by rintro rfl; exact hD (one_dvd D), ↓reduceIte]
    exact inv_anti₀ (bld_cm_pos hm) (bld_cm_le hm hζ hD hy)
  refine (bld_sum_log_le hm hζ (bld_Cm_nonneg m) hcD ht hn).trans ?_
  have e : Real.exp (-t) ^ n = Real.exp (-(n * t)) := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  rw [e, one_div, Real.log_inv]
  linarith [bld_A_ge hm ht n]

lemma bld_log_pinf_le (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) {t : ℝ} (ht : 0 < t)
    {n : ℕ} (hn : 1 ≤ n) :
    Real.log ‖bld_pinf (bld_Q ζ t) n‖ ≤ -Real.exp (-(m * n * t)) / (m ^ 2 * t) +
      bld_Cm m * Real.log (1 / (1 - Real.exp (-(n * t)))) := by
  have hpos : 0 < ‖bld_pinf (bld_Q ζ t) n‖ := by
    rw [bld_norm_pinf_eq_exp (bld_norm_Q_lt hm hζ ht) hn]; exact Real.exp_pos _
  rw [neg_div]
  exact (Real.log_le_iff_le_exp hpos).mpr (bld_norm_pinf_le_exp_Cm hm hζ ht hn)

/-- `S₀(t) = (1/(mt)) log(1/(3 m² t log(1/t)))`. -/
noncomputable def bld_S0 (m : ℕ) (t : ℝ) : ℝ :=
  1 / (m * t) * Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t)))

lemma bld_sqrt_eq (t : ℝ) (ht : 0 < t) : √t = Real.exp (Real.log t / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos ht]; ring_nf

lemma bld_tendsto_sqrt_log (A : ℝ) :
    Tendsto (fun t : ℝ ↦ √t * (A - Real.log t)) (𝓝[>] 0) (𝓝 0) := by
  have := bld_tendsto_rpow_log (show (0 : ℝ) < 1 / 2 by norm_num) A
  refine this.congr fun t ↦ ?_
  rw [Real.sqrt_eq_rpow]

lemma bld_tendsto_rpow_zero {ρ : ℝ} (hρ : 0 < ρ) :
    Tendsto (fun t : ℝ ↦ t ^ ρ) (𝓝[>] 0) (𝓝 0) := by
  have := (Real.continuousAt_rpow_const 0 ρ (Or.inr hρ.le)).tendsto
  rw [Real.zero_rpow hρ.ne'] at this
  exact this.mono_left nhdsWithin_le_nhds

/-- The conditions on `t₀` in the proof of Lemma P339 (2), for small `t`. -/
lemma bld_small_t (hm : 0 < m) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 ∧ 3 * m ^ 2 * t * (-Real.log t) < √t ∧
      C * (Real.log 2 - Real.log t) ≤ 1 / (2 * m ^ 2 * √t) ∧
      3 * (-Real.log t) ≤ 1 / (2 * m ^ 2 * √t) ∧ t ^ (1 / (2 * (m : ℝ))) ≤ 1 / 2 ∧
      C * Real.log (1 / (1 - t ^ (1 / (2 * (m : ℝ))))) ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hw := bld_tendsto_sqrt_log 0
  have hv := bld_tendsto_sqrt_log (Real.log 2)
  have hu := bld_tendsto_rpow_zero (show 0 < 1 / (2 * (m : ℝ)) by positivity)
  have e1 := hw.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (6 * m ^ 2) by positivity))
  have e2 := hv.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (2 * m ^ 2 * (C + 1)) by positivity))
  have e3 := hu.eventually (Iio_mem_nhds (show (0 : ℝ) < min (1 / 2) (1 / (2 * (C + 1))) by
    positivity))
  filter_upwards [e1, e2, e3, Ioo_mem_nhdsGT one_pos] with t h1 h2 h3 ht
  obtain ⟨ht0, ht1⟩ := ht
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
  have hL : 0 < -Real.log t := by have := Real.log_neg ht0 ht1; linarith
  have hu0 : 0 < t ^ (1 / (2 * (m : ℝ))) := Real.rpow_pos_of_pos ht0 _
  have hu2 : t ^ (1 / (2 * (m : ℝ))) ≤ 1 / 2 := h3.le.trans (min_le_left _ _)
  have huC : t ^ (1 / (2 * (m : ℝ))) ≤ 1 / (2 * (C + 1)) := h3.le.trans (min_le_right _ _)
  refine ⟨ht1, ?_, ?_, ?_, hu2, ?_⟩
  · -- `3 m² t L = √t · (3 m² √t L) < √t`
    have : 3 * (m : ℝ) ^ 2 * (√t * -Real.log t) < 1 := by
      have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 3 * m ^ 2)
      have e : 3 * (m : ℝ) ^ 2 * (1 / (6 * m ^ 2)) = 1 / 2 := by field_simp; ring
      linarith
    calc 3 * m ^ 2 * t * -Real.log t = √t * (3 * m ^ 2 * (√t * -Real.log t)) := by
          linear_combination (3 * (m : ℝ) ^ 2 * -Real.log t) * hss.symm
      _ < √t * 1 := mul_lt_mul_of_pos_left this hs
      _ = √t := mul_one _
  · rw [le_div_iff₀ (by positivity)]
    have hv' : 0 ≤ √t * (Real.log 2 - Real.log t) := by
      have := Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num); nlinarith
    calc C * (Real.log 2 - Real.log t) * (2 * m ^ 2 * √t)
        = 2 * m ^ 2 * C * (√t * (Real.log 2 - Real.log t)) := by ring
      _ ≤ 2 * m ^ 2 * (C + 1) * (1 / (2 * m ^ 2 * (C + 1))) := by
          gcongr; linarith
      _ = 1 := by field_simp
  · rw [le_div_iff₀ (by positivity)]
    calc 3 * -Real.log t * (2 * (m : ℝ) ^ 2 * √t) = 6 * (m : ℝ) ^ 2 * (√t * -Real.log t) := by
          ring
      _ ≤ 6 * (m : ℝ) ^ 2 * (1 / (6 * m ^ 2)) := by gcongr; linarith
      _ = 1 := by field_simp
  · set u := t ^ (1 / (2 * (m : ℝ)))
    have hlog : Real.log (1 / (1 - u)) ≤ 2 * u := by
      have := Real.log_le_sub_one_of_pos (show 0 < 1 / (1 - u) by
        apply div_pos one_pos; linarith)
      have e : 1 / (1 - u) - 1 = u / (1 - u) := by
        field_simp [show (1 - u) ≠ 0 by linarith]; ring
      have : u / (1 - u) ≤ 2 * u := by
        rw [div_le_iff₀ (by linarith)]; nlinarith
      linarith
    calc C * Real.log (1 / (1 - u)) ≤ C * (2 * u) := by gcongr
      _ ≤ (C + 1) * (2 * (1 / (2 * (C + 1)))) := by gcongr; linarith
      _ = 1 := by field_simp

/-- For `L/(2mt) < n` (`L = log(1/t)`), the logarithmic term is at most `1` under the small-`t`
conditions. -/
lemma bld_log_term_le {t : ℝ} (ht0 : 0 < t) (hm : 0 < m) {n : ℕ}
    (hn : 1 / (2 * m * t) * Real.log (1 / t) < n)
    (hu2 : t ^ (1 / (2 * (m : ℝ))) ≤ 1 / 2)
    (hC : bld_Cm m * Real.log (1 / (1 - t ^ (1 / (2 * (m : ℝ))))) ≤ 1) :
    bld_Cm m * Real.log (1 / (1 - Real.exp (-(n * t)))) ≤ 1 := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set u := t ^ (1 / (2 * (m : ℝ))) with hu
  have hu' : u = Real.exp (-(Real.log (1 / t) / (2 * m))) := by
    rw [hu, Real.rpow_def_of_pos ht0, show Real.log (1 / t) = -Real.log t by
      rw [one_div, Real.log_inv]]; congr 1; ring
  have hlt : Real.exp (-(n * t)) < u := by
    rw [hu']; apply Real.exp_lt_exp.mpr
    have : Real.log (1 / t) / (2 * m) < n * t := by
      rw [div_lt_iff₀ (by positivity)]
      rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)] at hn; linarith
    linarith
  have he0 : 0 < 1 - u := by linarith
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (bld_Cm_nonneg m)) hC
  apply Real.log_le_log (by apply div_pos one_pos; linarith)
  apply one_div_le_one_div_of_le he0; linarith

lemma bld_S0_gt {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) (hm : 0 < m)
    (hi : 3 * m ^ 2 * t * (-Real.log t) < √t) :
    1 / (2 * m * t) * Real.log (1 / t) < bld_S0 m t := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < -Real.log t := by have := Real.log_neg ht0 ht1; linarith
  have hA : 0 < 3 * m ^ 2 * t * (-Real.log t) := by positivity
  have hl : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  unfold bld_S0
  rw [hl, show 1 / (2 * m * t) * -Real.log t = 1 / (m * t) * (-Real.log t / 2) by
    field_simp]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  have h1 : -Real.log t / 2 = Real.log (1 / √t) := by
    rw [bld_sqrt_eq t ht0, one_div, Real.log_inv, Real.log_exp]; ring
  rw [h1]
  apply Real.log_lt_log (by positivity)
  exact one_div_lt_one_div_of_lt hA hi

/-- **Lemma P339 (2)**: the three regimes, for `0 < t ≤ t₀(m)`. -/
theorem bld_regimes (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 1 / (2 * m * t) * Real.log (1 / t) →
        ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ Real.exp (-(1 / (2 * m ^ 2 * √t))) ∧
        Real.exp (-(1 / (2 * m ^ 2 * √t))) ≤ Real.exp 1 * t ^ 3) ∧
      (∀ n : ℕ, 1 / (2 * m * t) * Real.log (1 / t) < n → (n : ℝ) ≤ bld_S0 m t →
        ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ Real.exp 1 * t ^ 3) ∧
      (∀ n : ℕ, bld_S0 m t < n → ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ Real.exp 1) := by
  obtain ⟨ε, hε, hP⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.mp
    (bld_small_t hm (bld_Cm m) (bld_Cm_nonneg m))
  refine ⟨ε / 2, by positivity, fun t ht0 htε ↦ ?_⟩
  obtain ⟨ht1, hi, hii, hiii, hu2, hC⟩ := hP ⟨ht0, by linarith⟩
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 < -Real.log t := by have := Real.log_neg ht0 ht1; linarith
  have hl : Real.log (1 / t) = -Real.log t := by rw [one_div, Real.log_inv]
  have hs : 0 < √t := Real.sqrt_pos.mpr ht0
  have hss : √t * √t = t := Real.mul_self_sqrt ht0.le
  have ht3 : Real.exp (3 * Real.log t) = t ^ 3 := by
    rw [show 3 * Real.log t = ((3 : ℕ) : ℝ) * Real.log t by norm_num, Real.exp_nat_mul,
      Real.exp_log ht0]
  have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  -- the bound shared by regimes B and C
  have hBC : ∀ n : ℕ, 1 / (2 * m * t) * Real.log (1 / t) < n →
      ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤
        Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t)) + 1) := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have : (0 : ℝ) < n := lt_of_le_of_lt (by rw [hl]; positivity) hn
      exact_mod_cast this
    refine (bld_norm_pinf_le_exp_Cm hm hζ ht0 hn1).trans (Real.exp_le_exp.mpr ?_)
    linarith [bld_log_term_le ht0 hm hn hu2 hC]
  refine ⟨fun n hn1 hn ↦ ?_, fun n hn hnS ↦ ?_, fun n hn ↦ ?_⟩
  · -- Regime A
    have hA2 : Real.exp (-(1 / (2 * m ^ 2 * √t))) ≤ Real.exp 1 * t ^ 3 := by
      calc Real.exp (-(1 / (2 * m ^ 2 * √t))) ≤ Real.exp (3 * Real.log t) :=
            Real.exp_le_exp.mpr (by linarith)
        _ = t ^ 3 := ht3
        _ ≤ Real.exp 1 * t ^ 3 := le_mul_of_one_le_left (by positivity) he1
    refine ⟨(bld_norm_pinf_le_exp_Cm hm hζ ht0 hn1).trans (Real.exp_le_exp.mpr ?_), hA2⟩
    have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    -- `e^{−mnt} ≥ √t`
    have hmnt : m * n * t ≤ -Real.log t / 2 := by
      rw [hl, one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hn; nlinarith
    have hexp : √t ≤ Real.exp (-(m * n * t)) := by
      rw [bld_sqrt_eq t ht0]; apply Real.exp_le_exp.mpr; linarith
    have hfirst : 1 / (m ^ 2 * √t) ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by
      calc 1 / (m ^ 2 * √t) = √t / (m ^ 2 * t) := by
            rw [div_eq_div_iff (by positivity) (by positivity)]
            linear_combination (-(m : ℝ) ^ 2) * hss
        _ ≤ _ := div_le_div_of_nonneg_right hexp (by positivity)
    -- `log(1/(1 − e^{−nt})) ≤ log 2 − log t`
    have hnt : 0 < (n : ℝ) * t := by positivity
    have hpos : 0 < 1 / (1 - Real.exp (-(n * t))) := by
      apply div_pos one_pos; linarith [Real.exp_lt_one_iff.mpr (by linarith : -(n * t) < 0)]
    have hle : 1 / (1 - Real.exp (-(n * t))) ≤ 2 / t := by
      refine (bld_inv_one_sub_exp_le hnt).trans ?_
      have : 1 / ((n : ℝ) * t) ≤ 1 / t := one_div_le_one_div_of_le ht0 (by nlinarith)
      have : 1 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
      have e : 2 / t = 1 / t + 1 / t := by ring
      linarith
    have hlog : Real.log (1 / (1 - Real.exp (-(n * t)))) ≤ Real.log 2 - Real.log t := by
      rw [← Real.log_div two_ne_zero ht0.ne']; exact Real.log_le_log hpos hle
    have hCl := mul_le_mul_of_nonneg_left hlog (bld_Cm_nonneg m)
    have e : 1 / (m ^ 2 * √t) = 2 * (1 / (2 * m ^ 2 * √t)) := by field_simp
    have hneg : -(1 / (2 * m ^ 2 * √t)) = -(1 / (m ^ 2 * √t)) + 1 / (2 * m ^ 2 * √t) := by
      rw [e]; ring
    rw [hneg]
    linarith
  · -- Regime B
    have hA : 0 < 3 * m ^ 2 * t * Real.log (1 / t) := by rw [hl]; positivity
    have hmnt : m * n * t ≤ Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t))) := by
      unfold bld_S0 at hnS
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)] at hnS; linarith
    have hexp : 3 * m ^ 2 * t * Real.log (1 / t) ≤ Real.exp (-(m * n * t)) := by
      calc 3 * m ^ 2 * t * Real.log (1 / t)
          = Real.exp (-Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t)))) := by
            rw [Real.exp_neg, Real.exp_log (by positivity), inv_eq_one_div, one_div_one_div]
        _ ≤ Real.exp (-(m * n * t)) := Real.exp_le_exp.mpr (by linarith)
    have hfirst : 3 * -Real.log t ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by
      rw [le_div_iff₀ (by positivity)]; rw [hl] at hexp; linarith
    refine (hBC n hn).trans ?_
    calc Real.exp (-(Real.exp (-(m * n * t)) / (m ^ 2 * t)) + 1)
        ≤ Real.exp (3 * Real.log t + 1) := Real.exp_le_exp.mpr (by linarith)
      _ = Real.exp 1 * t ^ 3 := by rw [Real.exp_add, ht3, mul_comm]
  · -- Regime C
    have hn' := (bld_S0_gt ht0 ht1 hm hi).trans hn
    refine (hBC n hn').trans (Real.exp_le_exp.mpr ?_)
    have : 0 ≤ Real.exp (-(m * n * t)) / (m ^ 2 * t) := by positivity
    linarith

/-- **Lemma P339** (v250; paper Lemma 8.1). Let `ζ` be a primitive `m`-th root of unity,
`Q = ζ e^{−t}`, `c_m = 1` for `m ≤ 4` and `c_m = sin(2π/m)` for `m ≥ 5`.
(1) For `n ≥ 1`, `t > 0`:
`log ‖(Qⁿ; Q)_∞‖ ≤ −e^{−mnt}/(m² t) + (1_{m≥2}/c_m) log(1/(1 − e^{−nt}))`.
(2) With `S₀(t) = (1/(mt)) log(1/(3m² t log(1/t)))` there is `t₀ > 0` such that for `0 < t ≤ t₀`:
(A) `‖(Qⁿ; Q)_∞‖ ≤ exp(−1/(2m²√t)) ≤ e t³` for `1 ≤ n ≤ (1/(2mt)) log(1/t)`;
(B) `‖(Qⁿ; Q)_∞‖ ≤ e t³` for `(1/(2mt)) log(1/t) < n ≤ S₀(t)`;
(C) `‖(Qⁿ; Q)_∞‖ ≤ e` for `n > S₀(t)`.

Scope: `ζ ∈ ℂ`, `m ≥ 1`, `(Qⁿ; Q)_∞ = bld_pinf Q n` the convergent product over `ℂ`, `n ∈ ℕ`;
`1_{m≥2}/c_m` is written `if m = 1 then 0 else c_m⁻¹`, and `S₀(t)` is `bld_S0 m t`. As in the
addendum, `t₀` is only shown to exist (from conditions (i)–(iii) of the proof). Nothing omitted.

[formalises: v250 Lemma P339] -/
theorem lemmaP339 (hm : 0 < m) (hζ : IsPrimitiveRoot ζ m) :
    (∀ t > 0, ∀ n : ℕ, 1 ≤ n →
      Real.log ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ -Real.exp (-(m * n * t)) / (m ^ 2 * t) +
        (if m = 1 then 0 else (if m ≤ 4 then 1 else Real.sin (2 * π / m))⁻¹) *
          Real.log (1 / (1 - Real.exp (-(n * t))))) ∧
    ∃ t₀ > 0, ∀ t : ℝ, 0 < t → t ≤ t₀ →
      (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ 1 / (2 * m * t) * Real.log (1 / t) →
        ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ Real.exp (-(1 / (2 * m ^ 2 * √t))) ∧
        Real.exp (-(1 / (2 * m ^ 2 * √t))) ≤ Real.exp 1 * t ^ 3) ∧
      (∀ n : ℕ, 1 / (2 * m * t) * Real.log (1 / t) < n →
        (n : ℝ) ≤ 1 / (m * t) * Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t))) →
        ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ Real.exp 1 * t ^ 3) ∧
      (∀ n : ℕ, 1 / (m * t) * Real.log (1 / (3 * m ^ 2 * t * Real.log (1 / t))) < n →
        ‖bld_pinf (ζ * (Real.exp (-t) : ℂ)) n‖ ≤ Real.exp 1) :=
  ⟨fun _ ht _ hn ↦ bld_log_pinf_le hm hζ ht hn, bld_regimes hm hζ⟩

end MockTheta.BlrRadial
