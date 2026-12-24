module

public import MockTheta.N76FLemP298
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Tactic

/-!
# v230 Theorem 240: the main series, from the conjugate saddle

`𝔟 = bB uL` is the function of Lemma P242 of v210 for the inverse `uL` of Lemma P240 (all inputs
of v210 formalised). The function `𝔟^σ` of the conjugate saddle is `bB uσ` for the inverse `uσ` of
`𝗌` at `û^σ = π − i·log φ` (the same definition `bB`: amplitude `A(û)`, the function `E` of
Lemma P239 and `u′`). The two inputs at the conjugate saddle, Lemma P298 (a) there
(`T^σ_j = ϱ_j(−1/φ)`) and Lemma P299 (d) (`𝔟^σ` analytic on `|σ| ≤ 1.95`), are hypotheses.
(a) is then Lemma P298 (a) at both saddles and Lemma P298 (c); (b) and (c) are the text's
estimates with `Γ(i + ½) ≤ 2Γ(j + ½)` for `i ≤ j`.
-/

@[expose] public section

open Complex Real PowerSeries Metric

noncomputable section

namespace MockTheta.N76

open MockTheta.V190 MockTheta.V210 MockTheta.V213

/-- `R = 1.95`. -/
def n76_fR : ℝ := 1.95

lemma n76_fR_pos : 0 < n76_fR := by norm_num [n76_fR]

/-- `Γ(j + ½)`. -/
def n76_fg (j : ℕ) : ℝ := Real.Gamma ((j : ℝ) + 1 / 2)

lemma n76_fg_pos (j : ℕ) : 0 < n76_fg j := Real.Gamma_pos_of_pos (by positivity)

lemma n76_fg_succ (j : ℕ) : n76_fg (j + 1) = ((j : ℝ) + 1 / 2) * n76_fg j := by
  rw [n76_fg, n76_fg, show ((j + 1 : ℕ) : ℝ) + 1 / 2 = ((j : ℝ) + 1 / 2) + 1 by push_cast; ring,
    Real.Gamma_add_one (by positivity)]

/-- `Γ(i + ½) ≤ 2Γ(j + ½)` for `i ≤ j`. -/
lemma n76_fg_le {i j : ℕ} (h : i ≤ j) : n76_fg i ≤ 2 * n76_fg j := by
  induction j generalizing i with
  | zero => rw [Nat.le_zero.1 h]; linarith [n76_fg_pos 0]
  | succ j ih =>
    rcases Nat.lt_or_ge i (j + 1) with hi | hi
    · have h1 := ih (Nat.lt_succ_iff.1 hi)
      rw [n76_fg_succ]
      rcases Nat.eq_zero_or_pos j with hj | hj
      · subst hj
        have : i = 0 := by omega
        subst this
        simp only [CharP.cast_eq_zero, zero_add]
        linarith [n76_fg_pos 0]
      · have hj1 : (1 : ℝ) ≤ (j : ℝ) + 1 / 2 := by
          have : (1 : ℝ) ≤ j := by exact_mod_cast hj
          linarith
        nlinarith [n76_fg_pos j]
    · rw [show i = j + 1 by omega]; linarith [n76_fg_pos (j + 1)]

lemma n76_fT_eq (u : ℂ → ℂ) (j : ℕ) :
    n76_fT u j = bj u j * (n76_fg j : ℂ) / (bj u 0 * (n76_fg 0 : ℂ)) := by
  simp [n76_fT, n76_fg]

/-- Cauchy's estimate on `|σ| = R` for a function analytic on the closed disc. -/
lemma n76_bj_bound_of {u : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (h : AnalyticOnNhd ℂ (bB u) (closedBall 0 R)) :
    ∃ K, 0 ≤ K ∧ ∀ j, ‖bj u j‖ ≤ K * R⁻¹ ^ j := by
  obtain ⟨K, hK⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    h.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun j ↦ ?_⟩
  have hdc : DiffContOnCl ℂ (bB u) (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']; exact h.differentiableOn
  have h2 := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hR hdc
    (C := max K 0) fun z hz ↦ (hK z (sphere_subset_closedBall hz)).trans (le_max_left _ _)
  have hf : (0 : ℝ) < j.factorial := by exact_mod_cast j.factorial_pos
  rw [bj, norm_div, Complex.norm_natCast, div_le_iff₀ hf]
  refine h2.trans (le_of_eq ?_)
  rw [inv_pow]; field_simp

/-- `𝔟(0) ≠ 0` for `𝔟 = bB uL`. -/
lemma n76_bL0_ne : bj uL 0 ≠ 0 := by
  rw [n76_bj_zero, (lemmaP242_a hyp240_uL).2.2.1]
  refine ofReal_ne_zero.2 (ne_of_gt ?_)
  have := goldenRatio_pos
  have : 0 < 1 + goldenRatio / 2 := by positivity
  positivity

/-- `Σ_j T_jτ^j = Σ_j ϱ_j(φ)τ^j` for `𝔟 = bB uL` (Lemma P298 (a) of v230 in the setting of
v210). -/
lemma n76_mk_fT_uL : PowerSeries.mk (n76_fT uL) = n76_rhoSer goldenRatio := by
  ext j
  rw [coeff_mk, n76_lemP298_a_v210 hyp240_uL hyp241b_uL j, n76_rho]

/-- **Theorem 240 (a)** of v230:
`Σ_j 𝔟^σ_jΓ(j + ½)τ^j/𝔟^σ₀ = e^{−τ/4}·Σ_j 𝔟_jΓ(j + ½)(−τ)^j/𝔟₀` as formal series.

Scope: `𝔟 = bB uL` is the function of Lemma P242 of v210 (with the inverse `uL` of Lemma P240),
`𝔟^σ = bB uσ` for any `uσ` (meant: the inverse of `𝗌` at the conjugate saddle `û^σ`), and both
sides are divided by `Γ(½)` (`n76_fT`). Lemma P298 (a) at the conjugate saddle,
`T^σ_j = ϱ_j(−1/φ)`, is the hypothesis `hP298`; Lemma P298 (a) in the setting of v210 and (c)
are `n76_lemP298_a_v210`, `n76_lemP298_c`.

[formalises: v230 Theorem 240 (a, given Lemma P298 (a) at the conjugate saddle)] -/
theorem n76_thm240_a {uσ : ℂ → ℂ} (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j) :
    PowerSeries.mk (n76_fT uσ) =
      n76_eS (-1 / 4) * rescale (-1 : ℂ) (PowerSeries.mk (n76_fT uL)) := by
  have h1 : PowerSeries.mk (n76_fT uσ) = n76_rhoSer (-1 / goldenRatio) := by
    ext j; rw [coeff_mk, hP298 j, n76_rho]
  rw [h1, n76_mk_fT_uL, n76_lemP298_c]

/-- (a) solved for the series at `u₀`: `(−1)^jT_j = Σ_k (1/4)^k/k!·T^σ_{j−k}`. -/
lemma n76_thm240_a_inv {uσ : ℂ → ℂ} (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j)
    (j : ℕ) : (-1 : ℂ) ^ j * n76_fT uL j =
      ∑ k ∈ Finset.range (j + 1), (1 / 4 : ℂ) ^ k / k.factorial * n76_fT uσ (j - k) := by
  have h := congrArg (fun s ↦ n76_eS (1 / 4) * s) (n76_thm240_a hP298)
  rw [← mul_assoc, n76_eS_mul, show (1 / 4 : ℂ) + -1 / 4 = 0 by ring, n76_eS_zero,
    one_mul] at h
  have hc := congrArg (coeff j) h
  rw [coeff_rescale, coeff_mk, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ coeff a (n76_eS (1 / 4)) * coeff b (PowerSeries.mk (n76_fT uσ)))] at hc
  rw [← hc]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [n76_coeff_eS, coeff_mk]

/-- `𝔟^σ₀ ≠ 0` from `T^σ₀ = ϱ₀ = 1`. -/
lemma n76_bs0_ne {uσ : ℂ → ℂ} (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j) :
    bj uσ 0 ≠ 0 := by
  intro h0
  have := hP298 0
  rw [n76_rho_zero, n76_fT_eq, h0] at this
  simp at this

/-- The coefficient bound of Theorem 240 (b): `|𝔟_j| ≤ K·R^{−j}`. -/
lemma n76_thm240_bj {uσ : ℂ → ℂ} (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j)
    (hP299 : AnalyticOnNhd ℂ (bB uσ) (closedBall 0 n76_fR)) :
    ∃ K, 0 ≤ K ∧ ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j := by
  obtain ⟨Kσ, hK0, hK⟩ := n76_bj_bound_of n76_fR_pos hP299
  have hR := n76_fR_pos
  have hs0 : 0 < ‖bj uσ 0‖ := norm_pos_iff.2 (n76_bs0_ne hP298)
  have hb0 : 0 < ‖bj uL 0‖ := norm_pos_iff.2 n76_bL0_ne
  refine ⟨2 * Real.exp (n76_fR / 4) * ‖bj uL 0‖ * Kσ / ‖bj uσ 0‖, by positivity, fun j ↦ ?_⟩
  have hg0 := n76_fg_pos 0
  have hgj := n76_fg_pos j
  -- the norm of `T^σ_i`
  have hTs : ∀ i, i ≤ j → ‖n76_fT uσ i‖ ≤
      Kσ * n76_fR⁻¹ ^ i * (2 * n76_fg j) / (‖bj uσ 0‖ * n76_fg 0) := by
    intro i hi
    rw [n76_fT_eq, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (n76_fg_pos i).le, Real.norm_of_nonneg hg0.le]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul (hK i) (n76_fg_le hi) (n76_fg_pos i).le (by positivity)
  have hT := n76_thm240_a_inv hP298 j
  have hn : ‖n76_fT uL j‖ ≤ Kσ * (2 * n76_fg j) / (‖bj uσ 0‖ * n76_fg 0) * n76_fR⁻¹ ^ j *
      Real.exp (n76_fR / 4) := by
    have : ‖n76_fT uL j‖ = ‖(-1 : ℂ) ^ j * n76_fT uL j‖ := by simp
    rw [this, hT]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ k ∈ Finset.range (j + 1),
        ‖(1 / 4 : ℂ) ^ k / k.factorial * n76_fT uσ (j - k)‖ ≤
        Kσ * (2 * n76_fg j) / (‖bj uσ 0‖ * n76_fg 0) * n76_fR⁻¹ ^ j *
          ((n76_fR / 4) ^ k / k.factorial) := by
      intro k hk
      have hkj : k ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast,
        show ‖(1 / 4 : ℂ)‖ = 1 / 4 by norm_num]
      have h1 := hTs (j - k) (Nat.sub_le j k)
      have hRk : n76_fR⁻¹ ^ (j - k) = n76_fR⁻¹ ^ j * n76_fR ^ k := by
        have e : n76_fR⁻¹ ^ j = n76_fR⁻¹ ^ (j - k) * n76_fR⁻¹ ^ k := by
          rw [← pow_add, Nat.sub_add_cancel hkj]
        rw [e, mul_assoc, ← mul_pow, inv_mul_cancel₀ hR.ne', one_pow, mul_one]
      have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
      calc (1 / 4) ^ k / (k.factorial : ℝ) * ‖n76_fT uσ (j - k)‖
          ≤ (1 / 4) ^ k / k.factorial * (Kσ * n76_fR⁻¹ ^ (j - k) * (2 * n76_fg j) /
              (‖bj uσ 0‖ * n76_fg 0)) := by gcongr
        _ = _ := by rw [hRk]; simp only [div_pow, one_pow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    gcongr
    exact Real.sum_le_exp_of_nonneg (by positivity) _
  rw [n76_fT_eq, norm_div, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_of_nonneg hgj.le, Real.norm_of_nonneg hg0.le] at hn
  rw [div_le_iff₀ (by positivity)] at hn
  have key : ‖bj uL j‖ * n76_fg j ≤
      (2 * Real.exp (n76_fR / 4) * ‖bj uL 0‖ * Kσ / ‖bj uσ 0‖ * n76_fR⁻¹ ^ j) * n76_fg j := by
    refine hn.trans (le_of_eq ?_)
    field_simp
  exact le_of_mul_le_mul_right key hgj

/-- The series `Σ_j 𝔟_jσ^j`. -/
def n76_fB (σ : ℂ) : ℂ := ∑' j, bj uL j * σ ^ j

lemma n76_fB_summable {K : ℝ} (hK : ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) {σ : ℂ}
    (hσ : ‖σ‖ < n76_fR) : Summable fun j ↦ ‖bj uL j * σ ^ j‖ := by
  have hR := n76_fR_pos
  have hq0 : 0 ≤ ‖σ‖ / n76_fR := by positivity
  have hq1 : ‖σ‖ / n76_fR < 1 := (div_lt_one hR).2 hσ
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun j ↦ ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left K)
  rw [norm_mul, norm_pow]
  calc ‖bj uL j‖ * ‖σ‖ ^ j ≤ K * n76_fR⁻¹ ^ j * ‖σ‖ ^ j := by gcongr; exact hK j
    _ = _ := by rw [div_pow, inv_pow]; ring

lemma n76_fB_tail {K : ℝ} (hK : ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) {σ : ℂ}
    (hσ : ‖σ‖ < n76_fR) (J : ℕ) :
    ‖n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j‖ ≤
      K * (‖σ‖ / n76_fR) ^ J / (1 - ‖σ‖ / n76_fR) := by
  have hR := n76_fR_pos
  have hq0 : 0 ≤ ‖σ‖ / n76_fR := by positivity
  have hq1 : ‖σ‖ / n76_fR < 1 := (div_lt_one hR).2 hσ
  have hs := n76_fB_summable hK hσ
  have hs' := hs.of_norm
  rw [n76_fB, ← hs'.sum_add_tsum_nat_add J, add_sub_cancel_left]
  have hsJ : Summable fun j ↦ ‖bj uL (j + J) * σ ^ (j + J)‖ :=
    (summable_nat_add_iff J).2 hs
  refine (norm_tsum_le_tsum_norm hsJ).trans ?_
  have hb : ∀ j, ‖bj uL (j + J) * σ ^ (j + J)‖ ≤ K * (‖σ‖ / n76_fR) ^ J * (‖σ‖ / n76_fR) ^ j :=
    fun j ↦ by
      rw [norm_mul, norm_pow]
      calc ‖bj uL (j + J)‖ * ‖σ‖ ^ (j + J) ≤ K * n76_fR⁻¹ ^ (j + J) * ‖σ‖ ^ (j + J) := by
            gcongr; exact hK _
        _ = _ := by rw [div_pow, div_pow, inv_pow, pow_add, pow_add]; ring
  refine (hsJ.tsum_le_tsum hb ((summable_geometric_of_lt_one hq0 hq1).mul_left _)).trans ?_
  rw [tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1, div_eq_mul_inv]
  exact le_of_eq (by ring)

lemma n76_fB_diff {K : ℝ} (hK : ∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) :
    DifferentiableOn ℂ n76_fB (ball 0 n76_fR) := by
  intro σ0 hσ0
  rw [mem_ball_zero_iff] at hσ0
  obtain ⟨r, hr1, hr2⟩ := exists_between hσ0
  have hR := n76_fR_pos
  have hr0 : 0 ≤ r := (norm_nonneg _).trans hr1.le
  have hq0 : 0 ≤ r / n76_fR := by positivity
  have hq1 : r / n76_fR < 1 := (div_lt_one hR).2 hr2
  have hd : DifferentiableOn ℂ n76_fB (ball 0 r) := by
    refine differentiableOn_tsum_of_summable_norm
      ((summable_geometric_of_lt_one hq0 hq1).mul_left K) (fun j ↦ by fun_prop) isOpen_ball
      fun j w hw ↦ ?_
    rw [mem_ball_zero_iff] at hw
    rw [norm_mul, norm_pow]
    calc ‖bj uL j‖ * ‖w‖ ^ j ≤ K * n76_fR⁻¹ ^ j * r ^ j := by
          gcongr
          · exact (norm_nonneg _).trans (hK j)
          · exact hK j
        _ = K * (r / n76_fR) ^ j := by rw [div_pow, inv_pow]; ring
  exact (hd σ0 (mem_ball_zero_iff.2 hr1)).mono_of_mem_nhdsWithin
    (nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hr1)))

lemma n76_fB_eq {σ : ℂ} (hσ : σ ∈ ball (0 : ℂ) rhoB) : n76_fB σ = bB uL σ := by
  have hd : DifferentiableOn ℂ (bB uL) (ball 0 rhoB) :=
    ((lemmaP242_a hyp240_uL).1.mono ball_subset_closedBall).differentiableOn
  rw [← Complex.taylorSeries_eq_on_ball' hσ hd, n76_fB]
  refine tsum_congr fun j ↦ ?_
  rw [bj, sub_zero]; ring

/-- **Theorem 240 (b)** of v230: `|𝔟_j| ≤ K·1.95^{−j}`, and `Σ_j 𝔟_jσ^j` continues `𝔟`
analytically to `|σ| < 1.95` with the two bounds of the text.

Scope: `𝔟 = bB uL` (Lemma P242 of v210), `𝔟_j = bj uL j`; the continuation is the sum
`n76_fB` of the Taylor series, equal to `𝔟` on `|σ| < ρ = 0.26`. Lemma P298 (a) at the
conjugate saddle and Lemma P299 (d) (`𝔟^σ = bB uσ` analytic on `|σ| ≤ 1.95`) are hypotheses.

[formalises: v230 Theorem 240 (b, given Lemmas P298 (a) at the conjugate saddle, P299 (d))] -/
theorem n76_thm240_b {uσ : ℂ → ℂ}
    (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j)
    (hP299 : AnalyticOnNhd ℂ (bB uσ) (closedBall 0 n76_fR)) :
    ∃ K, 0 ≤ K ∧ (∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) ∧
      AnalyticOnNhd ℂ n76_fB (ball 0 n76_fR) ∧ (∀ σ ∈ ball (0 : ℂ) rhoB, n76_fB σ = bB uL σ) ∧
      (∀ σ ∈ ball (0 : ℂ) n76_fR, ‖n76_fB σ‖ ≤ K / (1 - ‖σ‖ / n76_fR)) ∧
      ∀ σ ∈ ball (0 : ℂ) n76_fR, ∀ J : ℕ,
        ‖n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j‖ ≤
          K * (‖σ‖ / n76_fR) ^ J / (1 - ‖σ‖ / n76_fR) := by
  obtain ⟨K, hK0, hK⟩ := n76_thm240_bj hP298 hP299
  refine ⟨K, hK0, hK, (n76_fB_diff hK).analyticOnNhd isOpen_ball, fun σ hσ ↦ n76_fB_eq hσ,
    fun σ hσ ↦ ?_, fun σ hσ J ↦ n76_fB_tail hK (mem_ball_zero_iff.1 hσ) J⟩
  have h := n76_fB_tail hK (mem_ball_zero_iff.1 hσ) 0
  simpa using h

/-- `|a_j| ≤ K·j!·ρ^{−j}` from `|𝔟_j| ≤ K_b·ρ^{−j}`, by Lemma P243 (a) of v210 (the proof of
`lemmaP243_a` with a general `ρ`). -/
lemma n76_aP_bound {ρ Kb : ℝ} (hρ : 0 < ρ) (hK0 : 0 ≤ Kb)
    (hbj : ∀ j, ‖bj uL j‖ ≤ Kb * ρ⁻¹ ^ j) :
    ∃ K, ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * ρ⁻¹ ^ j := by
  set q := √(2 / √5)
  have hq : 0 < q := Real.sqrt_pos.2 (by positivity)
  set c2 := ‖((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ))‖
  refine ⟨q⁻¹ * (c2 * Kb * √π * Real.exp (ρ / 8)), fun j ↦ ?_⟩
  have hc : ∀ i : ℕ, ‖cB uL i‖ ≤ c2 * Kb * √π * (i.factorial * ρ⁻¹ ^ i) := fun i ↦ by
    rw [cB, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.Gamma_pos_of_pos (half_pos' i)).le]
    have h1 := hbj i
    have h2 := gamma_half_le i
    calc c2 * ‖bj uL i‖ * Real.Gamma ((i : ℝ) + 1 / 2)
        ≤ c2 * (Kb * ρ⁻¹ ^ i) * (√π * i.factorial) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h1 (norm_nonneg _)) h2
            (Real.Gamma_pos_of_pos (half_pos' i)).le
            (mul_nonneg (norm_nonneg _) (mul_nonneg hK0 (pow_nonneg (inv_nonneg.2 hρ.le) _)))
      _ = _ := by ring
  have hd : ‖dK uL j‖ ≤ c2 * Kb * √π * Real.exp (ρ / 8) * (j.factorial * ρ⁻¹ ^ j) := by
    rw [dK]
    refine (norm_sum_le _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range (j + 1), ‖cB uL i * ((1 / 8 : ℂ) ^ (j - i) /
        (j - i).factorial)‖ ≤ c2 * Kb * √π * (j.factorial * ρ⁻¹ ^ j) *
          ((ρ / 8) ^ (j - i) / (j - i).factorial) := fun i hi ↦ by
      have hij : i ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
      rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
      have hn8 : ‖(1 / 8 : ℂ)‖ = 1 / 8 := by norm_num
      rw [hn8]
      have hf : (i.factorial : ℝ) ≤ j.factorial := by exact_mod_cast Nat.factorial_le hij
      have hρ' : ρ⁻¹ ^ i = ρ⁻¹ ^ j * ρ ^ (j - i) := by
        rw [inv_pow, inv_pow, ← Nat.add_sub_cancel' hij, pow_add, Nat.add_sub_cancel_left]
        field_simp
      calc ‖cB uL i‖ * ((1 / 8) ^ (j - i) / (j - i).factorial)
          ≤ c2 * Kb * √π * (i.factorial * ρ⁻¹ ^ i) *
              ((1 / 8) ^ (j - i) / (j - i).factorial) := by
            gcongr; exact hc i
        _ ≤ c2 * Kb * √π * (j.factorial * ρ⁻¹ ^ i) *
            ((1 / 8) ^ (j - i) / (j - i).factorial) := by
            gcongr
        _ = c2 * Kb * √π * (j.factorial * ρ⁻¹ ^ j) *
            ((ρ / 8) ^ (j - i) / (j - i).factorial) := by
            rw [hρ']; simp only [div_pow, one_pow]; ring
    refine (Finset.sum_le_sum hterm).trans ?_
    rw [← Finset.mul_sum]
    have hs : ∑ i ∈ Finset.range (j + 1), (ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ) ≤
        Real.exp (ρ / 8) := by
      rw [Finset.sum_range_reflect (fun m ↦ (ρ / 8) ^ m / (m.factorial : ℝ)) (j + 1)
        |>.symm.trans (Finset.sum_congr rfl fun i hi ↦ by
          simp only [Nat.add_sub_cancel] ) |>.symm]
      exact Real.sum_le_exp_of_nonneg (by positivity) _
    have h0 : 0 ≤ c2 * Kb * √π * (j.factorial * ρ⁻¹ ^ j) := by
      have := pow_nonneg (inv_nonneg.2 hρ.le) j
      positivity
    calc c2 * Kb * √π * (j.factorial * ρ⁻¹ ^ j) *
          ∑ i ∈ Finset.range (j + 1), (ρ / 8) ^ (j - i) / ((j - i).factorial : ℝ)
        ≤ c2 * Kb * √π * (j.factorial * ρ⁻¹ ^ j) * Real.exp (ρ / 8) :=
          mul_le_mul_of_nonneg_left hs h0
      _ = _ := by ring
  have he := coeff_eq hyp240_uL hyp241b_uL j
  have hn : ‖V190.aP j‖ = q⁻¹ * ‖dK uL j‖ := by
    rw [← he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, inv_mul_cancel_left₀ hq.ne']
  rw [hn]
  calc q⁻¹ * ‖dK uL j‖ ≤ q⁻¹ * (c2 * Kb * √π * Real.exp (ρ / 8) *
        (j.factorial * ρ⁻¹ ^ j)) := by gcongr
    _ = _ := by ring

/-- **Theorem 240 (c)** of v230: `|α_j| ≤ K′·j!·1.95^{−j}`.

Scope: `α_j` is `aP j` of Lemma P192 (b) of v190 (`= c_j(φ) = cR φ j`, Theorem 226 of v213),
stated for both. Lemma P298 (a) at the conjugate saddle and Lemma P299 (d) are hypotheses, as
in `n76_thm240_b`.

[formalises: v230 Theorem 240 (c, given Lemmas P298 (a) at the conjugate saddle, P299 (d))] -/
theorem n76_thm240_c {uσ : ℂ → ℂ}
    (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j)
    (hP299 : AnalyticOnNhd ℂ (bB uσ) (closedBall 0 n76_fR)) :
    ∃ K, ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j ∧
      ‖cR goldenRatio j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j := by
  obtain ⟨Kb, hK0, hK⟩ := n76_thm240_bj hP298 hP299
  obtain ⟨K, hK⟩ := n76_aP_bound n76_fR_pos hK0 hK
  exact ⟨K, fun j ↦ ⟨hK j, by rw [← aP_eq_cR]; exact hK j⟩⟩

/-- **Theorem 240** of v230, (a), (b) and (c) together (see `n76_thm240_a`, `n76_thm240_b`,
`n76_thm240_c` for the scope).

[formalises: v230 Theorem 240 (given Lemmas P298 (a) at the conjugate saddle, P299 (d))] -/
theorem n76_thm240 {uσ : ℂ → ℂ}
    (hP298 : ∀ j, n76_fT uσ j = n76_rho (-1 / goldenRatio) j)
    (hP299 : AnalyticOnNhd ℂ (bB uσ) (closedBall 0 n76_fR)) :
    PowerSeries.mk (n76_fT uσ) =
      n76_eS (-1 / 4) * rescale (-1 : ℂ) (PowerSeries.mk (n76_fT uL)) ∧
    (∃ K, 0 ≤ K ∧ (∀ j, ‖bj uL j‖ ≤ K * n76_fR⁻¹ ^ j) ∧
      AnalyticOnNhd ℂ n76_fB (ball 0 n76_fR) ∧ (∀ σ ∈ ball (0 : ℂ) rhoB, n76_fB σ = bB uL σ) ∧
      (∀ σ ∈ ball (0 : ℂ) n76_fR, ‖n76_fB σ‖ ≤ K / (1 - ‖σ‖ / n76_fR)) ∧
      ∀ σ ∈ ball (0 : ℂ) n76_fR, ∀ J : ℕ,
        ‖n76_fB σ - ∑ j ∈ Finset.range J, bj uL j * σ ^ j‖ ≤
          K * (‖σ‖ / n76_fR) ^ J / (1 - ‖σ‖ / n76_fR)) ∧
    ∃ K, ∀ j : ℕ, ‖V190.aP j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j ∧
      ‖cR goldenRatio j‖ ≤ K * j.factorial * n76_fR⁻¹ ^ j :=
  ⟨n76_thm240_a hP298, n76_thm240_b hP298 hP299, n76_thm240_c hP298 hP299⟩

end MockTheta.N76
