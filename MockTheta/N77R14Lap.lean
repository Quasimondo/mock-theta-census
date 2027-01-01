module

public import MockTheta.N77R14Rest
import Mathlib.Tactic

/-!
# v281 Lemma P391: the main ray

On the main ray `u > ε` (`W = u` real, `t' = 2k²t`), `n77_r13_ratio` gives
`F_r(u/t')/(q; q)_∞ = (2kt/2π)^{1/2}exp(H(u)/t' + log G_r(u) − tc_r + E)` with the amplitude
`G_r = exp(Λ_r − (r + n + 3/2)W/(2k))` (`n77_r14_G`), and `H(u) ≤ π²/10 − (u − w*)²/4`
(`n77_r13_H_real`). Hence, uniformly in `n` (Gaussian integral),

  `|∫_{(ε,∞)} F_r(u/t')du/t'| ≤ C|(q; q)_∞||e^X|`   (`n77_r14_lap2`),

and for fixed `n`, by Laplace's method `laplace_amp` (`V(s) = H(w* + s)`, `A₂ = −√5/2`, amplitude
`g(s) = G_r(w* + s)`) and `(2kt/2π)^{1/2}(2πt'/(√5/2))^{1/2}/t' = 2^{1/2}5^{−1/4}k^{−1/2}`,

  `∫_{(ε,∞)} F_r(u/t')du/t' = (q; q)_∞·amp·G_r(w*)e^X + O(|t||(q; q)_∞||e^X|)`
  (`n77_r14_lap1`).
-/

open Complex Finset Set Filter Topology MeasureTheory QSeries.Modular QSeries.Analytic
open MockTheta.N74
open scoped QTheory Real

@[expose] public section

noncomputable section

namespace MockTheta.N77

/-- `∫_{(ε,∞)} φ = ∫ 1_{(ε − a,∞)}(s)φ(a + s)ds`. -/
lemma n77_r14_Ioi_full (φ : ℝ → ℂ) (a ε : ℝ) :
    ∫ u in Ioi ε, φ u = ∫ s : ℝ, (Ioi (ε - a)).indicator (fun s ↦ φ (a + s)) s := by
  rw [← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (μ := volume) (fun x ↦ (Ioi ε).indicator φ x) a]
  congr 1; funext s
  simp only [Set.indicator, Set.mem_Ioi]
  by_cases hs : ε - a < s
  · have h2 : ε < a + s := by linarith
    simp [hs, h2, add_comm]
  · have h2 : ¬ ε < s + a := fun h ↦ hs (by linarith)
    simp [hs, h2]

/-- `X = (π²/10)/t'`, `t' = 2k²t`. -/
lemma n77_r14_X_eq (k : ℕ) (t : ℂ) :
    n77_r10_X k t = ((π ^ 2 / 10 : ℝ) : ℂ) / (2 * k ^ 2 * t) := by
  rw [n77_r10_X]; push_cast; ring

/-- `Re(1/t') ≥ 0.35/(k²|t|)`. -/
lemma n77_r14_inv_re {k : ℕ} (hk : k ≠ 0) {t : ℂ} (ht : n77_r10_Sec t) :
    0.35 / (k ^ 2 * ‖t‖) ≤ (1 / (2 * k ^ 2 * t)).re := by
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hre := n77_r14_re_ge ht
  have e : (1 / (2 * k ^ 2 * t)) = ((1 / (2 * k ^ 2) : ℝ) : ℂ) * t⁻¹ := by
    push_cast; field_simp
  rw [e, re_ofReal_mul, inv_re, Complex.normSq_eq_norm_sq]
  rw [div_le_iff₀ (by positivity)]
  have e2 : 1 / (2 * k ^ 2) * (t.re / ‖t‖ ^ 2) * (k ^ 2 * ‖t‖) = t.re / (2 * ‖t‖) := by
    field_simp
  rw [e2, le_div_iff₀ (by positivity)]; linarith

/-- The `n`-uniform bound of the main ray. -/
theorem n77_r14_lap2 {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ C : ℝ, ∃ δ > 0, ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ → ∀ n r : ℕ, r < k →
      ‖∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)‖ ≤
        C * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ * ‖cexp (n77_r10_X k t)‖ := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hkr : (0 : ℝ) < k := by linarith
  obtain ⟨CE, hCE, d₀, hd₀, hrat⟩ := n77_r13_ratio hk hc hε
  obtain ⟨M, hM, hLam⟩ := n77_r14_Lam_bound hk hc hε
  refine ⟨2 * Real.exp (M + 1), min d₀ (min (1 / k) (1 / (CE + 1))),
    lt_min hd₀ (lt_min (by positivity) (by positivity)), fun t ht htd n r hr ↦ ?_⟩
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have ht0 := ht.1
  have htre := n77_r10_Sec_re ht
  have htd₀ : ‖t‖ < d₀ := htd.trans_le (min_le_left _ _)
  have htk : ‖t‖ ≤ 1 / k := htd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htE : ‖t‖ ≤ 1 / (CE + 1) := htd.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  set Q := qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)
  set EX := ‖cexp (n77_r10_X k t)‖
  set S := ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ)
  set ι := (1 / (2 * k ^ 2 * t)).re with hι
  have hι0 : 0 < ι := lt_of_lt_of_le (by positivity) (n77_r14_inv_re hk0 ht)
  have hQ0 : Q ≠ 0 := n77_r12_qq_ne h k htre
  have htn : ‖(2 * k ^ 2 * t : ℂ)‖ = 2 * k ^ 2 * ‖t‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_two]
  have hXre : (n77_r10_X k t).re = π ^ 2 / 10 * ι := by
    rw [n77_r14_X_eq, div_eq_mul_one_div, re_ofReal_mul]
  -- pointwise bound
  set b : ℝ := ι / 4 with hb
  have hb0 : 0 < b := by positivity
  set K0 : ℝ := ‖Q‖ * ‖S‖ / (2 * k ^ 2 * ‖t‖) * Real.exp (M + 1) * EX with hK0
  have hpt : ∀ u : ℝ, ε < u → ‖n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)‖ ≤
      K0 * Real.exp (-b * (u - n77_r13_ws) ^ 2) := by
    intro u hu
    have hu0 : 0 < u := hε.trans hu
    have hun : ‖(u : ℂ)‖ = u := by rw [Complex.norm_real, Real.norm_of_nonneg hu0.le]
    obtain ⟨E, hE, hFQ⟩ := hrat t ht htd₀ n r hr (u : ℂ) (by rw [hun, ofReal_re]; linarith)
      (by rw [hun]; exact hu.le)
    have hFe : n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) = Q * (S *
        cexp (n77_r13_H u / (2 * k ^ 2 * t) - ((r : ℂ) + n + 3 / 2) * u / (2 * k) -
          t * (n77_r12_c n r : ℂ) + n77_r13_Lam h k r u + E)) := by
      rw [← hFQ]; exact (mul_div_cancel₀ _ hQ0).symm
    obtain ⟨hHi, hHr⟩ := n77_r13_H_real hu0
    have hHre : (n77_r13_H u / (2 * k ^ 2 * t)).re =
        (n77_r13_H u).re * ι := by
      have e : n77_r13_H u = (((n77_r13_H u).re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [hHi])
      rw [e, div_eq_mul_one_div, re_ofReal_mul, ofReal_re]
    have hre1 : 0 ≤ (((r : ℂ) + n + 3 / 2) * u / (2 * k)).re := by
      rw [show ((r : ℂ) + n + 3 / 2) * u / (2 * k) = (((r + n + 3 / 2) * u / (2 * k) : ℝ) : ℂ) by
        push_cast; ring, ofReal_re]
      positivity
    have hre2 : 0 ≤ (t * (n77_r12_c n r : ℂ)).re := by
      rw [mul_comm, show ((n77_r12_c n r : ℕ) : ℂ) = (((n77_r12_c n r : ℕ) : ℝ) : ℂ) by
        push_cast; rfl, re_ofReal_mul]
      positivity
    have hre3 : (n77_r13_Lam h k r u).re ≤ M :=
      (re_le_norm _).trans
        (hLam r hr u (by rw [hun, ofReal_re]; linarith) (by rw [hun]; exact hu.le))
    have hre4 : E.re ≤ 1 := by
      refine (re_le_norm _).trans (hE.trans ?_)
      rw [le_div_iff₀ (by linarith)] at htE; nlinarith
    have hY : (n77_r13_H u / (2 * k ^ 2 * t) - ((r : ℂ) + n + 3 / 2) * u / (2 * k) -
        t * (n77_r12_c n r : ℂ) + n77_r13_Lam h k r u + E).re ≤
        (n77_r10_X k t).re + -b * (u - n77_r13_ws) ^ 2 + (M + 1) := by
      simp only [add_re, sub_re]
      rw [hHre, hXre, hb]
      have : (n77_r13_H u).re * ι ≤ (π ^ 2 / 10 - (u - n77_r13_ws) ^ 2 / 4) * ι :=
        mul_le_mul_of_nonneg_right hHr hι0.le
      nlinarith
    rw [norm_div, hFe, htn, norm_mul, norm_mul, Complex.norm_exp]
    calc ‖Q‖ * (‖S‖ * Real.exp (n77_r13_H u / (2 * k ^ 2 * t) - ((r : ℂ) + n + 3 / 2) * u /
          (2 * k) - t * (n77_r12_c n r : ℂ) + n77_r13_Lam h k r u + E).re) / (2 * k ^ 2 * ‖t‖) ≤
        ‖Q‖ * (‖S‖ * Real.exp ((n77_r10_X k t).re + -b * (u - n77_r13_ws) ^ 2 + (M + 1))) /
          (2 * k ^ 2 * ‖t‖) := by gcongr
      _ = _ := by
        rw [hK0, Real.exp_add, Real.exp_add, ← Complex.norm_exp]; ring
  -- integrate
  obtain ⟨hgi, hgv⟩ := n77_r14_gauss hb0 n77_r13_ws
  have h1 : ‖∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)‖ ≤
      ∫ u : ℝ in Ioi ε, K0 * Real.exp (-b * (u - n77_r13_ws) ^ 2) :=
    norm_integral_le_of_norm_le (hgi.const_mul K0).integrableOn
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ hpt u hu)
  have h2 : ∫ u : ℝ in Ioi ε, K0 * Real.exp (-b * (u - n77_r13_ws) ^ 2) ≤
      ∫ u : ℝ, K0 * Real.exp (-b * (u - n77_r13_ws) ^ 2) :=
    setIntegral_le_integral (hgi.const_mul K0) (Eventually.of_forall fun u ↦ by positivity)
  have h3 : ∫ u : ℝ, K0 * Real.exp (-b * (u - n77_r13_ws) ^ 2) = K0 * Real.sqrt (π / b) := by
    rw [integral_const_mul, hgv]
  -- `|S|√(π/b) ≤ 4k²|t|`
  have hS : ‖S‖ = Real.sqrt (k * ‖t‖ / π) := by
    rw [lm_norm_sqrt]; congr 1
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_two, norm_mul,
      Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    field_simp
  have hbS : ‖S‖ * Real.sqrt (π / b) ≤ 4 * k ^ 2 * ‖t‖ := by
    rw [hS, ← Real.sqrt_mul (by positivity)]
    have hb1 : 0.35 / (4 * (k ^ 2 * ‖t‖)) ≤ b := by
      rw [hb, le_div_iff₀ (by norm_num)]
      have := n77_r14_inv_re hk0 ht
      calc 0.35 / (4 * (k ^ 2 * ‖t‖)) * 4 = 0.35 / (k ^ 2 * ‖t‖) := by field_simp
        _ ≤ ι := this
    have hx : k * ‖t‖ / π * (π / b) ≤ (4 * k ^ 2 * ‖t‖) ^ 2 := by
      have e : k * ‖t‖ / π * (π / b) = k * ‖t‖ / b := by field_simp
      rw [e, div_le_iff₀ hb0]
      have := mul_le_mul_of_nonneg_left hb1 (by positivity : (0 : ℝ) ≤ (4 * k ^ 2 * ‖t‖) ^ 2)
      have e2 : (4 * k ^ 2 * ‖t‖) ^ 2 * (0.35 / (4 * (k ^ 2 * ‖t‖))) = 1.4 * k ^ 2 * ‖t‖ := by
        field_simp; ring
      rw [e2] at this
      nlinarith [mul_le_mul_of_nonneg_right hk1 (by positivity : (0 : ℝ) ≤ k * ‖t‖)]
    calc Real.sqrt (k * ‖t‖ / π * (π / b)) ≤ Real.sqrt ((4 * k ^ 2 * ‖t‖) ^ 2) :=
          Real.sqrt_le_sqrt hx
      _ = 4 * k ^ 2 * ‖t‖ := Real.sqrt_sq (by positivity)
  calc _ ≤ K0 * Real.sqrt (π / b) := h1.trans (h2.trans h3.le)
    _ = ‖Q‖ * Real.exp (M + 1) * EX * (‖S‖ * Real.sqrt (π / b)) / (2 * k ^ 2 * ‖t‖) := by
        rw [hK0]; ring
    _ ≤ ‖Q‖ * Real.exp (M + 1) * EX * (4 * k ^ 2 * ‖t‖) / (2 * k ^ 2 * ‖t‖) := by gcongr
    _ = 2 * Real.exp (M + 1) * ‖Q‖ * EX := by field_simp; ring

lemma n77_r14_log_diff (h : ℤ) {k : ℕ} (hk : k ≠ 0) (j : ℕ) {W : ℂ} (hW : 0 < W.re) :
    DifferentiableAt ℂ
      (fun W : ℂ ↦ Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1))) W := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hn : ‖cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)‖ < 1 := by
    rw [norm_mul, norm_pow, n77_r12_norm_eta, one_pow, mul_one, Complex.norm_exp,
      Real.exp_lt_one_iff, neg_re, neg_lt_zero,
      show W / k = ((1 / k : ℝ) : ℂ) * W by push_cast; ring, re_ofReal_mul]
    positivity
  have hs : 1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1) ∈ slitPlane := by
    rw [sub_eq_add_neg]; exact mem_slitPlane_of_norm_lt_one (by rwa [norm_neg])
  exact (by fun_prop : DifferentiableAt ℂ
    (fun W : ℂ ↦ 1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)) W).clog hs

/-- `G_r` is holomorphic on `Re W > 0`. -/
lemma n77_r14_G_diff (h : ℤ) {k : ℕ} (hk : k ≠ 0) (n r : ℕ) {W : ℂ} (hW : 0 < W.re) :
    DifferentiableAt ℂ (n77_r14_G h k n r) W := by
  have hL : DifferentiableAt ℂ (n77_r13_Lam h k r) W := by
    change DifferentiableAt ℂ (fun W : ℂ ↦ ∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) *
        Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)) -
      ∑ j ∈ range (k - 1), (1 / 2 - n77_r12_cw k j) *
        Complex.log (1 - n77_r12_eta h k ^ (j + 1)) -
      ∑ i ∈ range r, Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (i + 1))) W
    refine DifferentiableAt.sub (DifferentiableAt.sub ?_ (differentiableAt_const _)) ?_
    · exact DifferentiableAt.fun_sum fun j _ ↦
        (differentiableAt_const _).mul (n77_r14_log_diff h hk j hW)
    · exact DifferentiableAt.fun_sum fun i _ ↦ n77_r14_log_diff h hk i hW
  change DifferentiableAt ℂ (fun W ↦ cexp (n77_r13_Lam h k r W -
    ((r : ℂ) + n + 3 / 2) * W / (2 * k))) W
  exact (hL.sub (by fun_prop)).cexp

lemma n77_r14_G_meas (h : ℤ) (k n r : ℕ) : Measurable (n77_r14_G h k n r) := by
  have hl : ∀ j : ℕ, Measurable
      (fun W : ℂ ↦ Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1))) := fun j ↦
    Complex.measurable_log.comp (by fun_prop : Continuous
      (fun W : ℂ ↦ 1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1))).measurable
  have hL : Measurable (n77_r13_Lam h k r) := by
    change Measurable (fun W : ℂ ↦ ∑ j ∈ range k, (1 / 2 - n77_r12_cw k j) *
        Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (j + 1)) -
      ∑ j ∈ range (k - 1), (1 / 2 - n77_r12_cw k j) *
        Complex.log (1 - n77_r12_eta h k ^ (j + 1)) -
      ∑ i ∈ range r, Complex.log (1 - cexp (-(W / k)) * n77_r12_eta h k ^ (i + 1)))
    refine Measurable.sub (Measurable.sub ?_ measurable_const) ?_
    · exact Finset.measurable_fun_sum _ fun j _ ↦ (hl j).const_mul _
    · exact Finset.measurable_fun_sum _ fun i _ ↦ hl i
  change Measurable (fun W ↦ cexp (n77_r13_Lam h k r W - ((r : ℂ) + n + 3 / 2) * W / (2 * k)))
  exact Complex.measurable_exp.comp (hL.sub (by fun_prop))

/-- Taylor of `G_r` at `w*` to first order. -/
lemma n77_r14_G_taylor (h : ℤ) {k : ℕ} (hk : k ≠ 0) (n r : ℕ) :
    ∃ R > 0, ∃ L ≥ 0, ∃ g1 : ℂ, ∀ s : ℝ, |s| ≤ R →
      ‖n77_r14_G h k n r (n77_r13_ws + s) - n77_r14_G h k n r n77_r13_ws - g1 * s‖ ≤
        L * s ^ 2 := by
  have hws := n77_r13_ws_pos
  set R : ℝ := n77_r13_ws / 2 with hRdef
  have hR : 0 < R := by positivity
  set f : ℂ → ℂ := fun z ↦ n77_r14_G h k n r (n77_r13_ws + z) with hf
  have hre : ∀ z ∈ Metric.closedBall (0 : ℂ) R, 0 < ((n77_r13_ws : ℂ) + z).re := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz
    have h1 := abs_re_le_norm z
    rw [abs_le] at h1
    rw [add_re, ofReal_re]; linarith
  have hdiff : DifferentiableOn ℂ f (Metric.closedBall 0 R) := fun z hz ↦
    ((n77_r14_G_diff h hk n r (hre z hz)).comp z
      ((differentiableAt_id).const_add _)).differentiableWithinAt
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    hdiff.continuousOn
  refine ⟨R / 2, by positivity, 2 * |B| / R ^ 2, by positivity, iteratedDeriv 1 f 0,
    fun s hs ↦ ?_⟩
  have hz : ‖(s : ℂ)‖ ≤ R / 2 := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hT := norm_sub_taylor_le_of_sphere hR hdiff
    (fun z hz ↦ hB z (Metric.sphere_subset_closedBall hz)) 2 hz
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero,
    zero_add, Nat.factorial, Nat.cast_one, div_one, pow_zero, mul_one, pow_one] at hT
  have e : f s - (f 0 + iteratedDeriv 1 f 0 * (s : ℂ)) =
      n77_r14_G h k n r (n77_r13_ws + s) - n77_r14_G h k n r n77_r13_ws -
        iteratedDeriv 1 f 0 * s := by
    simp only [hf, add_zero]; ring
  rw [e] at hT
  refine hT.trans ?_
  rw [Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs]
  have : 2 * B ≤ 2 * |B| := by linarith [le_abs_self B]
  have hR2 : 0 < R ^ 2 := by positivity
  rw [mul_div_assoc', div_mul_eq_mul_div]
  gcongr

/-- `amp = (2kt/2π)^{1/2}(2πt'/(√5/2))^{1/2}/t'`, `t' = 2k²t`. -/
lemma n77_r14_amp_eq {k : ℕ} (hk : k ≠ 0) {t : ℂ} (ht : t ≠ 0) :
    ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) *
        (2 * π * (2 * k ^ 2 * t) / (-(-((√5 : ℝ) : ℂ) / 2))) ^ (1 / 2 : ℂ) /
          (2 * k ^ 2 * t) = (n77_r14_amp k : ℂ) := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast Nat.pos_of_ne_zero hk
  have hpi := Real.pi_pos
  have h5 : (0 : ℝ) < √5 := by positivity
  have e1 : (2 * k * t) / (2 * π) = ((k / π : ℝ) : ℂ) * t := by
    push_cast; field_simp
  have e2 : 2 * π * (2 * k ^ 2 * t) / (-(-((√5 : ℝ) : ℂ) / 2)) =
      ((8 * π * k ^ 2 / √5 : ℝ) : ℂ) * t := by
    have : ((√5 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h5.ne'
    push_cast; field_simp; ring
  rw [e1, e2, n77_r14_cpow_mul (by positivity) (by positivity) ht]
  have hk2 : (2 * k ^ 2 * t : ℂ) ≠ 0 := by
    have : (k : ℂ) ≠ 0 := by exact_mod_cast hk
    exact mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ this)) ht
  have e3 : ((Real.sqrt (k / π * (8 * π * k ^ 2 / √5)) : ℝ) : ℂ) * t / (2 * k ^ 2 * t) =
      ((Real.sqrt (k / π * (8 * π * k ^ 2 / √5)) / (2 * k ^ 2) : ℝ) : ℂ) := by
    push_cast; field_simp
  rw [e3]
  congr 1
  rw [div_eq_iff (by positivity)]
  rw [Real.sqrt_eq_iff_mul_self_eq (by positivity) (by unfold n77_r14_amp; positivity)]
  unfold n77_r14_amp
  have hs2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h54 : (5 : ℝ) ^ (-(1 / 4 : ℝ)) * (5 : ℝ) ^ (-(1 / 4 : ℝ)) = 1 / √5 := by
    rw [← Real.rpow_add (by norm_num), Real.sqrt_eq_rpow,
      show (-(1 / 4 : ℝ)) + -(1 / 4) = -(1 / 2) by norm_num, Real.rpow_neg (by norm_num)]
    exact (one_div _).symm
  have hk12 : (k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / k := by
    rw [← Real.rpow_add hkr]; norm_num; rw [Real.rpow_neg_one]
  have e4 : √2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * k ^ 2) *
      (√2 * (5 : ℝ) ^ (-(1 / 4 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ)) * (2 * k ^ 2)) =
      (√2 * √2) * ((5 : ℝ) ^ (-(1 / 4 : ℝ)) * (5 : ℝ) ^ (-(1 / 4 : ℝ))) *
        ((k : ℝ) ^ (-(1 / 2 : ℝ)) * (k : ℝ) ^ (-(1 / 2 : ℝ))) * (4 * k ^ 4) := by ring
  rw [e4, hs2, h54, hk12]
  field_simp
  ring

/-- Uniformization over `r < k`. -/
lemma n77_r14_unif {k : ℕ} {P : ℕ → ℝ → ℝ → Prop}
    (hmono : ∀ r C C' δ δ', C ≤ C' → 0 < δ' → δ' ≤ δ → P r C δ → P r C' δ')
    (h : ∀ r < k, ∃ C : ℝ, ∃ δ > 0, P r C δ) : ∃ C : ℝ, ∃ δ > 0, ∀ r < k, P r C δ := by
  induction k with
  | zero => exact ⟨0, 1, one_pos, fun r hr ↦ absurd hr (Nat.not_lt_zero _)⟩
  | succ m ih =>
    obtain ⟨C, δ, hδ, hP⟩ := ih fun r hr ↦ h r (by omega)
    obtain ⟨C', δ', hδ', hP'⟩ := h m (by omega)
    refine ⟨max C C', min δ δ', lt_min hδ hδ', fun r hr ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with hr | rfl
    · exact hmono r C _ δ _ (le_max_left _ _) (lt_min hδ hδ') (min_le_left _ _) (hP r hr)
    · exact hmono r C' _ δ' _ (le_max_right _ _) (lt_min hδ hδ') (min_le_right _ _) hP'

lemma n77_r14_ws_gt : 1 / 2 < n77_r13_ws := by
  have h := Real.one_sub_inv_le_log_of_pos Real.goldenRatio_pos
  have hi : Real.goldenRatio⁻¹ = Real.goldenRatio - 1 :=
    inv_eq_of_mul_eq_one_right (by linear_combination Real.goldenRatio_sq)
  have h5 : √5 < 2.5 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  rw [hi] at h
  unfold n77_r13_ws
  simp only [Real.goldenRatio] at h
  linarith

set_option maxHeartbeats 1600000 in
-- Laplace's method with its eleven hypotheses checked one by one
/-- **The main ray for fixed `n` and `r`** (Laplace's method). -/
theorem n77_r14_lap1_r {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (n r : ℕ) (hr : r < k) :
    ∃ C : ℝ, ∃ δ > 0, ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ‖(∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)) -
          qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) *
            ((n77_r14_amp k : ℂ) * n77_r14_G h k n r n77_r13_ws) * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
          ‖cexp (n77_r10_X k t)‖ := by
  have hk0 : k ≠ 0 := by obtain ⟨m, rfl⟩ := hk; omega
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hk0
  have hkr : (0 : ℝ) < k := by linarith
  have hws := n77_r14_ws_gt
  obtain ⟨CE, hCE, d₀, hd₀, hrat⟩ := n77_r13_ratio hk hc hε
  obtain ⟨M, hM, hLam⟩ := n77_r14_Lam_bound hk hc hε
  obtain ⟨r₁, hr₁, C₄, hC₄, A3, hTay⟩ := n77_r13_taylor
  obtain ⟨RG, hRG, L, hL, g1, hGT⟩ := n77_r14_G_taylor h hk0 n r
  set rl : ℝ := min r₁ (min RG (1 / 8)) with hrl
  have hrl0 : 0 < rl := lt_min hr₁ (lt_min hRG (by norm_num))
  set cr : ℝ := (n77_r12_c n r : ℝ) with hcr
  have hcr0 : 0 ≤ cr := Nat.cast_nonneg _
  set Cl : ℝ := max (Real.exp (M + 1)) (Real.exp M * 2 * (cr + CE)) with hCl
  have hCl0 : 0 ≤ Cl := le_max_of_le_left (Real.exp_pos _).le
  set g0 := n77_r14_G h k n r n77_r13_ws with hg0
  obtain ⟨T₀, hT₀, K, hK⟩ := laplace_amp (c := 1 / 8) (r := rl) (C₄ := C₄) (Φ3 := ‖A3‖) (C := Cl)
    (G0 := ‖g0‖) (G1 := ‖g1‖) (L := L) (by norm_num) hrl0 hC₄ (norm_nonneg _) hCl0
    (norm_nonneg _) (norm_nonneg _) hL
  refine ⟨K * Real.sqrt (2 * k ^ 3 / π),
    min d₀ (min (T₀ / (2 * k ^ 2)) (min (1 / (cr + CE + 1)) 1)),
    lt_min hd₀ (lt_min (by positivity) (lt_min (by positivity) one_pos)), fun t ht htd ↦ ?_⟩
  have hT : 0 < ‖t‖ := norm_pos_iff.2 ht.1
  have ht0 := ht.1
  have htre := n77_r10_Sec_re ht
  have htd₀ : ‖t‖ < d₀ := htd.trans_le (min_le_left _ _)
  have htT₀ : ‖t‖ ≤ T₀ / (2 * k ^ 2) :=
    htd.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have htc : ‖t‖ ≤ 1 / (cr + CE + 1) :=
    htd.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hT1 : ‖t‖ ≤ 1 :=
    htd.le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hwT : (cr + CE) * ‖t‖ ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at htc; nlinarith
  set Q := qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) with hQ
  set EX := ‖cexp (n77_r10_X k t)‖ with hEX
  have hk2 : (k : ℂ) ≠ 0 := by exact_mod_cast hk0
  have ht'0 : (2 * k ^ 2 * t : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero _ hk2)) ht0
  have ht'n : ‖(2 * k ^ 2 * t : ℂ)‖ = 2 * k ^ 2 * ‖t‖ := by
    rw [norm_mul, norm_mul, norm_pow, Complex.norm_natCast, Complex.norm_two]
  have hS0 : ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff]; push Not; intro h0; exfalso
    have hp : (2 * π : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (2 * π : ℝ) ≠ 0)
    exact div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hk2) ht0) hp h0
  have hQ0 : Q ≠ 0 := n77_r12_qq_ne h k htre
  -- the functions of Laplace's method
  set V : ℝ → ℂ := Set.piecewise {s : ℝ | 0 < n77_r13_ws + s}
    (fun s ↦ n77_r13_H (n77_r13_ws + s)) (fun s ↦ ((π ^ 2 / 10 - s ^ 2 / 4 : ℝ) : ℂ)) with hV
  set g : ℝ → ℂ := (Ioi (ε - n77_r13_ws)).indicator
    (fun s ↦ n77_r14_G h k n r (n77_r13_ws + s)) with hg
  set f : ℝ → ℂ := (Ioi (ε - n77_r13_ws)).indicator (fun s ↦ n77_r12_F h k n r t
    ((n77_r13_ws + s) / (2 * k ^ 2 * t)) / (Q * ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ))) with hf
  -- the key identity on the main ray
  have hkey : ∀ s : ℝ, ε - n77_r13_ws < s → ∃ w : ℂ, ‖w‖ ≤ (cr + CE) * ‖t‖ ∧
      n77_r12_F h k n r t ((n77_r13_ws + s) / (2 * k ^ 2 * t)) /
          (Q * ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ)) =
        cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t)) *
          n77_r14_G h k n r (n77_r13_ws + s) * cexp w ∧
      ‖n77_r14_G h k n r (n77_r13_ws + s)‖ ≤ Real.exp M := by
    intro s hs
    have hu : 0 < n77_r13_ws + s := by linarith
    have hW : ((n77_r13_ws : ℂ) + s) = ((n77_r13_ws + s : ℝ) : ℂ) := by push_cast; rfl
    have hWn : ‖((n77_r13_ws : ℂ) + s)‖ = n77_r13_ws + s := by
      rw [hW, Complex.norm_real, Real.norm_of_nonneg hu.le]
    have hWre : ((n77_r13_ws : ℂ) + s).re = n77_r13_ws + s := by rw [hW, ofReal_re]
    have hcone : 3 / 10 * ‖((n77_r13_ws : ℂ) + s)‖ ≤ ((n77_r13_ws : ℂ) + s).re := by
      rw [hWn, hWre]; linarith
    have hWε : ε ≤ ‖((n77_r13_ws : ℂ) + s)‖ := by rw [hWn]; linarith
    obtain ⟨E, hE, hFQ⟩ := hrat t ht htd₀ n r hr _ hcone hWε
    refine ⟨-(t * cr) + E, ?_, ?_, ?_⟩
    · refine (norm_add_le _ _).trans ?_
      rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcr0]; linarith
    · rw [← div_div, hFQ, hcr]
      rw [mul_div_cancel_left₀ _ hS0, n77_r14_G, ← Complex.exp_add,
        ← Complex.exp_add]
      congr 1; push_cast; ring
    · rw [n77_r14_G, Complex.norm_exp]
      refine Real.exp_le_exp.2 ?_
      rw [sub_re]
      have h1 := (re_le_norm _).trans (hLam r hr _ hcone hWε)
      have h2 : 0 ≤ (((r : ℂ) + n + 3 / 2) * ((n77_r13_ws : ℂ) + s) / (2 * k)).re := by
        rw [hW, show ((r : ℂ) + n + 3 / 2) * ((n77_r13_ws + s : ℝ) : ℂ) / (2 * k) =
          (((r + n + 3 / 2) * (n77_r13_ws + s) / (2 * k) : ℝ) : ℂ) by push_cast; ring, ofReal_re]
        positivity
      linarith
  have hin : ∀ s : ℝ, |s| ≤ rl → ε - n77_r13_ws < s := by
    intro s hs
    have : |s| ≤ 1 / 8 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
    rw [abs_le] at this; linarith
  have hVin : ∀ s : ℝ, 0 < n77_r13_ws + s → V s = n77_r13_H (n77_r13_ws + s) := fun s hs ↦
    Set.piecewise_eq_of_mem _ _ _ hs
  have hpos : ∀ s : ℝ, ε - n77_r13_ws < s → 0 < n77_r13_ws + s := fun s hs ↦ by linarith
  -- `Re(|t|/t) ≥ 7/10`
  have hw : (7 / 10 : ℝ) ≤ ((‖(2 * k ^ 2 * t : ℂ)‖ : ℂ) / (2 * k ^ 2 * t)).re := by
    have e : ((‖(2 * k ^ 2 * t : ℂ)‖ : ℂ) / (2 * k ^ 2 * t)) = ((‖t‖ : ℝ) : ℂ) * t⁻¹ := by
      rw [ht'n]; push_cast; field_simp
    rw [e, re_ofReal_mul, inv_re, Complex.normSq_eq_norm_sq]
    have := n77_r14_re_ge ht
    rw [show ‖t‖ * (t.re / ‖t‖ ^ 2) = t.re / ‖t‖ by field_simp, le_div_iff₀ hT]
    exact this
  obtain ⟨hfi, hbound⟩ := hK (2 * k ^ 2 * t) ht'0 (by
      rw [ht'n]; rw [le_div_iff₀ (by positivity)] at htT₀; linarith)
    ((π ^ 2 / 10 : ℝ) : ℂ) (-((√5 : ℝ) : ℂ) / 2) A3 g0 g1 V f g le_rfl le_rfl le_rfl
    (by -- measurability of `V`
      refine ContinuousOn.measurable_piecewise (fun s hs ↦ ?_)
        (by fun_prop : Continuous fun s : ℝ ↦ ((π ^ 2 / 10 - s ^ 2 / 4 : ℝ) : ℂ)).continuousOn
        (measurableSet_lt measurable_const (by fun_prop))
      have hre : 0 < ((n77_r13_ws : ℂ) + s).re := by simpa using hs
      exact (ContinuousAt.comp (f := fun s : ℝ ↦ (n77_r13_ws : ℂ) + s)
        (n77_r13_H_hasDeriv hre).continuousAt (by fun_prop)).continuousWithinAt)
    ((n77_r14_G_meas h k n r).comp (by fun_prop) |>.indicator measurableSet_Ioi)
    (((n77_r12_F_differentiable h k n r htre).continuous.measurable.comp
      (by fun_prop : Measurable fun s : ℝ ↦ ((n77_r13_ws + s : ℂ) / (2 * k ^ 2 * t)))
        |>.div_const _ |>.indicator measurableSet_Ioi).aestronglyMeasurable)
    (fun s hs ↦ by -- Taylor of `V`
      rw [hVin s (hpos s (hin s hs))]
      exact hTay s (hs.trans (min_le_left _ _)))
    (fun s ↦ by -- the decay of `V`
      obtain ⟨v, hv, hvs⟩ : ∃ v : ℝ, v ≤ -(s ^ 2 / 4) ∧ V s - ((π ^ 2 / 10 : ℝ) : ℂ) = v := by
        by_cases hs : 0 < n77_r13_ws + s
        · obtain ⟨hi, hre⟩ := n77_r13_H_real hs
          refine ⟨(n77_r13_H (n77_r13_ws + s : ℝ)).re - π ^ 2 / 10, ?_, ?_⟩
          · rw [show n77_r13_ws + s - n77_r13_ws = s by ring] at hre; linarith
          · rw [hVin s hs]
            have e : ((n77_r13_ws : ℂ) + s) = ((n77_r13_ws + s : ℝ) : ℂ) := by push_cast; rfl
            rw [e]
            exact Complex.ext (by simp) (by simp only [sub_im, ofReal_im, sub_zero]; exact hi)
        · refine ⟨-(s ^ 2 / 4), le_rfl, ?_⟩
          rw [hV, Set.piecewise_eq_of_notMem _ _ _
            (show s ∉ {s : ℝ | 0 < n77_r13_ws + s} from hs)]; push_cast; ring
      rw [hvs, re_ofReal_mul]
      have h1 : min (s ^ 2) |s| ≤ s ^ 2 := min_le_left _ _
      have h2 : 0 ≤ s ^ 2 := sq_nonneg s
      nlinarith)
    (fun s hs ↦ by -- Taylor of `g`
      rw [hg, Set.indicator_of_mem (hin s hs)]
      exact hGT s (hs.trans ((min_le_right _ _).trans (min_le_left _ _))))
    (fun s ↦ by -- the bound of `g`
      have h1 : 1 ≤ Real.exp (Cl * |s|) := Real.one_le_exp (by positivity)
      by_cases hs : s ∈ Ioi (ε - n77_r13_ws)
      · rw [hg, Set.indicator_of_mem hs]
        obtain ⟨-, -, -, hGb⟩ := hkey s hs
        have : Real.exp M ≤ Cl := le_max_of_le_left (Real.exp_le_exp.2 (by linarith))
        nlinarith [Real.exp_pos M]
      · rw [hg, Set.indicator_of_notMem hs, norm_zero]; positivity)
    (fun s ↦ by -- the bound of `f`
      have h1 : 1 ≤ Real.exp (Cl * |s|) := Real.one_le_exp (by positivity)
      by_cases hs : s ∈ Ioi (ε - n77_r13_ws)
      · rw [hf, Set.indicator_of_mem hs]
        obtain ⟨w, hwn, hfe, hGb⟩ := hkey s hs
        rw [hfe, hVin s (hpos s hs), norm_mul, norm_mul]
        have hew : ‖cexp w‖ ≤ Real.exp 1 := by
          rw [Complex.norm_exp]; exact Real.exp_le_exp.2 ((re_le_norm w).trans (hwn.trans hwT))
        have hC1 : Real.exp M * Real.exp 1 ≤ Cl := by
          rw [← Real.exp_add]; exact le_max_left _ _
        have hN := norm_nonneg (cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t)))
        calc _ ≤ ‖cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t))‖ * Real.exp M *
              Real.exp 1 := by gcongr
          _ ≤ ‖cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t))‖ * Cl := by
              rw [mul_assoc]; gcongr
          _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg hCl0 hN)]
      · rw [hf, Set.indicator_of_notMem hs, norm_zero]; positivity)
    (fun s hs ↦ by -- the local error of `f`
      obtain ⟨w, hwn, hfe, hGb⟩ := hkey s (hin s hs)
      rw [hf, hg, Set.indicator_of_mem (hin s hs), Set.indicator_of_mem (hin s hs)]
      rw [hfe, hVin s (hpos s (hin s hs))]
      have e : cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t)) *
          n77_r14_G h k n r (n77_r13_ws + s) * cexp w -
            cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t)) *
              n77_r14_G h k n r (n77_r13_ws + s) =
          cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t)) *
            n77_r14_G h k n r (n77_r13_ws + s) * (cexp w - 1) := by ring
      rw [e, norm_mul, norm_mul]
      have hw1 : ‖w‖ ≤ 1 := hwn.trans hwT
      have hew := Complex.norm_exp_sub_one_le hw1
      have hC2 : Real.exp M * 2 * (cr + CE) ≤ Cl := le_max_right _ _
      have hN := norm_nonneg (cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t)))
      have hTt : ‖t‖ ≤ ‖(2 * k ^ 2 * t : ℂ)‖ := by
        rw [ht'n]; nlinarith [pow_le_pow_left₀ (by norm_num) hk1 2]
      calc _ ≤ ‖cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t))‖ * Real.exp M *
            (2 * ((cr + CE) * ‖t‖)) := by gcongr; linarith
        _ = ‖cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t))‖ *
            (Real.exp M * 2 * (cr + CE)) * ‖t‖ := by ring
        _ ≤ ‖cexp (n77_r13_H (n77_r13_ws + s) / (2 * k ^ 2 * t))‖ * Cl *
            ‖(2 * k ^ 2 * t : ℂ)‖ := by gcongr
        _ = _ := by ring)
  -- translate back
  have hint : ∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t) =
      Q * ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) / (2 * k ^ 2 * t) * ∫ s : ℝ, f s := by
    rw [n77_r14_Ioi_full _ n77_r13_ws ε, ← integral_const_mul]
    congr 1; funext s
    by_cases hs : s ∈ Ioi (ε - n77_r13_ws)
    · rw [hf, Set.indicator_of_mem hs, Set.indicator_of_mem hs]
      push_cast; field_simp
    · rw [hf, Set.indicator_of_notMem hs, Set.indicator_of_notMem hs, mul_zero]
  have hmain : Q * ((n77_r14_amp k : ℂ) * g0) * cexp (n77_r10_X k t) =
      Q * ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) / (2 * k ^ 2 * t) *
        ((2 * π * (2 * k ^ 2 * t) / (-(-((√5 : ℝ) : ℂ) / 2))) ^ (1 / 2 : ℂ) *
          cexp (((π ^ 2 / 10 : ℝ) : ℂ) / (2 * k ^ 2 * t)) * g0) := by
    rw [← n77_r14_amp_eq hk0 ht0, n77_r14_X_eq]; ring
  rw [hint, hmain, ← mul_sub, norm_mul]
  have hS : ‖((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ)‖ = Real.sqrt (k * ‖t‖ / π) := by
    rw [lm_norm_sqrt]; congr 1
    rw [norm_div, norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_two, norm_mul,
      Complex.norm_two, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    field_simp
  have hEX' : ‖cexp (((π ^ 2 / 10 : ℝ) : ℂ) / (2 * k ^ 2 * t))‖ = EX := by
    rw [hEX, n77_r14_X_eq]
  rw [hEX'] at hbound
  have h32 : ‖(2 * k ^ 2 * t : ℂ)‖ ^ (3 / 2 : ℝ) =
      ‖(2 * k ^ 2 * t : ℂ)‖ * Real.sqrt ‖(2 * k ^ 2 * t : ℂ)‖ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' (norm_nonneg _) (by norm_num)]; norm_num
  have hsq : Real.sqrt (k * ‖t‖ / π) * Real.sqrt (2 * k ^ 2 * ‖t‖) =
      Real.sqrt (2 * k ^ 3 / π) * ‖t‖ := by
    rw [← Real.sqrt_mul (by positivity), show k * ‖t‖ / π * (2 * k ^ 2 * ‖t‖) =
      2 * k ^ 3 / π * ‖t‖ ^ 2 by field_simp, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hT.le]
  calc ‖Q * ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) / (2 * k ^ 2 * t)‖ * ‖(∫ s : ℝ, f s) -
        (2 * π * (2 * k ^ 2 * t) / (-(-((√5 : ℝ) : ℂ) / 2))) ^ (1 / 2 : ℂ) *
          cexp (((π ^ 2 / 10 : ℝ) : ℂ) / (2 * k ^ 2 * t)) * g0‖ ≤
      ‖Q * ((2 * k * t) / (2 * π)) ^ (1 / 2 : ℂ) / (2 * k ^ 2 * t)‖ *
        (K * ‖(2 * k ^ 2 * t : ℂ)‖ ^ (3 / 2 : ℝ) * EX) :=
        mul_le_mul_of_nonneg_left hbound (norm_nonneg _)
    _ = K * Real.sqrt (2 * k ^ 3 / π) * ‖t‖ * ‖Q‖ * EX := by
      rw [norm_div, norm_mul, hS, h32, ht'n, show K * Real.sqrt (2 * k ^ 3 / π) * ‖t‖ * ‖Q‖ * EX =
        K * (Real.sqrt (2 * k ^ 3 / π) * ‖t‖) * ‖Q‖ * EX by ring, ← hsq,
        div_mul_eq_mul_div, div_eq_iff (by positivity)]
      ring

/-- **The main ray for fixed `n`**: `∫_{(ε,∞)} F_r(u/t')du/t' = (q; q)_∞·amp·G_r(w*)e^X +
O(|t||(q; q)_∞||e^X|)`, uniformly in `r < k`. -/
theorem n77_r14_lap1 {h : ℤ} {k : ℕ} (hk : Odd k) (hc : Int.gcd h k = 1) {ε : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1 / 1000) (n : ℕ) :
    ∃ C : ℝ, ∃ δ > 0, ∀ r : ℕ, r < k → ∀ t : ℂ, n77_r10_Sec t → ‖t‖ < δ →
      ‖(∫ u : ℝ in Ioi ε, n77_r12_F h k n r t (u / (2 * k ^ 2 * t)) / (2 * k ^ 2 * t)) -
          qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t) *
            ((n77_r14_amp k : ℂ) * n77_r14_G h k n r n77_r13_ws) * cexp (n77_r10_X k t)‖ ≤
        C * ‖t‖ * ‖qPochhammerInf (n77_r12_q h k t) (n77_r12_q h k t)‖ *
          ‖cexp (n77_r10_X k t)‖ := by
  refine n77_r14_unif (fun r C C' δ δ' hC _ hδ hP t ht htd ↦ (hP t ht (htd.trans_le hδ)).trans
    (by gcongr)) fun r hr ↦ n77_r14_lap1_r hk hc hε hε1 n r hr

end MockTheta.N77
