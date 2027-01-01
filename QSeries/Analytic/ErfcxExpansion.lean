module

public import QSeries.Analytic.ErfcxDawson
public import QSeries.Analytic.LaplaceMonomial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# The asymptotic expansion of `erfcx` with an explicit remainder, and holomorphy

* `abs_exp_neg_sub_expTr_le`: `|e^{−s} − Σ_{m<J}(−s)^m/m!| ≤ s^J/J!` for `s ≥ 0`;
* `norm_erfcx_sub_sum_le`: for `Re w > 0` and every `J`,
  `‖erfcx w − (2/√π)Σ_{m<J}(−1)^m(2m)!/(m!(2w)^{2m+1})‖ ≤ (2/√π)(2J)!/(J!(2Re w)^{2J+1})`
  (the Taylor polynomial of `e^{−t²}` in `(2/√π)∫₀^∞e^{−t²−2wt}dt`); the terms are
  `(1/(√π w))(−1)^m(2m−1)!!/(2w²)^m`;
* `differentiable_erfcx`: `erfcx` is entire.
-/

@[expose] public section

open Filter Topology Finset Complex MeasureTheory Set
open scoped Real Nat

noncomputable section

namespace QSeries.Analytic

/-! ### Taylor's bound for `e^{−s}` -/

/-- `Σ_{m<J}(−s)^m/m!`. -/
def expTr (J : ℕ) (s : ℝ) : ℝ := ∑ m ∈ range J, (-s) ^ m / m !

lemma hasDerivAt_expTr (J : ℕ) (s : ℝ) :
    HasDerivAt (expTr (J + 1)) (-expTr J s) s := by
  have e : expTr (J + 1) = fun s : ℝ ↦ 1 + ∑ m ∈ range J, (-s) ^ (m + 1) / ((m + 1) ! : ℝ) := by
    funext s; rw [expTr, sum_range_succ']; simp [add_comm]
  rw [e]
  have hs : HasDerivAt (fun s : ℝ ↦ ∑ m ∈ range J, (-s) ^ (m + 1) / ((m + 1) ! : ℝ))
      (∑ m ∈ range J, -((-s) ^ m / (m ! : ℝ))) s := by
    refine HasDerivAt.fun_sum fun m _ ↦ ?_
    have h := ((hasDerivAt_neg s).pow (m + 1)).div_const ((m + 1) ! : ℝ)
    convert h using 1
    rw [Nat.factorial_succ]; push_cast; field_simp
  convert (hasDerivAt_const s (1 : ℝ)).add hs using 1
  rw [expTr, ← sum_neg_distrib]; ring

theorem abs_exp_neg_sub_expTr_le (J : ℕ) {s : ℝ} (hs : 0 ≤ s) :
    |Real.exp (-s) - expTr J s| ≤ s ^ J / J ! := by
  induction J generalizing s with
  | zero =>
    simp only [expTr, range_zero, sum_empty, sub_zero, pow_zero, Nat.factorial_zero,
      Nat.cast_one, div_one]
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.2 (by linarith)
  | succ J ih =>
    -- `g_± = s^{J+1}/(J+1)! ∓ (e^{−s} − expTr (J+1) s)` are monotone on `[0, ∞)`
    have hd : ∀ x, HasDerivAt (fun x ↦ Real.exp (-x) - expTr (J + 1) x)
        (-(Real.exp (-x) - expTr J x)) x := by
      intro x
      have := ((hasDerivAt_neg x).exp).sub (hasDerivAt_expTr J x)
      convert this using 1; ring
    have hp : ∀ x, HasDerivAt (fun x : ℝ ↦ x ^ (J + 1) / ((J + 1) ! : ℝ)) (x ^ J / J !) x := by
      intro x
      have := (hasDerivAt_pow (J + 1) x).div_const ((J + 1) ! : ℝ)
      convert this using 1
      rw [Nat.factorial_succ]; push_cast; field_simp
    have hmono : ∀ σ : ℝ, σ = 1 ∨ σ = -1 → MonotoneOn
        (fun x ↦ x ^ (J + 1) / ((J + 1) ! : ℝ) - σ * (Real.exp (-x) - expTr (J + 1) x))
        (Ici 0) := by
      intro σ hσ
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) ?_ (fun x _ ↦
        (((hp x).sub ((hd x).const_mul σ))).hasDerivWithinAt) (fun x hx ↦ ?_)
      · exact (HasDerivAt.continuousOn fun x _ ↦ (hp x).sub ((hd x).const_mul σ))
      · rw [interior_Ici] at hx
        have := ih (le_of_lt hx)
        rw [abs_le] at this
        rcases hσ with rfl | rfl <;> nlinarith
    have h0 : Real.exp (-0) - expTr (J + 1) 0 = 0 := by
      simp [expTr, sum_range_succ']
    have hp1 := hmono 1 (Or.inl rfl) (mem_Ici.2 le_rfl) hs hs
    have hm1 := hmono (-1) (Or.inr rfl) (mem_Ici.2 le_rfl) hs hs
    simp only [h0, mul_zero, sub_zero, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, zero_div] at hp1 hm1
    rw [abs_le]; constructor <;> linarith

/-! ### The expansion of `erfcx` -/

lemma integrableOn_pow_mul_exp_neg_real {b : ℝ} (hb : 0 < b) (k : ℕ) :
    IntegrableOn (fun t : ℝ ↦ t ^ k * Real.exp (-b * t)) (Ioi 0) := by
  have h := (integrableOn_pow_mul_cexp_neg_Ioi (ξ := (b : ℂ)) (by simpa using hb) k).norm
  refine IntegrableOn.congr_fun h (fun t ht ↦ ?_) measurableSet_Ioi
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (le_of_lt ht), Complex.norm_exp]
  congr 2; simp

lemma integral_pow_mul_exp_neg_real {b : ℝ} (hb : 0 < b) (k : ℕ) :
    ∫ t in Ioi (0 : ℝ), t ^ k * Real.exp (-b * t) = k ! / b ^ (k + 1) := by
  have h := integral_pow_mul_cexp_neg_Ioi (ξ := (b : ℂ)) (by simpa using hb) k
  have e : ∀ t : ℝ, (t : ℂ) ^ k * cexp (-(b : ℂ) * t) = ((t ^ k * Real.exp (-b * t) : ℝ) : ℂ) := by
    intro t; push_cast; rfl
  simp_rw [e] at h
  rw [integral_complex_ofReal] at h
  exact_mod_cast h

lemma integrableOn_cexp_erfcx {w : ℂ} (hw : 0 < w.re) :
    IntegrableOn (fun t : ℝ ↦ cexp (-(t : ℂ) ^ 2 - 2 * w * t)) (Ioi 0) := by
  have h := integrableOn_pow_mul_cexp_neg_Ioi (ξ := 2 * w) (by simp; linarith) 0
  refine Integrable.mono' h.norm (by fun_prop : Continuous fun t : ℝ ↦
    cexp (-(t : ℂ) ^ 2 - 2 * w * t)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t _ ↦ ?_)
  simp only [pow_zero, one_mul, Complex.norm_exp]
  apply Real.exp_le_exp.2
  have : ((t : ℂ) ^ 2).re = t ^ 2 := by simp [sq]
  simp only [sub_re, neg_re, this, mul_re]
  simp; nlinarith [sq_nonneg t]

/-- **The expansion of `erfcx` with remainder**: for `Re w > 0` and every `J`,
`‖erfcx w − (2/√π)Σ_{m<J}(−1)^m(2m)!/(m!(2w)^{2m+1})‖ ≤ (2/√π)(2J)!/(J!(2Re w)^{2J+1})`. -/
theorem norm_erfcx_sub_sum_le {w : ℂ} (hw : 0 < w.re) (J : ℕ) :
    ‖erfcx w - 2 / ((√π : ℝ) : ℂ) * ∑ m ∈ range J,
        (-1) ^ m * ((2 * m) ! : ℂ) / ((m ! : ℂ) * (2 * w) ^ (2 * m + 1))‖ ≤
      2 / √π * ((2 * J) ! / (J ! * (2 * w.re) ^ (2 * J + 1))) := by
  have hξ : 0 < (2 * w).re := by simp; linarith
  have hb : 0 < 2 * w.re := by linarith
  have hsp : (0 : ℝ) < √π := Real.sqrt_pos.2 Real.pi_pos
  set D : ℝ → ℂ := fun t ↦ cexp (-(t : ℂ) ^ 2 - 2 * w * t) - ∑ m ∈ range J,
    ((-1) ^ m / (m ! : ℂ)) * ((t : ℂ) ^ (2 * m) * cexp (-(2 * w) * t))
  have hD : ∀ t : ℝ, D t = ((Real.exp (-(t ^ 2)) - expTr J (t ^ 2) : ℝ) : ℂ) *
      cexp (-(2 * w) * t) := by
    intro t
    simp only [D, expTr]
    push_cast
    rw [sub_mul, sum_mul, ← Complex.exp_add]
    congr 1
    · congr 1; ring
    · refine sum_congr rfl fun m _ ↦ ?_
      ring
  have hint : ∀ m : ℕ, IntegrableOn (fun t : ℝ ↦ ((-1) ^ m / (m ! : ℂ)) *
      ((t : ℂ) ^ (2 * m) * cexp (-(2 * w) * t))) (Ioi 0) := fun m ↦
    (integrableOn_pow_mul_cexp_neg_Ioi hξ (2 * m)).const_mul _
  have hDint : ∫ t in Ioi (0 : ℝ), D t = (∫ t in Ioi (0 : ℝ), cexp (-(t : ℂ) ^ 2 - 2 * w * t)) -
      ∑ m ∈ range J, (-1) ^ m * ((2 * m) ! : ℂ) / ((m ! : ℂ) * (2 * w) ^ (2 * m + 1)) := by
    simp only [D]
    rw [integral_sub (integrableOn_cexp_erfcx hw) (integrable_finsetSum _ fun m _ ↦ hint m),
      integral_finsetSum _ fun m _ ↦ hint m]
    congr 1
    refine sum_congr rfl fun m _ ↦ ?_
    rw [integral_const_mul, integral_pow_mul_cexp_neg_Ioi hξ]
    field_simp
  have hbound : ‖∫ t in Ioi (0 : ℝ), D t‖ ≤ (2 * J) ! / (J ! * (2 * w.re) ^ (2 * J + 1)) := by
    have hg := (integrableOn_pow_mul_exp_neg_real hb (2 * J)).div_const (J ! : ℝ)
    refine (norm_integral_le_of_norm_le hg ?_).trans (le_of_eq ?_)
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht ↦ ?_)
      rw [hD, norm_mul, norm_real, Real.norm_eq_abs, Complex.norm_exp]
      have h1 := abs_exp_neg_sub_expTr_le J (sq_nonneg t)
      rw [← pow_mul] at h1
      have h2 : (-(2 * w) * (t : ℂ)).re = -(2 * w.re) * t := by simp
      rw [h2]
      calc |Real.exp (-t ^ 2) - expTr J (t ^ 2)| * Real.exp (-(2 * w.re) * t)
          ≤ t ^ (2 * J) / J ! * Real.exp (-(2 * w.re) * t) :=
            mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
        _ = _ := by ring
    · rw [integral_div, integral_pow_mul_exp_neg_real hb]
      field_simp
  rw [erfcx, ← mul_sub, ← hDint, norm_mul]
  have h2 : ‖(2 : ℂ) / ((√π : ℝ) : ℂ)‖ = 2 / √π := by
    rw [norm_div, Complex.norm_ofNat, norm_real, Real.norm_of_nonneg hsp.le]
  rw [h2]
  exact mul_le_mul_of_nonneg_left hbound (by positivity)

/-! ### `erfcx` is entire -/

lemma hasDerivAt_integral_cexp_sq (w₀ : ℂ) :
    HasDerivAt (fun w : ℂ ↦ ∫ u in (0 : ℝ)..1, cexp (-w ^ 2 * (u : ℂ) ^ 2))
      (∫ u in (0 : ℝ)..1, -2 * w₀ * (u : ℂ) ^ 2 * cexp (-w₀ ^ 2 * (u : ℂ) ^ 2)) w₀ := by
  set R := ‖w₀‖ + 1
  have h := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (a := 0) (b := 1) (F := fun w u ↦ cexp (-w ^ 2 * (u : ℂ) ^ 2))
    (F' := fun w u ↦ -2 * w * (u : ℂ) ^ 2 * cexp (-w ^ 2 * (u : ℂ) ^ 2)) (x₀ := w₀)
    (s := Metric.ball w₀ 1) (bound := fun _ ↦ 2 * R * Real.exp (R ^ 2))
    (Metric.ball_mem_nhds w₀ one_pos)
    (Eventually.of_forall fun w ↦ (by fun_prop : Continuous fun u : ℝ ↦
      cexp (-w ^ 2 * (u : ℂ) ^ 2)).aestronglyMeasurable)
    ((by fun_prop : Continuous fun u : ℝ ↦ cexp (-w₀ ^ 2 * (u : ℂ) ^ 2)).intervalIntegrable _ _)
    ((by fun_prop : Continuous fun u : ℝ ↦
      -2 * w₀ * (u : ℂ) ^ 2 * cexp (-w₀ ^ 2 * (u : ℂ) ^ 2)).aestronglyMeasurable)
    (ae_of_all _ fun u hu w hw ↦ ?_) intervalIntegrable_const
    (ae_of_all _ fun u _ w _ ↦ ?_)
  · exact h.2
  · rw [uIoc_of_le zero_le_one] at hu
    have hwR : ‖w‖ ≤ R := by
      have := Metric.mem_ball.1 hw
      rw [dist_eq_norm] at this
      have := norm_le_norm_add_norm_sub' w w₀
      simp only [R]; linarith [norm_sub_rev w w₀]
    have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, norm_pow, norm_real,
      Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-w ^ 2 * (u : ℂ) ^ 2).re ≤ R ^ 2 := by
      have e : -w ^ 2 * (u : ℂ) ^ 2 = ((-u ^ 2 : ℝ) : ℂ) * w ^ 2 := by push_cast; ring
      rw [e, re_ofReal_mul]
      have h1 : |(w ^ 2).re| ≤ ‖w‖ ^ 2 := by
        rw [← norm_pow]; exact abs_re_le_norm _
      have h2 : ‖w‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwR 2
      have := abs_le.1 h1
      nlinarith [sq_nonneg u]
    have habs : |u| ^ 2 ≤ 1 := by rw [sq_abs]; exact hu2
    calc 2 * ‖w‖ * |u| ^ 2 * Real.exp (-w ^ 2 * (u : ℂ) ^ 2).re
        ≤ 2 * R * 1 * Real.exp (R ^ 2) := by
          gcongr
    _ = 2 * R * Real.exp (R ^ 2) := by ring
  · have h1 : HasDerivAt (fun w : ℂ ↦ -w ^ 2 * (u : ℂ) ^ 2) (-(2 * w) * (u : ℂ) ^ 2) w := by
      have := ((hasDerivAt_pow 2 w).neg).mul_const ((u : ℂ) ^ 2)
      convert this using 1; push_cast; ring
    convert h1.cexp using 1; ring

theorem differentiable_erfcx : Differentiable ℂ erfcx := by
  intro w₀
  have e : erfcx = fun w ↦ cexp (w ^ 2) *
      (1 - 2 / ((√π : ℝ) : ℂ) * (w * ∫ u in (0 : ℝ)..1, cexp (-w ^ 2 * (u : ℂ) ^ 2))) :=
    funext erfcx_eq
  rw [e]
  have hI := (hasDerivAt_integral_cexp_sq w₀).differentiableAt
  fun_prop

end QSeries.Analytic
