module

public import QSeries.Analytic.PeriodRationalExpansions
public import QSeries.Analytic.TaylorCoeffZero
public import QSeries.Analytic.TaylorBall
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Tactic

/-!
# Asymptotic expansions with a prescribed formal power series

`HasSerExp f l x₀ S`: `f(z) = Σ_{m<n} [S]_m (z − x₀)^m + O(|z − x₀|ⁿ)` along `l` for every `n`.

* `HasSerExp.mul`: products (the Cauchy product of the series);
* `hasSerExp_of_differentiable`: entire functions, with their Taylor series;
* `HasSerExp.comp_neg`: `f(−w)` at `−x₀`, with `rescale (−1) S`;
* `HasSerExp.of_ray`: an expansion to all orders inside a cone (`HasPolyExp`) whose restriction to
  the vertical ray `x₀ + is`, `s → 0+`, has the series `S`, has the series `S` in the cone
  (uniqueness of asymptotic expansions along a ray);
* `taylorSer_comp_neg`: the Taylor series of `f(−w)`.
-/

@[expose] public section

open Complex Set Filter Topology Polynomial

noncomputable section

namespace QSeries.Analytic

/-- `f(z) = (trunc n S)(z − x₀) + O(|z − x₀|ⁿ)` along `l` for every `n`. -/
def HasSerExp (f : ℂ → ℂ) (l : Filter ℂ) (x₀ : ℂ) (S : PowerSeries ℂ) : Prop :=
  ∀ n : ℕ, ∃ M : ℝ, ∀ᶠ z in l, ‖f z - (PowerSeries.trunc n S).eval (z - x₀)‖ ≤ M * ‖z - x₀‖ ^ n

lemma eval_trunc (n : ℕ) (S : PowerSeries ℂ) (w : ℂ) :
    (PowerSeries.trunc n S).eval w = ∑ m ∈ Finset.range n, PowerSeries.coeff m S * w ^ m := by
  rw [PowerSeries.trunc_apply, eval_finsetSum, Finset.range_eq_Ico]
  simp only [eval_monomial]

/-- A polynomial without coefficients below degree `n` is `O(|w|ⁿ)` on `|w| ≤ 1`. -/
lemma poly_bound_of_coeff {D : ℂ[X]} {n : ℕ} (hD : ∀ m < n, D.coeff m = 0) :
    ∃ B : ℝ, ∀ w : ℂ, ‖w‖ ≤ 1 → ‖D.eval w‖ ≤ B * ‖w‖ ^ n := by
  obtain ⟨R, hR⟩ := X_pow_dvd_iff.2 hD
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (R.continuous (R := ℂ)).continuousOn
  refine ⟨B, fun w hw ↦ ?_⟩
  rw [hR, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hB w (by simpa using hw)) (by positivity)

/-- A polynomial bounded by `C·sⁿ` on the ray `w = is`, `s → 0+`, has no coefficients below
degree `n`. -/
lemma poly_coeff_zero_of_ray {D : ℂ[X]} {n : ℕ} {C : ℝ}
    (h : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ‖D.eval ((s : ℂ) * I)‖ ≤ C * s ^ n) :
    ∀ m < n, D.coeff m = 0 := by
  by_contra hc
  push Not at hc
  classical
  let m₀ := Nat.find hc
  have hm₀ : m₀ < n ∧ D.coeff m₀ ≠ 0 := Nat.find_spec hc
  have hlow : ∀ m < m₀, D.coeff m = 0 := fun m hm ↦ by
    by_contra h'
    exact Nat.find_min hc hm ⟨hm.trans hm₀.1, h'⟩
  obtain ⟨R, hR⟩ := X_pow_dvd_iff.2 hlow
  have hR0 : R.eval 0 ≠ 0 := by
    have : D.coeff m₀ = R.coeff 0 := by rw [hR, coeff_X_pow_mul']; simp
    rw [← coeff_zero_eq_eval_zero, ← this]; exact hm₀.2
  set c := ‖R.eval 0‖
  have hc0 : 0 < c := norm_pos_iff.2 hR0
  have hcont : Tendsto (fun s : ℝ ↦ R.eval ((s : ℂ) * I)) (𝓝[>] 0) (𝓝 (R.eval 0)) := by
    have : Continuous fun s : ℝ ↦ R.eval ((s : ℂ) * I) := by fun_prop
    have h0 := this.tendsto 0
    simp only [ofReal_zero, zero_mul] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h1 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), c / 2 < ‖R.eval ((s : ℂ) * I)‖ :=
    (hcont.norm).eventually (lt_mem_nhds (by linarith))
  have hpow : Tendsto (fun s : ℝ ↦ |C| * s ^ (n - m₀)) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun s : ℝ ↦ |C| * s ^ (n - m₀) := by fun_prop
    have h0 := this.tendsto 0
    rw [zero_pow (by omega), mul_zero] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  have h2 : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), |C| * s ^ (n - m₀) < c / 2 :=
    hpow.eventually (gt_mem_nhds (by linarith))
  obtain ⟨s, hs, hs1, hs2, hs3⟩ := (h.and (h1.and (h2.and self_mem_nhdsWithin))).exists
  rw [hR, eval_mul, eval_pow, eval_X, norm_mul, norm_pow, norm_mul, norm_real, norm_I, mul_one,
    Real.norm_eq_abs, abs_of_pos hs3] at hs
  have hsplit : s ^ n = s ^ m₀ * s ^ (n - m₀) := by rw [← pow_add]; congr 1; omega
  have hsm : 0 < s ^ m₀ := pow_pos hs3 _
  have : ‖R.eval ((s : ℂ) * I)‖ ≤ |C| * s ^ (n - m₀) := by
    have h' : s ^ m₀ * ‖R.eval ((s : ℂ) * I)‖ ≤ s ^ m₀ * (|C| * s ^ (n - m₀)) := by
      calc s ^ m₀ * ‖R.eval ((s : ℂ) * I)‖ ≤ C * s ^ n := hs
        _ ≤ |C| * s ^ n := by gcongr; exact le_abs_self C
        _ = _ := by rw [hsplit]; ring
    exact le_of_mul_le_mul_left h' hsm
  linarith

namespace HasSerExp

variable {f g : ℂ → ℂ} {l l' : Filter ℂ} {x₀ : ℂ} {S T : PowerSeries ℂ}

lemma mono (h : HasSerExp f l x₀ S) (hl : l' ≤ l) : HasSerExp f l' x₀ S := fun n ↦ by
  obtain ⟨M, hM⟩ := h n; exact ⟨M, hM.filter_mono hl⟩

lemma congr' (h : HasSerExp f l x₀ S) (he : ∀ᶠ z in l, f z = g z) : HasSerExp g l x₀ S :=
  fun n ↦ by
    obtain ⟨M, hM⟩ := h n
    exact ⟨M, by filter_upwards [hM, he] with z h1 h2; rwa [← h2]⟩

lemma near (hl : l ≤ 𝓝 x₀) : ∀ᶠ z in l, ‖z - x₀‖ ≤ 1 := by
  have : ∀ᶠ z in 𝓝 x₀, ‖z - x₀‖ ≤ 1 := by
    filter_upwards [Metric.closedBall_mem_nhds x₀ one_pos] with z hz
    simpa [dist_eq_norm] using hz
  exact hl this

/-- **Sums.** -/
lemma add (hf : HasSerExp f l x₀ S) (hg : HasSerExp g l x₀ T) :
    HasSerExp (fun z ↦ f z + g z) l x₀ (S + T) := fun n ↦ by
  obtain ⟨M₁, h₁⟩ := hf n
  obtain ⟨M₂, h₂⟩ := hg n
  refine ⟨M₁ + M₂, ?_⟩
  filter_upwards [h₁, h₂] with z hz1 hz2
  rw [map_add, eval_add]
  calc ‖f z + g z - ((PowerSeries.trunc n S).eval (z - x₀) +
        (PowerSeries.trunc n T).eval (z - x₀))‖
      = ‖(f z - (PowerSeries.trunc n S).eval (z - x₀)) +
          (g z - (PowerSeries.trunc n T).eval (z - x₀))‖ := by ring_nf
    _ ≤ _ := (norm_add_le _ _).trans (by linarith)

lemma neg (hf : HasSerExp f l x₀ S) : HasSerExp (fun z ↦ -f z) l x₀ (-S) := fun n ↦ by
  obtain ⟨M, h⟩ := hf n
  refine ⟨M, ?_⟩
  filter_upwards [h] with z hz
  rw [map_neg, eval_neg, ← norm_neg]
  convert hz using 2; ring

/-- **Products**: the Cauchy product of the series. -/
lemma mul (hl : l ≤ 𝓝 x₀) (hf : HasSerExp f l x₀ S) (hg : HasSerExp g l x₀ T) :
    HasSerExp (fun z ↦ f z * g z) l x₀ (S * T) := fun n ↦ by
  obtain ⟨M₁, h₁⟩ := hf n
  obtain ⟨M₂, h₂⟩ := hg n
  set P := PowerSeries.trunc n S
  set Q := PowerSeries.trunc n T
  set D := P * Q - PowerSeries.trunc n (S * T)
  have hD : ∀ m < n, D.coeff m = 0 := fun m hm ↦ by
    have e := congrArg (fun p : ℂ[X] ↦ p.coeff m) (PowerSeries.trunc_trunc_mul_trunc (n := n) S T)
    simp only [PowerSeries.coeff_trunc, hm, ↓reduceIte] at e
    simp only [D, coeff_sub, PowerSeries.coeff_trunc, hm, ↓reduceIte]
    rw [← e, ← Polynomial.coe_mul, Polynomial.coeff_coe, sub_self]
  obtain ⟨B, hB⟩ := poly_bound_of_coeff hD
  obtain ⟨BP, hBP⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (P.continuous (R := ℂ)).continuousOn
  obtain ⟨BQ, hBQ⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    (Q.continuous (R := ℂ)).continuousOn
  refine ⟨B + |BP| * |M₂| + |M₁| * (|BQ| + |M₂|), ?_⟩
  filter_upwards [h₁, h₂, near hl] with z hz1 hz2 hz
  set w := z - x₀
  have hw : w ∈ Metric.closedBall (0 : ℂ) 1 := by simpa using hz
  have hwn : ‖w‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg _) hz
  have hwn0 : 0 ≤ ‖w‖ ^ n := by positivity
  have hP := hBP w hw
  have hQ := hBQ w hw
  have hDw := hB w hz
  have hg' : ‖g z‖ ≤ |BQ| + |M₂| := by
    have : ‖g z‖ ≤ ‖Q.eval w‖ + ‖g z - Q.eval w‖ := by
      have := norm_add_le (Q.eval w) (g z - Q.eval w); simpa using this
    have h3 : M₂ * ‖w‖ ^ n ≤ |M₂| := by
      calc M₂ * ‖w‖ ^ n ≤ |M₂| * ‖w‖ ^ n := by gcongr; exact le_abs_self _
        _ ≤ |M₂| * 1 := by gcongr
        _ = |M₂| := mul_one _
    linarith [le_abs_self BQ]
  have e : f z * g z - (PowerSeries.trunc n (S * T)).eval w =
      D.eval w + P.eval w * (g z - Q.eval w) + (f z - P.eval w) * g z := by
    simp only [D, eval_sub, eval_mul]; ring
  rw [e]
  refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
  rw [norm_mul, norm_mul]
  have t1 : ‖P.eval w‖ * ‖g z - Q.eval w‖ ≤ |BP| * (|M₂| * ‖w‖ ^ n) :=
    mul_le_mul (hP.trans (le_abs_self _)) (hz2.trans (by gcongr; exact le_abs_self _))
      (norm_nonneg _) (abs_nonneg _)
  have t2 : ‖f z - P.eval w‖ * ‖g z‖ ≤ (|M₁| * ‖w‖ ^ n) * (|BQ| + |M₂|) :=
    mul_le_mul (hz1.trans (by gcongr; exact le_abs_self _)) hg' (norm_nonneg _) (by positivity)
  nlinarith

/-- **Composition with `w ↦ −w`.** -/
lemma comp_neg (hf : HasSerExp f l x₀ S) {l' : Filter ℂ} (ht : Tendsto (fun w ↦ -w) l' l) :
    HasSerExp (fun w ↦ f (-w)) l' (-x₀) (PowerSeries.rescale (-1) S) := fun n ↦ by
  obtain ⟨M, hM⟩ := hf n
  refine ⟨M, ?_⟩
  filter_upwards [ht.eventually hM] with w hw
  have e : (PowerSeries.trunc n (PowerSeries.rescale (-1) S)).eval (w - -x₀) =
      (PowerSeries.trunc n S).eval (-w - x₀) := by
    rw [eval_trunc, eval_trunc]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [PowerSeries.coeff_rescale, show -w - x₀ = -1 * (w - -x₀) by ring, mul_pow]; ring
  rw [e, show w - -x₀ = -(-w - x₀) by ring, norm_neg]
  exact hw

/-- **Uniqueness along the vertical ray**: an expansion to all orders along `l` whose restriction to
the ray `x₀ + is`, `s → 0+`, has the series `S`, has the series `S` along `l`. -/
lemma of_ray (hl : l ≤ 𝓝 x₀) (hp : HasPolyExp f l x₀)
    (hray : Tendsto (fun s : ℝ ↦ x₀ + s * I) (𝓝[>] 0) l)
    (hS : HasSerExp f (map (fun s : ℝ ↦ x₀ + s * I) (𝓝[>] 0)) x₀ S) : HasSerExp f l x₀ S :=
  fun n ↦ by
  obtain ⟨p, M, hM⟩ := hp n
  obtain ⟨M', hM'⟩ := hS n
  set D := p - PowerSeries.trunc n S
  have hray' := hray.eventually hM
  rw [Filter.eventually_map] at hM'
  have hDr : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ‖D.eval ((s : ℂ) * I)‖ ≤ (M + M') * s ^ n := by
    filter_upwards [hray', hM', self_mem_nhdsWithin] with s h1 h2 hs
    simp only [Set.mem_Ioi] at hs
    simp only [add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos hs] at h1 h2
    have e : D.eval ((s : ℂ) * I) = (f (x₀ + s * I) - (PowerSeries.trunc n S).eval (s * I)) -
        (f (x₀ + s * I) - p.eval (s * I)) := by simp only [D, eval_sub]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  obtain ⟨B, hB⟩ := poly_bound_of_coeff (poly_coeff_zero_of_ray hDr)
  refine ⟨M + B, ?_⟩
  filter_upwards [hM, near hl] with z h1 hz
  have e : f z - (PowerSeries.trunc n S).eval (z - x₀) = (f z - p.eval (z - x₀)) +
      D.eval (z - x₀) := by simp only [D, eval_sub]; ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  have := hB _ hz
  linarith

/-- **Uniqueness**: two series expansions along the vertical ray at `x₀` have the same series. -/
lemma unique_ray (hS : HasSerExp f (map (fun s : ℝ ↦ x₀ + s * I) (𝓝[>] 0)) x₀ S)
    (hT : HasSerExp f (map (fun s : ℝ ↦ x₀ + s * I) (𝓝[>] 0)) x₀ T) : S = T := by
  ext m
  obtain ⟨M, hM⟩ := hS (m + 1)
  obtain ⟨M', hM'⟩ := hT (m + 1)
  rw [Filter.eventually_map] at hM hM'
  set D := PowerSeries.trunc (m + 1) S - PowerSeries.trunc (m + 1) T
  have hDr : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ‖D.eval ((s : ℂ) * I)‖ ≤ (M + M') * s ^ (m + 1) := by
    filter_upwards [hM, hM', self_mem_nhdsWithin] with s h1 h2 hs
    simp only [Set.mem_Ioi] at hs
    simp only [add_sub_cancel_left, norm_mul, norm_real, norm_I, mul_one, Real.norm_eq_abs,
      abs_of_pos hs] at h1 h2
    have e : D.eval ((s : ℂ) * I) = (f (x₀ + s * I) - (PowerSeries.trunc (m + 1) T).eval (s * I)) -
        (f (x₀ + s * I) - (PowerSeries.trunc (m + 1) S).eval (s * I)) := by
      simp only [D, eval_sub]; ring
    rw [e]
    refine (norm_sub_le _ _).trans ?_
    linarith
  have h := poly_coeff_zero_of_ray hDr m (Nat.lt_succ_self m)
  simp only [D, coeff_sub, PowerSeries.coeff_trunc, Nat.lt_succ_self, ↓reduceIte] at h
  exact sub_eq_zero.1 h

end HasSerExp

/-- **Entire functions** have their Taylor series as expansion, along any `l ≤ 𝓝 x₀`. -/
theorem hasSerExp_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) {l : Filter ℂ}
    {x₀ : ℂ} (hl : l ≤ 𝓝 x₀) : HasSerExp f l x₀ (taylorSer fun w ↦ f (x₀ + w)) := fun n ↦ by
  set h := fun w ↦ f (x₀ + w)
  have hh : Differentiable ℂ h := hf.comp (differentiable_const _ |>.add differentiable_id)
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) 1).exists_bound_of_continuousOn
    hh.continuous.continuousOn
  refine ⟨2 * B, ?_⟩
  have hnear : ∀ᶠ z in l, ‖z - x₀‖ ≤ 1 / 2 := by
    have : ∀ᶠ z in 𝓝 x₀, ‖z - x₀‖ ≤ 1 / 2 := by
      filter_upwards [Metric.closedBall_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1 / 2)] with z hz
      simpa [dist_eq_norm] using hz
    exact hl this
  filter_upwards [hnear] with z hz
  have := norm_sub_taylor_le_of_sphere one_pos hh.differentiableOn hB n hz
  rw [div_one] at this
  rw [eval_trunc]
  simp only [h, add_sub_cancel] at this
  convert this using 3
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [coeff_taylorSer, taylorCoeff]

/-- The Taylor series of `w ↦ f(−w)` is `rescale (−1)` of that of `f`. -/
lemma taylorSer_comp_neg (f : ℂ → ℂ) :
    taylorSer (fun w ↦ f (-w)) = PowerSeries.rescale (-1) (taylorSer f) := by
  ext m
  rw [coeff_taylorSer, PowerSeries.coeff_rescale, coeff_taylorSer, taylorCoeff, taylorCoeff,
    iteratedDeriv_comp_neg, neg_zero, smul_eq_mul]
  ring

end QSeries.Analytic
