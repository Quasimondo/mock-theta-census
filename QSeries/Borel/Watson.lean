module

public import QSeries.Borel.Defs
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Complex.TaylorSeries
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Analytic.Uniqueness
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic

/-!
# Watson's lemma in Gevrey form

The converse half of the Nevanlinna–Sokal theorem: the Borel sum of a function `B` that is
analytic on the strip `S_ρ = borelStrip ρ` around `[0, ∞)` and of exponential type `1/R` there
has the Taylor coefficients of `B` at `0` as a Gevrey-1 asymptotic expansion on the disc
`C_{R'} = borelDisc R'` for every `0 < R' < R`.

Main results (with `C = K·e^{ρ/(2R)}`, `δ = 1/R' − 1/R`):

* `watson_taylor`: `B(ζ) = Σ B⁽ᵏ⁾(0) ζᵏ/k!` on the ball `|ζ| < ρ`;
* `watson_integrableOn`: `t ↦ e^{−t/z} B(t)` is integrable on `(0, ∞)` for `z ∈ C_R`;
* `watson_cauchy`: the Cauchy estimate `|B⁽ᵏ⁾(t)| ≤ k!·(2/ρ)ᵏ·C·e^{t/R}` for real `t ≥ 0`;
* `watson_remainder`: for `z ∈ C_R` and every `N`,
  `borelSum 0 B z − Σ_{k<N} B⁽ᵏ⁾(0) zᵏ = z^N·(B⁽ᴺ⁾(0) + ∫₀^∞ e^{−t/z} B⁽ᴺ⁺¹⁾(t) dt)`
  (repeated integration by parts);
* `watson_gevrey_explicit`: for `z ∈ C_{R'}` and every `N`,
  `|borelSum 0 B z − Σ_{k<N} B⁽ᵏ⁾(0) zᵏ| ≤ A·(4/ρ)^N·N!·|z|^N` with
  `A = C·(1 + 2/(ρδ))`; `watson_gevrey` is the same with `∃ A`;
* `watson_coeff_eq`, `watson_gevrey_coeff`: if `B(ζ) = Σ c_k ζᵏ/k!` near `0` then
  `c_k = B⁽ᵏ⁾(0)`, and the same bound holds with the `c_k`;
* `watson_gevrey_rotated`: the version in direction `θ`, for `B` analytic on `e^{iθ}·S_ρ` with
  `|B(e^{iθ}ζ)| ≤ K e^{|ζ|/R}` there and `z e^{−iθ} ∈ C_{R'}`, bounding
  `borelSum θ B z − Σ_{k<N} B⁽ᵏ⁾(0) zᵏ`.
-/

@[expose] public section

open Complex Set MeasureTheory Filter Topology Metric

noncomputable section

namespace QSeries.Borel

/-! ### Geometry of the strip and analyticity -/

lemma watson_ofReal_mem_strip {ρ t : ℝ} (hρ : 0 < ρ) (ht : 0 ≤ t) :
    (t : ℂ) ∈ borelStrip ρ :=
  ⟨t, ht, by simpa using hρ⟩

lemma watson_closedBall_subset_strip {ρ t r : ℝ} (ht : 0 ≤ t) (hr : r < ρ) :
    closedBall (t : ℂ) r ⊆ borelStrip ρ := fun ζ hζ =>
  ⟨t, ht, lt_of_le_of_lt (by simpa [dist_eq_norm] using hζ) hr⟩

lemma watson_ball_subset_strip (ρ : ℝ) : ball (0 : ℂ) ρ ⊆ borelStrip ρ := fun ζ hζ =>
  ⟨0, le_rfl, by simpa using hζ⟩

lemma watson_hasDerivAt_iteratedDeriv {B : ℂ → ℂ} {V : Set ℂ} (hV : IsOpen V)
    (hB : DifferentiableOn ℂ B V) (k : ℕ) {ζ : ℂ} (hζ : ζ ∈ V) :
    HasDerivAt (iteratedDeriv k B) (iteratedDeriv (k + 1) B ζ) ζ := by
  have h := ((hB.analyticOnNhd hV).iterated_deriv k ζ hζ).differentiableAt.hasDerivAt
  rw [← iteratedDeriv_eq_iterate] at h
  rw [iteratedDeriv_succ]
  exact h

lemma watson_hasDerivAt_real {B : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : DifferentiableOn ℂ B (borelStrip ρ)) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun t : ℝ => iteratedDeriv k B (t : ℂ)) (iteratedDeriv (k + 1) B t) t :=
  (watson_hasDerivAt_iteratedDeriv (isOpen_borelStrip ρ) hB k
    (watson_ofReal_mem_strip hρ ht)).comp_ofReal

lemma watson_continuousOn_real {B : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : DifferentiableOn ℂ B (borelStrip ρ)) (k : ℕ) :
    ContinuousOn (fun t : ℝ => iteratedDeriv k B (t : ℂ)) (Ici 0) := fun _ ht =>
  (watson_hasDerivAt_real hρ hB k ht).continuousAt.continuousWithinAt

/-- **Taylor expansion** of `B` at `0` on the ball of radius `ρ`. -/
theorem watson_taylor {B : ℂ → ℂ} {ρ : ℝ} (hB : DifferentiableOn ℂ B (borelStrip ρ)) :
    ∀ ζ ∈ ball (0 : ℂ) ρ,
      HasSum (fun k => iteratedDeriv k B 0 * ζ ^ k / k.factorial) (B ζ) := by
  intro ζ hζ
  have hρ : 0 < ρ := pos_of_mem_ball hζ
  have hball : ball (0 : ℂ) (ρ.toNNReal : ℝ) = ball 0 ρ := by
    rw [Real.coe_toNNReal _ hρ.le]
  have h := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := ρ.toNNReal)
    (hball ▸ hB.mono (watson_ball_subset_strip ρ)) (hball ▸ hζ)
  convert h using 1
  funext n
  simp only [sub_zero, smul_eq_mul]
  ring

/-! ### The Cauchy estimate on the half-line -/

lemma watson_K_nonneg {B : ℂ → ℂ} {ρ K R : ℝ} (hρ : 0 < ρ)
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) : 0 ≤ K := by
  have h := hK 0 (by simpa using watson_ofReal_mem_strip hρ le_rfl)
  simp only [norm_zero, zero_div, Real.exp_zero, mul_one] at h
  exact (norm_nonneg _).trans h

/-- **Cauchy estimate**: `|B⁽ᵏ⁾(t)| ≤ k!·(2/ρ)ᵏ·K e^{ρ/(2R)}·e^{t/R}` for real `t ≥ 0`. -/
theorem watson_cauchy {B : ℂ → ℂ} {ρ K R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) (k : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖iteratedDeriv k B (t : ℂ)‖ ≤
      k.factorial * (2 / ρ) ^ k * (K * Real.exp (ρ / (2 * R))) * Real.exp (t / R) := by
  have hr : 0 < ρ / 2 := by positivity
  have hsub := watson_closedBall_subset_strip (ρ := ρ) ht (by linarith : ρ / 2 < ρ)
  have hd : DiffContOnCl ℂ B (ball (t : ℂ) (ρ / 2)) :=
    (hB.mono (by rw [closure_ball _ hr.ne']; exact hsub)).diffContOnCl
  have hK0 := watson_K_nonneg hρ hK
  have hC : ∀ ζ ∈ sphere (t : ℂ) (ρ / 2),
      ‖B ζ‖ ≤ K * Real.exp (ρ / (2 * R)) * Real.exp (t / R) := by
    intro ζ hζ
    have hn : ‖ζ‖ ≤ t + ρ / 2 := by
      have h1 : ‖ζ - t‖ = ρ / 2 := by simpa [dist_eq_norm] using hζ
      have h2 := norm_le_norm_add_norm_sub' ζ (t : ℂ)
      rw [Complex.norm_real, Real.norm_of_nonneg ht] at h2
      linarith
    refine (hK ζ (hsub (sphere_subset_closedBall hζ))).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    gcongr
    rw [div_add_div _ _ (by positivity) hR.ne']
    rw [div_le_div_iff₀ hR (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 2 * R * R)]
  refine (Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hr hd hC).trans_eq ?_
  simp only [div_pow]
  field_simp

/-! ### Laplace transforms of functions of exponential type -/

lemma watson_norm_integrand_le {g : ℝ → ℂ} {s : ℂ} {M c : ℝ}
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ M * Real.exp (c * t)) {t : ℝ} (ht : 0 ≤ t) :
    ‖cexp (-(s * t)) * g t‖ ≤ M * Real.exp (-(s.re - c) * t) := by
  rw [norm_mul, Complex.norm_exp]
  have h : (-(s * (t : ℂ))).re = -(s.re * t) := by simp
  rw [h]
  calc Real.exp (-(s.re * t)) * ‖g t‖ ≤ Real.exp (-(s.re * t)) * (M * Real.exp (c * t)) := by
        gcongr; exact hg t ht
    _ = M * Real.exp (-(s.re - c) * t) := by
        rw [mul_left_comm, ← Real.exp_add]; ring_nf

lemma watson_integrableOn_laplace {g : ℝ → ℂ} {s : ℂ} {M c : ℝ} (hcs : c < s.re)
    (hgc : ContinuousOn g (Ici 0)) (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ M * Real.exp (c * t)) :
    IntegrableOn (fun t : ℝ => cexp (-(s * t)) * g t) (Ioi 0) := by
  have hb : 0 < s.re - c := by linarith
  refine Integrable.mono' ((exp_neg_integrableOn_Ioi 0 hb).const_mul M) ?_ ?_
  · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    exact (by fun_prop : Continuous fun t : ℝ => cexp (-(s * t))).continuousOn.mul
      (hgc.mono Ioi_subset_Ici_self)
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht => ?_)
    exact watson_norm_integrand_le hg (le_of_lt ht)

lemma watson_norm_laplace_le {g : ℝ → ℂ} {s : ℂ} {M c : ℝ} (hcs : c < s.re)
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ M * Real.exp (c * t)) :
    ‖laplace g s‖ ≤ M / (s.re - c) := by
  have hb : 0 < s.re - c := by linarith
  have h := norm_integral_le_of_norm_le ((exp_neg_integrableOn_Ioi 0 hb).const_mul M)
    ((ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t (ht : t ∈ Ioi 0) =>
      watson_norm_integrand_le (s := s) hg (le_of_lt ht)))
  refine h.trans_eq ?_
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -(s.re - c) < 0) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

lemma watson_tendsto_atTop {g : ℝ → ℂ} {s : ℂ} {M c : ℝ} (hcs : c < s.re)
    (hg : ∀ t, 0 ≤ t → ‖g t‖ ≤ M * Real.exp (c * t)) :
    Tendsto (fun t : ℝ => cexp (-(s * t)) * g t) atTop (𝓝 0) := by
  have hb : 0 < s.re - c := by linarith
  have h0 : Tendsto (fun t : ℝ => M * Real.exp (-(s.re - c) * t)) atTop (𝓝 0) := by
    have := (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (by linarith : -(s.re - c) < 0))).const_mul M
    simpa [Function.comp_def] using this
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact watson_norm_integrand_le hg ht

/-! ### Integration by parts -/

lemma watson_hasDerivAt_exp (s : ℂ) (t : ℝ) :
    HasDerivAt (fun t : ℝ => cexp (-(s * t))) (-s * cexp (-(s * t))) t := by
  have h1 : HasDerivAt (fun y : ℂ => cexp (-(s * y))) (cexp (-(s * t)) * (-(s * 1))) t :=
    ((hasDerivAt_id (t : ℂ)).const_mul s).neg.cexp
  have h2 := h1.comp_ofReal
  simpa [mul_comm] using h2

/-- The bound `|B⁽ᵏ⁾(t)| ≤ M_k e^{t/R}` in the form used for Laplace transforms. -/
lemma watson_bound_real {B : ℂ → ℂ} {ρ K R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) (k : ℕ) :
    ∀ t : ℝ, 0 ≤ t → ‖iteratedDeriv k B (t : ℂ)‖ ≤
      k.factorial * (2 / ρ) ^ k * (K * Real.exp (ρ / (2 * R))) * Real.exp (1 / R * t) := by
  intro t ht
  rw [one_div_mul_eq_div]
  exact watson_cauchy hρ hR hB hK k ht

/-- **Integration by parts**: `L(B⁽ᵏ⁺¹⁾)(s) = s·L(B⁽ᵏ⁾)(s) − B⁽ᵏ⁾(0)` for `Re s > 1/R`. -/
theorem watson_ibp {B : ℂ → ℂ} {ρ K R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) {s : ℂ} (hs : 1 / R < s.re)
    (k : ℕ) :
    laplace (fun t : ℝ => iteratedDeriv (k + 1) B (t : ℂ)) s =
      s * laplace (fun t : ℝ => iteratedDeriv k B (t : ℂ)) s - iteratedDeriv k B 0 := by
  have hb0 := watson_bound_real hρ hR hB hK k
  have hb1 := watson_bound_real hρ hR hB hK (k + 1)
  have hc0 := watson_continuousOn_real hρ hB k
  have hc1 := watson_continuousOn_real hρ hB (k + 1)
  have hu : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => cexp (-(s * t)))
      (-s * cexp (-(s * x))) x := fun x _ => watson_hasDerivAt_exp s x
  have hv : ∀ x ∈ Ioi (0 : ℝ), HasDerivAt (fun t : ℝ => iteratedDeriv k B (t : ℂ))
      (iteratedDeriv (k + 1) B x) x := fun x hx => watson_hasDerivAt_real hρ hB k (le_of_lt hx)
  have huv : IntegrableOn ((fun t : ℝ => cexp (-(s * t))) *
      fun t : ℝ => iteratedDeriv (k + 1) B (t : ℂ)) (Ioi 0) :=
    watson_integrableOn_laplace hs hc1 hb1
  have hI0 := watson_integrableOn_laplace hs hc0 hb0
  have hu'v : IntegrableOn ((fun t : ℝ => -s * cexp (-(s * t))) *
      fun t : ℝ => iteratedDeriv k B (t : ℂ)) (Ioi 0) := by
    have : IntegrableOn (fun t : ℝ => -s * (cexp (-(s * t)) * iteratedDeriv k B (t : ℂ)))
        (Ioi 0) := hI0.const_mul (-s)
    refine this.congr_fun (fun t _ => ?_) measurableSet_Ioi
    simp only [Pi.mul_apply]; ring
  have hcont : ContinuousAt (fun t : ℝ => cexp (-(s * t)) * iteratedDeriv k B (t : ℂ)) 0 :=
    ((by fun_prop : Continuous fun t : ℝ => cexp (-(s * t))).continuousAt).mul
      (watson_hasDerivAt_real hρ hB k le_rfl).continuousAt
  have hzero : Tendsto ((fun t : ℝ => cexp (-(s * t))) *
      fun t : ℝ => iteratedDeriv k B (t : ℂ)) (𝓝[>] 0) (𝓝 (iteratedDeriv k B 0)) := by
    have := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [ofReal_zero, mul_zero, neg_zero, Complex.exp_zero, one_mul] at this
    exact this
  have hinf : Tendsto ((fun t : ℝ => cexp (-(s * t))) *
      fun t : ℝ => iteratedDeriv k B (t : ℂ)) atTop (𝓝 0) :=
    watson_tendsto_atTop hs hb0
  have h := integral_Ioi_mul_deriv_eq_deriv_mul hu hv huv hu'v hzero hinf
  have h2 : ∫ x in Ioi (0 : ℝ), -s * cexp (-(s * x)) * iteratedDeriv k B (x : ℂ) =
      -s * laplace (fun t : ℝ => iteratedDeriv k B (t : ℂ)) s := by
    rw [laplace, ← integral_const_mul]
    congr 1; funext x; ring
  rw [h2] at h
  rw [laplace, h]
  ring

/-! ### The remainder formula -/

lemma watson_borelSum_zero (B : ℂ → ℂ) (z : ℂ) :
    borelSum 0 B z = z⁻¹ * laplace (fun t : ℝ => iteratedDeriv 0 B (t : ℂ)) z⁻¹ := by
  simp only [borelSum, laplaceRay_zero, laplace, iteratedDeriv_zero, div_eq_inv_mul]

/-- **Remainder formula**: for `z ∈ C_R`,
`borelSum 0 B z − Σ_{k<N} B⁽ᵏ⁾(0) zᵏ = z^N·(B⁽ᴺ⁾(0) + L(B⁽ᴺ⁺¹⁾)(1/z))`. -/
theorem watson_remainder {B : ℂ → ℂ} {ρ K R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) {z : ℂ} (hz : z ∈ borelDisc R)
    (N : ℕ) :
    borelSum 0 B z - ∑ k ∈ Finset.range N, iteratedDeriv k B 0 * z ^ k =
      z ^ N * (iteratedDeriv N B 0 +
        laplace (fun t : ℝ => iteratedDeriv (N + 1) B (t : ℂ)) z⁻¹) := by
  have hs : 1 / R < (z⁻¹).re := hz
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp only [inv_zero, zero_re] at hs
    exact absurd hs (not_lt.mpr (by positivity))
  set F : ℕ → ℂ := fun k => z⁻¹ * laplace (fun t : ℝ => iteratedDeriv k B (t : ℂ)) z⁻¹
    with hF_def
  have hF : ∀ k, F k = iteratedDeriv k B 0 +
      laplace (fun t : ℝ => iteratedDeriv (k + 1) B (t : ℂ)) z⁻¹ := by
    intro k
    rw [watson_ibp hρ hR hB hK hs k]
    simp only [hF_def]; ring
  have hL : ∀ k, laplace (fun t : ℝ => iteratedDeriv (k + 1) B (t : ℂ)) z⁻¹ = z * F (k + 1) := by
    intro k
    simp only [hF_def]
    rw [mul_inv_cancel_left₀ hz0]
  have hind : ∀ n, F 0 = ∑ k ∈ Finset.range n, iteratedDeriv k B 0 * z ^ k + z ^ n * F n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih, Finset.sum_range_succ, hF n, hL n]
      ring
  rw [watson_borelSum_zero]
  change F 0 - _ = _
  rw [hind N, ← hF N]
  ring

/-! ### Integrability of the Borel integrand -/

/-- For `z ∈ C_R`, the Borel integrand `t ↦ e^{−t/z} B(t)` is integrable on `(0, ∞)`. -/
theorem watson_integrableOn {B : ℂ → ℂ} {ρ K R : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) {z : ℂ} (hz : z ∈ borelDisc R) :
    IntegrableOn (fun t : ℝ => cexp (-(t / z)) * B t) (Ioi 0) := by
  have h := watson_integrableOn_laplace (s := z⁻¹) hz (watson_continuousOn_real hρ hB 0)
    (watson_bound_real hρ hR hB hK 0)
  simpa only [iteratedDeriv_zero, div_eq_inv_mul] using h

/-! ### Watson's lemma -/

lemma watson_final_ineq {X a p n1 : ℝ} (hX : 0 ≤ X) (ha : 0 ≤ a) (hp : 1 ≤ p)
    (hn : n1 ≤ p) {u v : ℝ} (hu : u ≤ X) (hv : v ≤ X * n1 * a) :
    u + v ≤ X * p * (1 + a) := by
  have h1 : X ≤ X * p := le_mul_of_one_le_right hX hp
  have h2 : X * n1 * a ≤ X * p * a := by
    apply mul_le_mul_of_nonneg_right _ ha
    exact mul_le_mul_of_nonneg_left hn hX
  nlinarith

/-- **Watson's lemma, Gevrey form, explicit constant.** For `0 < R' < R`, `B` analytic on the
strip `S_ρ` with `|B(ζ)| ≤ K e^{|ζ|/R}` there, and `z ∈ C_{R'}`:
`|borelSum 0 B z − Σ_{k<N} B⁽ᵏ⁾(0) zᵏ| ≤ A·(4/ρ)^N·N!·|z|^N`,
`A = K e^{ρ/(2R)}·(1 + 2/(ρ(1/R' − 1/R)))`. -/
theorem watson_gevrey_explicit {B : ℂ → ℂ} {ρ K R R' : ℝ} (hρ : 0 < ρ) (hR' : 0 < R')
    (hRR : R' < R) (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) :
    ∀ N : ℕ, ∀ z ∈ borelDisc R',
      ‖borelSum 0 B z - ∑ k ∈ Finset.range N, iteratedDeriv k B 0 * z ^ k‖ ≤
        K * Real.exp (ρ / (2 * R)) * (1 + 2 / (ρ * (1 / R' - 1 / R))) *
          (4 / ρ) ^ N * N.factorial * ‖z‖ ^ N := by
  intro N z hz
  have hR : 0 < R := hR'.trans hRR
  have hδ : 0 < 1 / R' - 1 / R := sub_pos.mpr (one_div_lt_one_div_of_lt hR' hRR)
  have hzR : z ∈ borelDisc R := by
    have : 1 / R' < (z⁻¹).re := hz
    change 1 / R < (z⁻¹).re
    linarith
  have hsδ : 1 / R' - 1 / R ≤ (z⁻¹).re - 1 / R := by
    have : 1 / R' < (z⁻¹).re := hz
    linarith
  have hK0 := watson_K_nonneg hρ hK
  set C := K * Real.exp (ρ / (2 * R)) with hC
  have hC0 : 0 ≤ C := by positivity
  set δ := 1 / R' - 1 / R with hδ_def
  rw [watson_remainder hρ hR hB hK hzR N, norm_mul, norm_pow]
  -- the two pieces of the remainder
  have hg : ‖iteratedDeriv N B 0‖ ≤ N.factorial * (2 / ρ) ^ N * C := by
    have := watson_cauchy hρ hR hB hK N (le_refl 0)
    simpa using this
  have hLb : ‖laplace (fun t : ℝ => iteratedDeriv (N + 1) B (t : ℂ)) z⁻¹‖ ≤
      (N + 1).factorial * (2 / ρ) ^ (N + 1) * C / δ := by
    refine (watson_norm_laplace_le hzR (watson_bound_real hρ hR hB hK (N + 1))).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) hδ hsδ
  have hX : 0 ≤ (N.factorial : ℝ) * (2 / ρ) ^ N * C := by positivity
  have hp : (1 : ℝ) ≤ 2 ^ N := one_le_pow₀ (by norm_num)
  have hn : (N : ℝ) + 1 ≤ 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self
  have hLb' : ‖laplace (fun t : ℝ => iteratedDeriv (N + 1) B (t : ℂ)) z⁻¹‖ ≤
      N.factorial * (2 / ρ) ^ N * C * ((N : ℝ) + 1) * (2 / ρ / δ) := by
    refine hLb.trans_eq ?_
    rw [Nat.factorial_succ, pow_succ]
    push_cast
    field_simp
  have hsum : ‖iteratedDeriv N B 0 +
      laplace (fun t : ℝ => iteratedDeriv (N + 1) B (t : ℂ)) z⁻¹‖ ≤
      N.factorial * (2 / ρ) ^ N * C * 2 ^ N * (1 + 2 / ρ / δ) :=
    (norm_add_le _ _).trans (watson_final_ineq hX (by positivity) hp hn hg hLb')
  calc ‖z‖ ^ N * ‖iteratedDeriv N B 0 +
        laplace (fun t : ℝ => iteratedDeriv (N + 1) B (t : ℂ)) z⁻¹‖
      ≤ ‖z‖ ^ N * (N.factorial * (2 / ρ) ^ N * C * 2 ^ N * (1 + 2 / ρ / δ)) := by gcongr
    _ = C * (1 + 2 / (ρ * δ)) * (4 / ρ) ^ N * N.factorial * ‖z‖ ^ N := by
      rw [show (4 : ℝ) / ρ = 2 * (2 / ρ) by ring, mul_pow, div_div]
      ring

/-- **Watson's lemma, Gevrey form** (the converse half of the Nevanlinna–Sokal theorem). -/
theorem watson_gevrey {B : ℂ → ℂ} {ρ K R R' : ℝ} (hρ : 0 < ρ) (hR' : 0 < R') (hRR : R' < R)
    (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) :
    ∃ A : ℝ, ∀ N : ℕ, ∀ z ∈ borelDisc R',
      ‖borelSum 0 B z - ∑ k ∈ Finset.range N, iteratedDeriv k B 0 * z ^ k‖ ≤
        A * (4 / ρ) ^ N * N.factorial * ‖z‖ ^ N :=
  ⟨_, watson_gevrey_explicit hρ hR' hRR hB hK⟩

/-! ### Given Borel coefficients -/

/-- If `B(ζ) = Σ c_k ζᵏ/k!` near `0`, then `c_k = B⁽ᵏ⁾(0)`. -/
theorem watson_coeff_eq {B : ℂ → ℂ} {ρ : ℝ} (hρ : 0 < ρ)
    (hB : DifferentiableOn ℂ B (borelStrip ρ)) {c : ℕ → ℂ}
    (hc : ∀ᶠ ζ in 𝓝 0, HasSum (fun k => c k * ζ ^ k / k.factorial) (B ζ)) (k : ℕ) :
    c k = iteratedDeriv k B 0 := by
  have hp : HasFPowerSeriesAt B
      (FormalMultilinearSeries.ofScalars ℂ (fun n => c n / n.factorial)) 0 := by
    refine hasFPowerSeriesAt_iff.mpr (hc.mono fun ζ h => ?_)
    rw [zero_add]
    convert h using 1
    funext n
    simp only [FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    ring
  have hq := ((hB.analyticOnNhd (isOpen_borelStrip ρ)) 0
    (by simpa using watson_ofReal_mem_strip hρ le_rfl)).hasFPowerSeriesAt
  have heq := congrArg (fun p : FormalMultilinearSeries ℂ ℂ ℂ => p.coeff k)
    (hp.eq_formalMultilinearSeries hq)
  simp only [FormalMultilinearSeries.coeff_ofScalars] at heq
  exact (div_left_inj₀ (by exact_mod_cast k.factorial_ne_zero)).mp heq

/-- **Watson's lemma** with given Borel coefficients `c_k`, `B(ζ) = Σ c_k ζᵏ/k!` near `0`. -/
theorem watson_gevrey_coeff {B : ℂ → ℂ} {ρ K R R' : ℝ} (hρ : 0 < ρ) (hR' : 0 < R')
    (hRR : R' < R) (hB : DifferentiableOn ℂ B (borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B ζ‖ ≤ K * Real.exp (‖ζ‖ / R)) {c : ℕ → ℂ}
    (hc : ∀ᶠ ζ in 𝓝 0, HasSum (fun k => c k * ζ ^ k / k.factorial) (B ζ)) :
    ∀ N : ℕ, ∀ z ∈ borelDisc R',
      ‖borelSum 0 B z - ∑ k ∈ Finset.range N, c k * z ^ k‖ ≤
        K * Real.exp (ρ / (2 * R)) * (1 + 2 / (ρ * (1 / R' - 1 / R))) *
          (4 / ρ) ^ N * N.factorial * ‖z‖ ^ N := by
  intro N z hz
  simp only [watson_coeff_eq hρ hB hc]
  exact watson_gevrey_explicit hρ hR' hRR hB hK N z hz

/-! ### Rotated directions -/

lemma watson_iteratedDeriv_comp_mul {B : ℂ → ℂ} {U V : Set ℂ} {c : ℂ} (hU : IsOpen U)
    (hV : IsOpen V) (hmaps : ∀ ζ ∈ U, c * ζ ∈ V) (hB : DifferentiableOn ℂ B V) (k : ℕ) :
    ∀ ζ ∈ U, iteratedDeriv k (fun w => B (c * w)) ζ = c ^ k * iteratedDeriv k B (c * ζ) := by
  induction k with
  | zero => intro ζ _; simp
  | succ k ih =>
    intro ζ hζ
    have hev : iteratedDeriv k (fun w => B (c * w)) =ᶠ[𝓝 ζ]
        fun w => c ^ k * iteratedDeriv k B (c * w) :=
      Filter.eventually_of_mem (hU.mem_nhds hζ) ih
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hd := watson_hasDerivAt_iteratedDeriv hV hB k (hmaps ζ hζ)
    have h2 := (hd.comp ζ ((hasDerivAt_id ζ).const_mul c)).const_mul (c ^ k)
    refine h2.deriv.trans ?_
    simp only [mul_one]
    ring

/-- **Watson's lemma in direction `θ`.** If `B` is analytic on `e^{iθ}·S_ρ` with
`|B(e^{iθ}ζ)| ≤ K e^{|ζ|/R}` for `ζ ∈ S_ρ`, then for `z e^{−iθ} ∈ C_{R'}`,
`|borelSum θ B z − Σ_{k<N} B⁽ᵏ⁾(0) zᵏ| ≤ A·(4/ρ)^N·N!·|z|^N` with the same `A`. -/
theorem watson_gevrey_rotated {B : ℂ → ℂ} {θ ρ K R R' : ℝ} (hρ : 0 < ρ) (hR' : 0 < R')
    (hRR : R' < R) (hB : DifferentiableOn ℂ B ((fun ζ => cexp (θ * I) * ζ) '' borelStrip ρ))
    (hK : ∀ ζ ∈ borelStrip ρ, ‖B (cexp (θ * I) * ζ)‖ ≤ K * Real.exp (‖ζ‖ / R)) :
    ∀ N : ℕ, ∀ z : ℂ, z * cexp (-(θ * I)) ∈ borelDisc R' →
      ‖borelSum θ B z - ∑ k ∈ Finset.range N, iteratedDeriv k B 0 * z ^ k‖ ≤
        K * Real.exp (ρ / (2 * R)) * (1 + 2 / (ρ * (1 / R' - 1 / R))) *
          (4 / ρ) ^ N * N.factorial * ‖z‖ ^ N := by
  intro N z hz
  have hc0 : cexp (θ * I) ≠ 0 := Complex.exp_ne_zero _
  have hcc : cexp (θ * I) * cexp (-(θ * I)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hV : IsOpen ((fun ζ => cexp (θ * I) * ζ) '' borelStrip ρ) :=
    (Homeomorph.mulLeft₀ _ hc0).isOpenMap _ (isOpen_borelStrip ρ)
  have hmaps : ∀ ζ ∈ borelStrip ρ, cexp (θ * I) * ζ ∈
      (fun ζ => cexp (θ * I) * ζ) '' borelStrip ρ := fun ζ hζ => ⟨ζ, hζ, rfl⟩
  have hBθ : DifferentiableOn ℂ (fun ζ => B (cexp (θ * I) * ζ)) (borelStrip ρ) :=
    hB.comp (differentiableOn_id.const_mul _) hmaps
  have h := watson_gevrey_explicit hρ hR' hRR hBθ hK N _ hz
  have hw0 : z * cexp (-(θ * I)) ≠ 0 := by
    intro h0
    have : 1 / R' < ((z * cexp (-(θ * I)))⁻¹).re := hz
    rw [h0, inv_zero, zero_re] at this
    exact absurd this (not_lt.mpr (by positivity))
  have hz0 : z ≠ 0 := left_ne_zero_of_mul hw0
  have hnorm : ‖z * cexp (-(θ * I))‖ = ‖z‖ := by
    rw [norm_mul, Complex.norm_exp]
    simp
  have hsum : ∀ k ∈ Finset.range N,
      iteratedDeriv k (fun ζ => B (cexp (θ * I) * ζ)) 0 * (z * cexp (-(θ * I))) ^ k =
        iteratedDeriv k B 0 * z ^ k := by
    intro k _
    rw [watson_iteratedDeriv_comp_mul (isOpen_borelStrip ρ) hV hmaps hB k 0
      (by simpa using watson_ofReal_mem_strip hρ le_rfl), mul_zero]
    calc cexp (θ * I) ^ k * iteratedDeriv k B 0 * (z * cexp (-(θ * I))) ^ k
        = iteratedDeriv k B 0 * z ^ k * (cexp (θ * I) * cexp (-(θ * I))) ^ k := by ring
      _ = iteratedDeriv k B 0 * z ^ k := by rw [hcc, one_pow, mul_one]
  have hbs : borelSum θ B z = borelSum 0 (fun ζ => B (cexp (θ * I) * ζ)) (z * cexp (-(θ * I))) := by
    rw [borelSum, borelSum, laplaceRay_zero, laplaceRay, integral_mul_const]
    have hcinv : cexp (-(θ * I)) = (cexp (θ * I))⁻¹ := Complex.exp_neg _
    have hint : (fun t : ℝ => cexp (-((t : ℂ) / (z * cexp (-(θ * I))))) *
        B (cexp (θ * I) * t)) = fun t : ℝ => cexp (-(cexp (θ * I) * t / z)) *
        B (cexp (θ * I) * t) := by
      funext t
      rw [hcinv]
      congr 3
      field_simp
    rw [hint, hcinv]
    field_simp
  rw [hbs, ← Finset.sum_congr rfl hsum, ← hnorm]
  exact h

end QSeries.Borel
