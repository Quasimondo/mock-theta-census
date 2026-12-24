module

public import Mathlib.Analysis.Complex.Liouville
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Calculus.SmoothSeries
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-!
# The convolution exponential of a holomorphic kernel along segments

For a kernel `K : ℂ × ℂ → ℂ`, `(u, s) ↦ K(u, s)`, the convolution in `s` along the segment from
`0` to `s` is `(A ∗ B)(u, s) = s·∫₀¹ A(u, ts)·B(u, (1 − t)s) dt` (`segConv`), the powers are
`K^{∗1} = K`, `K^{∗(n+2)} = K ∗ K^{∗(n+1)}` (`convPow K n = K^{∗(n+1)}`), and the convolution
exponential is `E = Σ_{k≥1} K^{∗k}/k!` (`convExp K`).

Results, for an open set `S ⊂ ℂ²` that is star-shaped in the second variable
(`(u, s) ∈ S ⇒ (u, as) ∈ S` for `|a| ≤ 1`, `IsStarS`) and `K` holomorphic on `S`:

* `convPow K n` and `convExp K` are holomorphic on `S` (`convPow_differentiableOn`,
  `convExp_differentiableOn`); holomorphy in two variables means `DifferentiableOn ℂ` on `S ⊂ ℂ²`
  (the convolutions are differentiated under the integral sign with Cauchy's estimate);
* `|E(u, s)| ≤ c·e^{2(c|s|)^{1/2}}` if `|K(u, ·)| ≤ c` on the segment `[0, s]`, for any `K`
  (`norm_convExp_le`);
* if `x ↦ K(u, x)` is continuous and bounded on `ℝ` and `Re ξ > 0`, then
  `∫₀^∞ e^{−ξx}E(u, x) dx = exp(∫₀^∞ e^{−ξx}K(u, x) dx) − 1` (`laplace_convExp`).

This is the argument of Lemma P239 of v210 in `MockTheta/LemmaP239.lean` (for the kernel
`ρ̂(e^{iu}, s)` on `Ω`), with the kernel and the set as parameters.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real Interval

noncomputable section

namespace QSeries.Analytic

/-- `S ⊂ ℂ²` is star-shaped in the second variable: `(u, s) ∈ S` implies `(u, as) ∈ S` for
`|a| ≤ 1`. -/
def IsStarS (S : Set (ℂ × ℂ)) : Prop := ∀ p ∈ S, ∀ a : ℂ, ‖a‖ ≤ 1 → ((p.1, a * p.2) : ℂ × ℂ) ∈ S

/-- Cauchy's estimate for the derivative of a holomorphic function of several variables. -/
lemma convExp_norm_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : E → ℂ} {U : Set E} (hU : IsOpen U) (hf : DifferentiableOn ℂ f U)
    {c : E} {r M : ℝ} (hr : 0 < r) (hsub : closedBall c (2 * r) ⊆ U)
    (hM : ∀ y ∈ closedBall c (2 * r), ‖f y‖ ≤ M) {q : E} (hq : q ∈ ball c r) :
    ‖fderiv ℂ f q‖ ≤ M / r := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM c (mem_closedBall_self (by positivity)))
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  have hv0 : 0 < ‖v‖ := norm_pos_iff.2 hv
  set R := r / ‖v‖ with hRdef
  have hR : 0 < R := by positivity
  have hmem : ∀ z ∈ closedBall (0 : ℂ) R, q + z • v ∈ closedBall c (2 * r) := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [mem_closedBall, dist_eq_norm, show q + z • v - c = (q - c) + z • v by abel]
    have h1 : ‖q - c‖ < r := by rw [← dist_eq_norm]; exact hq
    have h2 : ‖z • v‖ ≤ r := by
      rw [norm_smul]
      calc ‖z‖ * ‖v‖ ≤ R * ‖v‖ := by gcongr
        _ = r := by rw [hRdef]; field_simp
    linarith [norm_add_le (q - c) (z • v)]
  have hline : ∀ z : ℂ, HasDerivAt (fun w : ℂ ↦ q + w • v) v z := fun z ↦ by
    simpa using ((hasDerivAt_id z).smul_const v).const_add q
  have hfa : ∀ z ∈ closedBall (0 : ℂ) R, DifferentiableAt ℂ f (q + z • v) := fun z hz ↦
    (hf _ (hsub (hmem z hz))).differentiableAt (hU.mem_nhds (hsub (hmem z hz)))
  have hgd : DifferentiableOn ℂ (fun z : ℂ ↦ f (q + z • v)) (closedBall 0 R) := fun z hz ↦
    ((hfa z hz).hasFDerivAt.comp_hasDerivAt z (hline z)).differentiableAt.differentiableWithinAt
  have hdc : DiffContOnCl ℂ (fun z : ℂ ↦ f (q + z • v)) (ball 0 R) := by
    refine DifferentiableOn.diffContOnCl ?_
    rw [closure_ball _ hR.ne']; exact hgd
  have hC := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hdc
    (C := M) fun z hz ↦ hM _ (hmem z (sphere_subset_closedBall hz))
  have hd : deriv (fun z : ℂ ↦ f (q + z • v)) 0 = fderiv ℂ f q v := by
    have hq' : DifferentiableAt ℂ f q := by
      have := hfa 0 (mem_closedBall_self hR.le); rwa [zero_smul, add_zero] at this
    have h := hq'.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline 0) (by rw [zero_smul, add_zero])
    exact h.deriv
  rw [hd] at hC
  calc ‖fderiv ℂ f q v‖ ≤ M / R := hC
    _ = M / r * ‖v‖ := by rw [hRdef]; field_simp

lemma convExp_norm_ofReal_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖(t : ℂ)‖ ≤ 1 := by
  rw [norm_real, Real.norm_of_nonneg ht.1]; exact ht.2

lemma convExp_norm_one_sub_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ‖1 - (t : ℂ)‖ ≤ 1 := by
  rw [show 1 - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; ring, norm_real,
    Real.norm_of_nonneg (by linarith [ht.2])]
  linarith [ht.1]

/-! ### The convolution along the segment -/

/-- The integrand of the convolution, with a complex parameter `w` in place of `t`. -/
def segConvIntegrand (A B : ℂ × ℂ → ℂ) (q : (ℂ × ℂ) × ℂ) : ℂ :=
  A (q.1.1, q.2 * q.1.2) * B (q.1.1, (1 - q.2) * q.1.2)

/-- The convolution of `A(u, ·)` and `B(u, ·)` along the segment from `0` to `s`:
`s·∫₀¹ A(u, ts)·B(u, (1 − t)s) dt`. -/
def segConv (A B : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  p.2 * ∫ t in (0 : ℝ)..1, segConvIntegrand A B (p, (t : ℂ))

variable {S : Set (ℂ × ℂ)}

lemma segConvIntegrand_differentiableAt (hSs : IsStarS S) (hSo : IsOpen S)
    {A B : ℂ × ℂ → ℂ} (hA : DifferentiableOn ℂ A S) (hB : DifferentiableOn ℂ B S)
    {x : ℂ × ℂ} (hx : x ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℂ (segConvIntegrand A B) (x, (t : ℂ)) := by
  have h1 : ((x.1, (t : ℂ) * x.2) : ℂ × ℂ) ∈ S := hSs x hx _ (convExp_norm_ofReal_Icc ht)
  have h2 : ((x.1, (1 - (t : ℂ)) * x.2) : ℂ × ℂ) ∈ S :=
    hSs x hx _ (convExp_norm_one_sub_Icc ht)
  have hA' := (hA _ h1).differentiableAt (hSo.mem_nhds h1)
  have hB' := (hB _ h2).differentiableAt (hSo.mem_nhds h2)
  have e1 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ ((q.1.1, q.2 * q.1.2) : ℂ × ℂ))
      (x, (t : ℂ)) := by fun_prop
  have e2 : DifferentiableAt ℂ (fun q : (ℂ × ℂ) × ℂ ↦ ((q.1.1, (1 - q.2) * q.1.2) : ℂ × ℂ))
      (x, (t : ℂ)) := by fun_prop
  exact (DifferentiableAt.comp (g := A)
    (f := fun q : (ℂ × ℂ) × ℂ ↦ ((q.1.1, q.2 * q.1.2) : ℂ × ℂ)) _ hA' e1).mul
    (DifferentiableAt.comp (g := B)
      (f := fun q : (ℂ × ℂ) × ℂ ↦ ((q.1.1, (1 - q.2) * q.1.2) : ℂ × ℂ)) _ hB' e2)

lemma segConvIntegrand_differentiableOn (hSs : IsStarS S) (hSo : IsOpen S)
    {A B : ℂ × ℂ → ℂ} (hA : DifferentiableOn ℂ A S) (hB : DifferentiableOn ℂ B S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun x ↦ segConvIntegrand A B (x, (t : ℂ))) S := fun x hx ↦
  (DifferentiableAt.comp (g := segConvIntegrand A B) (f := fun y : ℂ × ℂ ↦ (y, (t : ℂ))) x
    (segConvIntegrand_differentiableAt hSs hSo hA hB hx ht) (by fun_prop)).differentiableWithinAt

/-- A compact subset of `S` stays compact, and in `S`, under `s ↦ ts`, `0 ≤ t ≤ 1`. -/
lemma isStarS_compact (hSs : IsStarS S) {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ L : Set (ℂ × ℂ), IsCompact L ∧ L ⊆ S ∧
      ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ((x.1, (t : ℂ) * x.2) : ℂ × ℂ) ∈ L ∧
        ((x.1, (1 - (t : ℂ)) * x.2) : ℂ × ℂ) ∈ L := by
  refine ⟨(fun q : (ℂ × ℂ) × ℝ ↦ ((q.1.1, (q.2 : ℂ) * q.1.2) : ℂ × ℂ)) '' (K ×ˢ Icc 0 1),
    (hK.prod isCompact_Icc).image (by fun_prop), ?_, fun x hx t ht ↦ ⟨⟨(x, t), ⟨hx, ht⟩, rfl⟩,
    ⟨(x, 1 - t), ⟨hx, by constructor <;> linarith [ht.1, ht.2]⟩, by push_cast; rfl⟩⟩⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  exact hSs x (hKS hx) _ (convExp_norm_ofReal_Icc ht)

/-- Convolution along the segment preserves holomorphy on `S`. -/
lemma segConv_differentiableOn (hSs : IsStarS S) (hSo : IsOpen S) {A B : ℂ × ℂ → ℂ}
    (hA : DifferentiableOn ℂ A S) (hB : DifferentiableOn ℂ B S) :
    DifferentiableOn ℂ (segConv A B) S := by
  intro x0 hx0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo x0 hx0
  set r := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall x0 (2 * r) ⊆ S :=
    (closedBall_subset_ball (by rw [hr_def]; linarith)).trans hball
  obtain ⟨L, hL, hLS, hLmem⟩ := isStarS_compact hSs (isCompact_closedBall x0 (2 * r)) hcb
  obtain ⟨MA, hMA⟩ := hL.exists_bound_of_continuousOn (hA.continuousOn.mono hLS)
  obtain ⟨MB, hMB⟩ := hL.exists_bound_of_continuousOn (hB.continuousOn.mono hLS)
  set P : ℂ × ℂ →L[ℂ] (ℂ × ℂ) × ℂ := (ContinuousLinearMap.id ℂ (ℂ × ℂ)).prod 0
  set F' : ℂ × ℂ → ℝ → ℂ × ℂ →L[ℂ] ℂ := fun x t ↦
    (fderiv ℂ (segConvIntegrand A B) (x, (t : ℂ))).comp P
  have hpair : ∀ (x : ℂ × ℂ) (t : ℝ), HasFDerivAt (fun y : ℂ × ℂ ↦ (y, (t : ℂ))) P x :=
    fun x t ↦ (hasFDerivAt_id x).prodMk (hasFDerivAt_const _ x)
  have hdiff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ S,
      HasFDerivAt (fun y ↦ segConvIntegrand A B (y, (t : ℂ))) (F' x t) x := fun t ht x hx ↦
    HasFDerivAt.comp (g := segConvIntegrand A B) (f := fun y : ℂ × ℂ ↦ (y, (t : ℂ))) x
      (segConvIntegrand_differentiableAt hSs hSo hA hB hx ht).hasFDerivAt (hpair x t)
  have hIoc : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  have hcont : ∀ x ∈ S,
      ContinuousOn (fun t : ℝ ↦ segConvIntegrand A B (x, (t : ℂ))) (Icc 0 1) :=
    fun x hx t ht ↦ (ContinuousAt.comp (g := segConvIntegrand A B)
      (f := fun t : ℝ ↦ (x, (t : ℂ)))
      (segConvIntegrand_differentiableAt hSs hSo hA hB hx ht).continuousAt
      (by fun_prop)).continuousWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball x0 r, ‖F' x t‖ ≤ MA * MB / r := by
    intro t ht x hx
    rw [(hdiff t ht x (hcb (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith)) hx))).fderiv.symm]
    refine convExp_norm_fderiv_le hSo (segConvIntegrand_differentiableOn hSs hSo hA hB ht) hr
      hcb (fun y hy ↦ ?_) hx
    obtain ⟨h1, h2⟩ := hLmem y hy t ht
    rw [segConvIntegrand, norm_mul]
    exact mul_le_mul (hMA _ h1) (hMB _ h2) (norm_nonneg _)
      ((norm_nonneg _).trans (hMA _ h1))
  have hmeas : AEStronglyMeasurable (F' x0) (volume.restrict (Ι (0 : ℝ) 1)) := by
    have hm : Measurable fun t : ℝ ↦ fderiv ℂ (segConvIntegrand A B) (x0, (t : ℂ)) :=
      (measurable_fderiv ℂ (segConvIntegrand A B)).comp (by fun_prop)
    exact ((ContinuousLinearMap.compL ℂ (ℂ × ℂ) ((ℂ × ℂ) × ℂ) ℂ).flip
      P).continuous.measurable.comp hm |>.aestronglyMeasurable
  have hI := intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x t ↦ segConvIntegrand A B (x, (t : ℂ))) (F' := F') (x₀ := x0)
    (bound := fun _ ↦ MA * MB / r) (ball_mem_nhds x0 hr)
    (eventually_of_mem (hSo.mem_nhds hx0) fun x hx ↦
      ((hcont x hx).mono fun t ht ↦ hIoc t ht).aestronglyMeasurable measurableSet_uIoc)
    ((hcont x0 hx0).intervalIntegrable_of_Icc zero_le_one) hmeas
    (ae_of_all _ fun t ht x hx ↦ hbound t (hIoc t ht) x hx) intervalIntegrable_const
    (ae_of_all _ fun t ht x hx ↦ hdiff t (hIoc t ht) x
      (hcb (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hx)))
  exact ((differentiableAt_snd).mul hI.differentiableAt).differentiableWithinAt

/-! ### The powers and the exponential -/

/-- `convPow K n = K^{∗(n+1)}`, the `(n+1)`-fold convolution in `s` along the segment from `0`. -/
def convPow (K : ℂ × ℂ → ℂ) : ℕ → ℂ × ℂ → ℂ
  | 0 => K
  | n + 1 => segConv K (convPow K n)

/-- The convolution exponential `E = Σ_{k≥1} K^{∗k}/k!`. -/
def convExp (K : ℂ × ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  ∑' n : ℕ, convPow K n p / ((n + 1).factorial : ℂ)

lemma convPow_differentiableOn (hSs : IsStarS S) (hSo : IsOpen S) {K : ℂ × ℂ → ℂ}
    (hK : DifferentiableOn ℂ K S) (n : ℕ) : DifferentiableOn ℂ (convPow K n) S := by
  induction n with
  | zero => exact hK
  | succ n ih => exact segConv_differentiableOn hSs hSo hK ih

lemma convExp_integral_one_sub_pow (n : ℕ) : ∫ t in (0 : ℝ)..1, (1 - t) ^ n = 1 / (n + 1) := by
  rw [intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ n) 1]
  simp [integral_pow]

/-- `|K^{∗(n+1)}(u, λs)| ≤ c^{n+1}(λ|s|)^n/n!` if `|K(u, ·)| ≤ c` on the segment `[0, s]`. -/
lemma norm_convPow_le {K : ℂ × ℂ → ℂ} {u s : ℂ} {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖K (u, (t : ℂ) * s)‖ ≤ c)
    (n : ℕ) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    ‖convPow K n (u, (l : ℂ) * s)‖ ≤ c ^ (n + 1) * (l * ‖s‖) ^ n / n.factorial := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  induction n generalizing l with
  | zero => simpa [convPow] using hc l hl
  | succ n ih =>
    have hmul : ∀ t ∈ Icc (0 : ℝ) 1, t * l ∈ Icc (0 : ℝ) 1 ∧ (1 - t) * l ∈ Icc (0 : ℝ) 1 :=
      fun t ht ↦ ⟨⟨mul_nonneg ht.1 hl.1, by nlinarith [ht.1, ht.2, hl.1, hl.2]⟩,
        ⟨mul_nonneg (by linarith [ht.2]) hl.1, by nlinarith [ht.1, ht.2, hl.1, hl.2]⟩⟩
    have hb : ∀ t ∈ Ι (0 : ℝ) 1,
        ‖segConvIntegrand K (convPow K n) ((u, (l : ℂ) * s), (t : ℂ))‖ ≤
          c ^ (n + 2) * (l * ‖s‖) ^ n / n.factorial * (1 - t) ^ n := by
      intro t ht
      rw [uIoc_of_le zero_le_one] at ht
      have ht' := Ioc_subset_Icc_self ht
      obtain ⟨h1, h2⟩ := hmul t ht'
      rw [segConvIntegrand, norm_mul]
      have e1 : (t : ℂ) * ((l : ℂ) * s) = ((t * l : ℝ) : ℂ) * s := by push_cast; ring
      have e2 : (1 - (t : ℂ)) * ((l : ℂ) * s) = (((1 - t) * l : ℝ) : ℂ) * s := by
        push_cast; ring
      simp only
      rw [e1, e2]
      calc ‖K (u, ((t * l : ℝ) : ℂ) * s)‖ * ‖convPow K n (u, (((1 - t) * l : ℝ) : ℂ) * s)‖
          ≤ c * (c ^ (n + 1) * ((1 - t) * l * ‖s‖) ^ n / n.factorial) :=
            mul_le_mul (hc _ h1) (ih h2) (norm_nonneg _) hc0
        _ = _ := by rw [mul_pow, mul_pow, mul_pow]; ring
    have hI := intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (ae_of_all _ fun t ht ↦ hb t (by rwa [uIoc_of_le zero_le_one]))
      ((by fun_prop : Continuous (fun t : ℝ ↦ c ^ (n + 2) * (l * ‖s‖) ^ n /
        n.factorial * (1 - t) ^ n)).intervalIntegrable (μ := volume) 0 1)
    rw [intervalIntegral.integral_const_mul, convExp_integral_one_sub_pow] at hI
    change ‖(l : ℂ) * s * ∫ t in (0 : ℝ)..1,
      segConvIntegrand K (convPow K n) ((u, (l : ℂ) * s), (t : ℂ))‖ ≤ _
    rw [norm_mul, norm_mul, norm_real, Real.norm_of_nonneg hl.1]
    have hls : 0 ≤ l * ‖s‖ := mul_nonneg hl.1 (norm_nonneg _)
    calc l * ‖s‖ * ‖∫ t in (0 : ℝ)..1,
          segConvIntegrand K (convPow K n) ((u, (l : ℂ) * s), (t : ℂ))‖
        ≤ l * ‖s‖ * (c ^ (n + 2) * (l * ‖s‖) ^ n / n.factorial * (1 / (n + 1))) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hI hls |>.trans_eq' (by ring)
      _ = _ := by
          rw [Nat.factorial_succ]; push_cast; field_simp; ring

lemma convExp_factorial_two_mul_le (n : ℕ) :
    ((2 * n).factorial : ℝ) ≤ 4 ^ n * (n.factorial * (n + 1).factorial) := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  have hc : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by exact_mod_cast Nat.centralBinom_le_four_pow n
  have hf : (n.factorial : ℝ) ≤ (n + 1).factorial := by exact_mod_cast Nat.factorial_le (by omega)
  have h' : ((2 * n).factorial : ℝ) = Nat.centralBinom n * n.factorial * n.factorial := by
    rw [Nat.centralBinom_eq_two_mul_choose]; exact_mod_cast h.symm
  rw [h']
  have : (0 : ℝ) ≤ n.factorial := by positivity
  calc (Nat.centralBinom n : ℝ) * n.factorial * n.factorial
      ≤ 4 ^ n * n.factorial * (n + 1).factorial := by gcongr
    _ = _ := by ring

/-- The terms of `E`, bounded by those of `c·cosh(2(c|s|)^{1/2})`. -/
lemma norm_convPow_term_le {K : ℂ × ℂ → ℂ} {u s : ℂ} {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖K (u, (t : ℂ) * s)‖ ≤ c) (n : ℕ) :
    ‖convPow K n (u, s) / ((n + 1).factorial : ℂ)‖ ≤
      c * (2 * √(c * ‖s‖)) ^ (2 * n) / (2 * n).factorial := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  have h := norm_convPow_le hc n (l := 1) ⟨zero_le_one, le_rfl⟩
  simp only [ofReal_one, one_mul] at h
  rw [norm_div, norm_natCast]
  have hx : 0 ≤ c * ‖s‖ := by positivity
  rw [pow_mul, mul_pow, Real.sq_sqrt hx]
  have hf := convExp_factorial_two_mul_le n
  have hp1 : (0 : ℝ) < (n + 1).factorial := by positivity
  have hp2 : (0 : ℝ) < (2 * n).factorial := by positivity
  have hp3 : (0 : ℝ) < n.factorial := by positivity
  rw [div_le_iff₀ hp1]
  calc ‖convPow K n (u, s)‖ ≤ c ^ (n + 1) * ‖s‖ ^ n / n.factorial := by simpa using h
    _ = c * (c * ‖s‖) ^ n / (n.factorial * (n + 1).factorial) * (n + 1).factorial := by
        rw [mul_pow]; field_simp; ring
    _ ≤ c * (2 ^ 2 * (c * ‖s‖)) ^ n / (2 * n).factorial * (n + 1).factorial := by
        gcongr ?_ * _
        have e : ((2 : ℝ) ^ 2 * (c * ‖s‖)) ^ n = 4 ^ n * (c * ‖s‖) ^ n := by
          rw [mul_pow]; norm_num
        rw [div_le_div_iff₀ (by positivity) hp2, e]
        have : 0 ≤ c * (c * ‖s‖) ^ n := by positivity
        have h2 := mul_le_mul_of_nonneg_left hf this
        linarith

/-- `|E(u, s)| ≤ c·e^{2(c|s|)^{1/2}}` if `|K(u, ·)| ≤ c` on the segment `[0, s]`. -/
theorem norm_convExp_le {K : ℂ × ℂ → ℂ} {u s : ℂ} {c : ℝ}
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ‖K (u, (t : ℂ) * s)‖ ≤ c) :
    ‖convExp K (u, s)‖ ≤ c * Real.exp (2 * √(c * ‖s‖)) := by
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc 0 ⟨le_rfl, zero_le_one⟩)
  set y := 2 * √(c * ‖s‖)
  have hy : 0 ≤ y := by positivity
  have hs : HasSum (fun n : ℕ ↦ c * (y ^ (2 * n) / (2 * n).factorial)) (c * Real.cosh y) :=
    (Real.hasSum_cosh y).mul_left c
  have h := tsum_of_norm_bounded hs fun n ↦ (norm_convPow_term_le hc n).trans_eq (by ring)
  refine h.trans (mul_le_mul_of_nonneg_left ?_ hc0)
  rw [Real.cosh_eq]
  have : Real.exp (-y) ≤ Real.exp y := Real.exp_le_exp.2 (by linarith)
  linarith

/-- `E` is holomorphic on `S`. -/
theorem convExp_differentiableOn (hSs : IsStarS S) (hSo : IsOpen S) {K : ℂ × ℂ → ℂ}
    (hK : DifferentiableOn ℂ K S) : DifferentiableOn ℂ (convExp K) S := by
  intro x0 hx0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo x0 hx0
  set r := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall x0 (2 * r) ⊆ S :=
    (closedBall_subset_ball (by rw [hr_def]; linarith)).trans hball
  obtain ⟨L, hL, hLS, hLmem⟩ := isStarS_compact hSs (isCompact_closedBall x0 (2 * r)) hcb
  obtain ⟨c, hc⟩ := hL.exists_bound_of_continuousOn (hK.continuousOn.mono hLS)
  have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc _ (hLmem x0 (mem_closedBall_self (by positivity))
    0 ⟨le_rfl, zero_le_one⟩).1)
  set R := ‖x0‖ + 2 * r
  have hR : 0 ≤ R := by positivity
  set f : ℕ → ℂ × ℂ → ℂ := fun n p ↦ convPow K n p / ((n + 1).factorial : ℂ)
  have hfb : ∀ n, ∀ y ∈ closedBall x0 (2 * r), ‖f n y‖ ≤ c ^ (n + 1) * R ^ n / n.factorial := by
    intro n y hy
    have h := norm_convPow_le (K := K) (u := y.1) (s := y.2) (c := c)
      (fun t ht ↦ hc _ (hLmem y hy t ht).1) n (l := 1) ⟨zero_le_one, le_rfl⟩
    simp only [ofReal_one, one_mul] at h
    have hyR : ‖y.2‖ ≤ R := by
      have h1 := norm_snd_le y
      have h2 : ‖y‖ ≤ ‖x0‖ + 2 * r := by
        have := mem_closedBall_iff_norm.1 hy
        linarith [norm_le_insert' y x0]
      linarith
    have h1 : ‖f n y‖ ≤ ‖convPow K n y‖ := by
      simp only [f, norm_div, norm_natCast]
      have := Nat.factorial_pos (n + 1)
      exact div_le_self (norm_nonneg _) (by exact_mod_cast this)
    refine h1.trans (h.trans ?_)
    gcongr
  have hdf : ∀ n, DifferentiableOn ℂ (f n) S := fun n ↦
    fun x hx ↦ by
      have h := ((convPow_differentiableOn hSs hSo hK n) x hx).mul_const
        (((n + 1).factorial : ℂ)⁻¹)
      simpa [f, div_eq_mul_inv] using h
  have hu : Summable fun n : ℕ ↦ c ^ (n + 1) * R ^ n / n.factorial / r := by
    have := (Real.summable_pow_div_factorial (c * R)).mul_left (c / r)
    refine this.congr fun n ↦ ?_
    rw [mul_pow, pow_succ]; field_simp
  have hD := hasFDerivAt_tsum_of_isPreconnected (f := f) (f' := fun n y ↦ fderiv ℂ (f n) y) hu
    isOpen_ball (convex_ball x0 r).isPreconnected
    (fun n y hy ↦ ((hdf n) y (hcb (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith)) hy))).differentiableAt (hSo.mem_nhds (hcb
      (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith)) hy)))
      |>.hasFDerivAt)
    (fun n y hy ↦ convExp_norm_fderiv_le hSo (hdf n) hr hcb (hfb n) hy)
    (mem_ball_self hr)
    (Summable.of_norm_bounded (Real.summable_pow_div_factorial (c * R) |>.mul_left c |>.congr
      fun n ↦ by rw [mul_pow, pow_succ]; ring)
      fun n ↦ hfb n x0 (mem_closedBall_self (by positivity)))
    (mem_ball_self hr)
  exact hD.differentiableAt.differentiableWithinAt

/-! ### The Laplace transform on the real half-line -/

lemma convExp_integrableOn_pow_exp (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    IntegrableOn (fun r : ℝ ↦ r ^ n * Real.exp (-κ * r)) (Ioi 0) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow (s := n) (p := 1) (b := κ)
    (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith) one_pos hκ
  refine h.congr_fun (fun r hr ↦ ?_) measurableSet_Ioi
  simp [Real.rpow_natCast]

lemma convExp_integral_pow_exp (n : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∫ r in Ioi (0 : ℝ), r ^ n * Real.exp (-κ * r) = n.factorial / κ ^ (n + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := n + 1) (r := κ) (by positivity) hκ
  rw [Real.Gamma_nat_eq_factorial, show ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) by push_cast; rfl,
    Real.rpow_natCast] at h
  rw [show (n.factorial : ℝ) / κ ^ (n + 1) = (1 / κ) ^ (n + 1) * n.factorial by
    rw [one_div, inv_pow]; ring, ← h]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [show ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) by push_cast; ring, Real.rpow_natCast, neg_mul]

/-- The Laplace transform of a convolution on `[0, ∞)` is the product of the transforms. -/
lemma convExp_laplace_conv {f g : ℝ → ℂ} {ξ : ℂ}
    (hfi : IntegrableOn (fun x : ℝ ↦ cexp (-ξ * x) * f x) (Ioi 0))
    (hgi : IntegrableOn (fun x : ℝ ↦ cexp (-ξ * x) * g x) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), cexp (-ξ * r) * ∫ x in (0 : ℝ)..r, f x * g (r - x) =
      (∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * f x) * ∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * g x := by
  set F := (Ioi (0 : ℝ)).indicator fun x : ℝ ↦ cexp (-ξ * x) * f x
  set G := (Ioi (0 : ℝ)).indicator fun x : ℝ ↦ cexp (-ξ * x) * g x
  have hF : Integrable F := (integrable_indicator_iff measurableSet_Ioi).2 hfi
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioi).2 hgi
  have hc := integral_convolution (L := ContinuousLinearMap.mul ℂ ℂ) (μ := volume)
    (ν := volume) hF hG
  simp only [ContinuousLinearMap.mul_apply', F, G, integral_indicator measurableSet_Ioi] at hc
  rw [← hc, ← integral_indicator measurableSet_Ioi]
  congr 1
  funext r
  rw [convolution_def]
  simp only [ContinuousLinearMap.mul_apply']
  have hpt : (fun t : ℝ ↦ F t * G (r - t)) =
      (Ioo 0 r).indicator fun t ↦ cexp (-ξ * r) * (f t * g (r - t)) := by
    funext t
    simp only [F, G, indicator, mem_Ioi, mem_Ioo, sub_pos]
    by_cases h1 : 0 < t <;> by_cases h2 : t < r <;> simp only [h1, h2, and_self, and_true,
      and_false, ite_true, ite_false, mul_zero, zero_mul]
    rw [show -ξ * (r : ℂ) = -ξ * t + -ξ * ((r - t : ℝ) : ℂ) by push_cast; ring, Complex.exp_add]
    ring
  symm
  change ∫ t, F t * G (r - t) = _
  rw [hpt, integral_indicator measurableSet_Ioo]
  by_cases hr : 0 < r
  · rw [indicator_of_mem (mem_Ioi.2 hr), integral_const_mul,
      intervalIntegral.integral_of_le hr.le, integral_Ioc_eq_integral_Ioo]
  · rw [indicator_of_notMem (by simpa using hr), Ioo_eq_empty (by simpa using hr),
      Measure.restrict_empty, integral_zero_measure]

/-- `K^{∗(n+1)}(u, x)` for real `x`. -/
def convPowR (K : ℂ × ℂ → ℂ) (u : ℂ) (n : ℕ) (x : ℝ) : ℂ := convPow K n (u, (x : ℂ))

lemma convPowR_zero (K : ℂ × ℂ → ℂ) (u : ℂ) (x : ℝ) : convPowR K u 0 x = K (u, (x : ℂ)) := by
  rw [convPowR, convPow]

lemma convPowR_succ (K : ℂ × ℂ → ℂ) (u : ℂ) (n : ℕ) (x : ℝ) : convPowR K u (n + 1) x =
    (x : ℂ) * ∫ t in (0 : ℝ)..1, convPowR K u 0 (t * x) * convPowR K u n ((1 - t) * x) := by
  rw [convPowR, convPow, segConv]
  refine congrArg ((x : ℂ) * ·) (intervalIntegral.integral_congr fun t _ ↦ ?_)
  rw [segConvIntegrand, convPowR, convPowR, convPow]
  simp only
  rw [show (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) by push_cast; ring,
    show (1 - (t : ℂ)) * (x : ℂ) = (((1 - t) * x : ℝ) : ℂ) by push_cast; ring]

lemma convPowR_conv (K : ℂ × ℂ → ℂ) (u : ℂ) (n : ℕ) (x : ℝ) : convPowR K u (n + 1) x =
    ∫ y in (0 : ℝ)..x, convPowR K u 0 y * convPowR K u n (x - y) := by
  rw [convPowR_succ]
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  have h := intervalIntegral.integral_comp_mul_right
    (fun y : ℝ ↦ convPowR K u 0 y * convPowR K u n (x - y)) hx (a := 0) (b := 1)
  simp only [zero_mul, one_mul] at h
  have e : ∀ t : ℝ, x - t * x = (1 - t) * x := fun t ↦ by ring
  simp only [e] at h
  have hx' : (x : ℂ) ≠ 0 := ofReal_ne_zero.2 hx
  rw [h, Complex.real_smul, ← mul_assoc, show (x : ℂ) * ((x⁻¹ : ℝ) : ℂ) = 1 by
    push_cast; field_simp, one_mul]

lemma continuous_convPowR {K : ℂ × ℂ → ℂ} {u : ℂ}
    (hK : Continuous fun x : ℝ ↦ K (u, (x : ℂ))) (n : ℕ) : Continuous (convPowR K u n) := by
  have h0 : Continuous (convPowR K u 0) := by
    have : convPowR K u 0 = fun x : ℝ ↦ K (u, (x : ℂ)) := funext (convPowR_zero K u)
    rw [this]; exact hK
  induction n with
  | zero => exact h0
  | succ n ih =>
    have : convPowR K u (n + 1) = fun x : ℝ ↦
        (x : ℂ) * ∫ t in (0 : ℝ)..1, convPowR K u 0 (t * x) * convPowR K u n ((1 - t) * x) := by
      funext x; exact convPowR_succ K u n x
    rw [this]
    refine continuous_ofReal.mul ?_
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x t : ℝ ↦ convPowR K u 0 (t * x) * convPowR K u n ((1 - t) * x)) (by fun_prop) 0 1

lemma norm_convPowR_le {K : ℂ × ℂ → ℂ} {u : ℂ} {c : ℝ}
    (hb : ∀ x : ℝ, ‖K (u, (x : ℂ))‖ ≤ c) (n : ℕ) (x : ℝ) :
    ‖convPowR K u n x‖ ≤ c ^ (n + 1) * |x| ^ n / n.factorial := by
  have h := norm_convPow_le (K := K) (u := u) (s := (x : ℂ)) (c := c)
    (fun t _ ↦ by
      rw [show (t : ℂ) * (x : ℂ) = ((t * x : ℝ) : ℂ) by push_cast; rfl]
      exact hb _) n (l := 1) ⟨zero_le_one, le_rfl⟩
  simpa [convPowR, Complex.norm_real] using h

lemma convExp_norm_cexp_neg_mul (ξ : ℂ) (x : ℝ) : ‖cexp (-ξ * x)‖ = Real.exp (-ξ.re * x) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma integrable_laplace_convPowR {K : ℂ × ℂ → ℂ} {u : ℂ} {c : ℝ}
    (hK : Continuous fun x : ℝ ↦ K (u, (x : ℂ))) (hb : ∀ x : ℝ, ‖K (u, (x : ℂ))‖ ≤ c)
    (n : ℕ) {ξ : ℂ} (hξ : 0 < ξ.re) :
    IntegrableOn (fun x : ℝ ↦ cexp (-ξ * x) * convPowR K u n x) (Ioi 0) := by
  have hbi := (convExp_integrableOn_pow_exp n hξ).const_mul (c ^ (n + 1) / n.factorial)
  refine hbi.mono' ((by fun_prop : Continuous fun x : ℝ ↦ cexp (-ξ * x)).mul
    (continuous_convPowR hK n)).aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_)
  rw [norm_mul, convExp_norm_cexp_neg_mul]
  have h := norm_convPowR_le hb n x
  rw [abs_of_pos hx] at h
  calc Real.exp (-ξ.re * x) * ‖convPowR K u n x‖
      ≤ Real.exp (-ξ.re * x) * (c ^ (n + 1) * x ^ n / n.factorial) :=
        mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = _ := by ring

lemma laplace_convPowR {K : ℂ × ℂ → ℂ} {u : ℂ} {c : ℝ}
    (hK : Continuous fun x : ℝ ↦ K (u, (x : ℂ))) (hb : ∀ x : ℝ, ‖K (u, (x : ℂ))‖ ≤ c)
    {ξ : ℂ} (hξ : 0 < ξ.re) (n : ℕ) :
    ∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * convPowR K u n x =
      (∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * K (u, (x : ℂ))) ^ (n + 1) := by
  induction n with
  | zero => simp [convPowR_zero]
  | succ n ih =>
    simp only [convPowR_conv]
    rw [convExp_laplace_conv (integrable_laplace_convPowR hK hb 0 hξ)
      (integrable_laplace_convPowR hK hb n hξ), ih]
    simp only [convPowR_zero]; ring

lemma convExp_hasSum_exp_sub_one (L : ℂ) :
    HasSum (fun n : ℕ ↦ L ^ (n + 1) / ((n + 1).factorial : ℂ)) (cexp L - 1) := by
  have h := NormedSpace.expSeries_div_hasSum_exp L
  rw [← Complex.exp_eq_exp_ℂ] at h
  have := (hasSum_nat_add_iff' 1).2 h
  simpa using this

/-- The Laplace transform of the convolution exponential: if `x ↦ K(u, x)` is continuous and
bounded on `ℝ` and `Re ξ > 0`, then `∫₀^∞ e^{−ξx}E(u, x) dx = exp(∫₀^∞ e^{−ξx}K(u, x) dx) − 1`. -/
theorem laplace_convExp {K : ℂ × ℂ → ℂ} {u : ℂ} {c : ℝ}
    (hK : Continuous fun x : ℝ ↦ K (u, (x : ℂ))) (hb : ∀ x : ℝ, ‖K (u, (x : ℂ))‖ ≤ c)
    {ξ : ℂ} (hξ : 0 < ξ.re) :
    ∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * convExp K (u, (x : ℂ)) =
      cexp (∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * K (u, (x : ℂ))) - 1 := by
  set κ := ξ.re
  set F : ℕ → ℝ → ℂ := fun n x ↦ cexp (-ξ * x) * convPowR K u n x / ((n + 1).factorial : ℂ)
  have hFi : ∀ n, Integrable (F n) (volume.restrict (Ioi 0)) := fun n ↦
    (integrable_laplace_convPowR hK hb n hξ).div_const _
  have hbd : ∀ n, ∫ x in Ioi (0 : ℝ), ‖F n x‖ ≤ (c / κ) ^ (n + 1) / (n + 1).factorial := by
    intro n
    have hbi := (convExp_integrableOn_pow_exp n hξ).const_mul (c ^ (n + 1) / n.factorial /
      (n + 1).factorial)
    calc ∫ x in Ioi (0 : ℝ), ‖F n x‖
        ≤ ∫ x in Ioi (0 : ℝ), c ^ (n + 1) / n.factorial / (n + 1).factorial *
            (x ^ n * Real.exp (-κ * x)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) hbi
            ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_))
          simp only [F, norm_div, norm_mul, norm_natCast, convExp_norm_cexp_neg_mul]
          have h := norm_convPowR_le hb n x
          rw [abs_of_pos hx] at h
          have hp : (0 : ℝ) < (n + 1).factorial := by positivity
          rw [div_le_iff₀ hp]
          calc Real.exp (-κ * x) * ‖convPowR K u n x‖
              ≤ Real.exp (-κ * x) * (c ^ (n + 1) * x ^ n / n.factorial) :=
                mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
            _ = _ := by field_simp
      _ = (c / κ) ^ (n + 1) / (n + 1).factorial := by
          rw [integral_const_mul, convExp_integral_pow_exp n hξ, div_pow, Nat.factorial_succ]
          push_cast
          field_simp
  have hsum : Summable fun n ↦ ∫ x in Ioi (0 : ℝ), ‖F n x‖ := by
    refine Summable.of_nonneg_of_le (fun n ↦ integral_nonneg fun _ ↦ norm_nonneg _) hbd ?_
    exact (summable_nat_add_iff 1).2 (Real.summable_pow_div_factorial (c / κ))
  have h := integral_tsum_of_summable_integral_norm hFi hsum
  have e1 : ∀ x : ℝ, cexp (-ξ * x) * convExp K (u, (x : ℂ)) = ∑' n, F n x := fun x ↦ by
    rw [convExp, ← tsum_mul_left]
    exact tsum_congr fun n ↦ by simp only [F, convPowR]; ring
  have e2 : ∀ n, ∫ x in Ioi (0 : ℝ), F n x =
      (∫ x in Ioi (0 : ℝ), cexp (-ξ * x) * K (u, (x : ℂ))) ^ (n + 1) /
        ((n + 1).factorial : ℂ) :=
    fun n ↦ by rw [integral_div, laplace_convPowR hK hb hξ n]
  simp_rw [e1, ← h, e2]
  exact (convExp_hasSum_exp_sub_one _).tsum_eq

end QSeries.Analytic
