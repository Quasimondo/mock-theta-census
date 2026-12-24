module

public import QSeries.Analytic.ConvExp
import Mathlib.Tactic

/-!
# The convolution exponential on sets star-shaped in `s` along real segments

`ConvExp.lean` proves holomorphy of `convPow K n` and `convExp K` on open sets `S ⊂ ℂ²` with
`(u, s) ∈ S ⇒ (u, as) ∈ S` for all complex `|a| ≤ 1` (`IsStarS`). The proofs use only real
`a = t ∈ [0, 1]`; here the same results under the weaker hypothesis `IsStarR`
(`(u, s) ∈ S ⇒ (u, ts) ∈ S` for `t ∈ [0, 1]`). Example: `{Im u > 0, |Im s| < π·Im u}`, which is not
star-shaped for complex `a`.

* `segConv_differentiableOn_of_isStarR`, `convPow_differentiableOn_of_isStarR`,
  `convExp_differentiableOn_of_isStarR`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Interval

noncomputable section

namespace QSeries.Analytic

/-- `S ⊂ ℂ²` is star-shaped in the second variable along real segments: `(u, s) ∈ S` implies
`(u, ts) ∈ S` for `0 ≤ t ≤ 1`. -/
def IsStarR (S : Set (ℂ × ℂ)) : Prop :=
  ∀ p ∈ S, ∀ t ∈ Icc (0 : ℝ) 1, ((p.1, (t : ℂ) * p.2) : ℂ × ℂ) ∈ S

lemma IsStarS.isStarR {S : Set (ℂ × ℂ)} (h : IsStarS S) : IsStarR S := fun p hp _ ht ↦
  h p hp _ (convExp_norm_ofReal_Icc ht)

variable {S : Set (ℂ × ℂ)}

lemma isStarR_one_sub (hSs : IsStarR S) {x : ℂ × ℂ} (hx : x ∈ S) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : ((x.1, (1 - (t : ℂ)) * x.2) : ℂ × ℂ) ∈ S := by
  have h := hSs x hx (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  simpa using h

lemma segConvIntegrand_differentiableAt_of_isStarR (hSs : IsStarR S) (hSo : IsOpen S)
    {A B : ℂ × ℂ → ℂ} (hA : DifferentiableOn ℂ A S) (hB : DifferentiableOn ℂ B S)
    {x : ℂ × ℂ} (hx : x ∈ S) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableAt ℂ (segConvIntegrand A B) (x, (t : ℂ)) := by
  have h1 : ((x.1, (t : ℂ) * x.2) : ℂ × ℂ) ∈ S := hSs x hx t ht
  have h2 : ((x.1, (1 - (t : ℂ)) * x.2) : ℂ × ℂ) ∈ S := isStarR_one_sub hSs hx ht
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

lemma segConvIntegrand_differentiableOn_of_isStarR (hSs : IsStarR S) (hSo : IsOpen S)
    {A B : ℂ × ℂ → ℂ} (hA : DifferentiableOn ℂ A S) (hB : DifferentiableOn ℂ B S)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    DifferentiableOn ℂ (fun x ↦ segConvIntegrand A B (x, (t : ℂ))) S := fun x hx ↦
  (DifferentiableAt.comp (g := segConvIntegrand A B) (f := fun y : ℂ × ℂ ↦ (y, (t : ℂ))) x
    (segConvIntegrand_differentiableAt_of_isStarR hSs hSo hA hB hx ht)
    (by fun_prop)).differentiableWithinAt

/-- A compact subset of `S` stays compact, and in `S`, under `s ↦ ts`, `0 ≤ t ≤ 1`. -/
lemma isStarR_compact (hSs : IsStarR S) {K : Set (ℂ × ℂ)} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ L : Set (ℂ × ℂ), IsCompact L ∧ L ⊆ S ∧
      ∀ x ∈ K, ∀ t ∈ Icc (0 : ℝ) 1, ((x.1, (t : ℂ) * x.2) : ℂ × ℂ) ∈ L ∧
        ((x.1, (1 - (t : ℂ)) * x.2) : ℂ × ℂ) ∈ L := by
  refine ⟨(fun q : (ℂ × ℂ) × ℝ ↦ ((q.1.1, (q.2 : ℂ) * q.1.2) : ℂ × ℂ)) '' (K ×ˢ Icc 0 1),
    (hK.prod isCompact_Icc).image (by fun_prop), ?_, fun x hx t ht ↦ ⟨⟨(x, t), ⟨hx, ht⟩, rfl⟩,
    ⟨(x, 1 - t), ⟨hx, by constructor <;> linarith [ht.1, ht.2]⟩, by push_cast; rfl⟩⟩⟩
  rintro _ ⟨⟨x, t⟩, ⟨hx, ht⟩, rfl⟩
  exact hSs x (hKS hx) t ht

/-- Convolution along the segment preserves holomorphy on `S`. -/
lemma segConv_differentiableOn_of_isStarR (hSs : IsStarR S) (hSo : IsOpen S)
    {A B : ℂ × ℂ → ℂ} (hA : DifferentiableOn ℂ A S) (hB : DifferentiableOn ℂ B S) :
    DifferentiableOn ℂ (segConv A B) S := by
  intro x0 hx0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo x0 hx0
  set r := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall x0 (2 * r) ⊆ S :=
    (closedBall_subset_ball (by rw [hr_def]; linarith)).trans hball
  obtain ⟨L, hL, hLS, hLmem⟩ := isStarR_compact hSs (isCompact_closedBall x0 (2 * r)) hcb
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
      (segConvIntegrand_differentiableAt_of_isStarR hSs hSo hA hB hx ht).hasFDerivAt
      (hpair x t)
  have hIoc : ∀ t ∈ Ι (0 : ℝ) 1, t ∈ Icc (0 : ℝ) 1 := fun t ht ↦ by
    rw [uIoc_of_le zero_le_one] at ht; exact Ioc_subset_Icc_self ht
  have hcont : ∀ x ∈ S,
      ContinuousOn (fun t : ℝ ↦ segConvIntegrand A B (x, (t : ℂ))) (Icc 0 1) :=
    fun x hx t ht ↦ (ContinuousAt.comp (g := segConvIntegrand A B)
      (f := fun t : ℝ ↦ (x, (t : ℂ)))
      (segConvIntegrand_differentiableAt_of_isStarR hSs hSo hA hB hx ht).continuousAt
      (by fun_prop)).continuousWithinAt
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ ball x0 r, ‖F' x t‖ ≤ MA * MB / r := by
    intro t ht x hx
    rw [(hdiff t ht x (hcb (ball_subset_closedBall.trans (closedBall_subset_closedBall
      (by linarith)) hx))).fderiv.symm]
    refine convExp_norm_fderiv_le hSo
      (segConvIntegrand_differentiableOn_of_isStarR hSs hSo hA hB ht) hr hcb (fun y hy ↦ ?_) hx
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

lemma convPow_differentiableOn_of_isStarR (hSs : IsStarR S) (hSo : IsOpen S)
    {K : ℂ × ℂ → ℂ} (hK : DifferentiableOn ℂ K S) (n : ℕ) :
    DifferentiableOn ℂ (convPow K n) S := by
  induction n with
  | zero => exact hK
  | succ n ih => exact segConv_differentiableOn_of_isStarR hSs hSo hK ih

/-- `E = convExp K` is holomorphic on `S` (open, star-shaped in `s` along real segments). -/
theorem convExp_differentiableOn_of_isStarR (hSs : IsStarR S) (hSo : IsOpen S)
    {K : ℂ × ℂ → ℂ} (hK : DifferentiableOn ℂ K S) : DifferentiableOn ℂ (convExp K) S := by
  intro x0 hx0
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hSo x0 hx0
  set r := ε / 4 with hr_def
  have hr : 0 < r := by positivity
  have hcb : closedBall x0 (2 * r) ⊆ S :=
    (closedBall_subset_ball (by rw [hr_def]; linarith)).trans hball
  obtain ⟨L, hL, hLS, hLmem⟩ := isStarR_compact hSs (isCompact_closedBall x0 (2 * r)) hcb
  obtain ⟨c, hc⟩ := hL.exists_bound_of_continuousOn (hK.continuousOn.mono hLS)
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
    have hc0 : 0 ≤ c := (norm_nonneg _).trans (hc _ (hLmem y hy 0 ⟨le_rfl, zero_le_one⟩).1)
    refine h1.trans (h.trans ?_)
    gcongr
  have hdf : ∀ n, DifferentiableOn ℂ (f n) S := fun n ↦
    fun x hx ↦ by
      have h := ((convPow_differentiableOn_of_isStarR hSs hSo hK n) x hx).mul_const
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

end QSeries.Analytic
