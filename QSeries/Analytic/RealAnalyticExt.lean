module

public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic

/-!
# Holomorphic extension of a real-analytic function along a compact interval

* `eqOn_of_eq_real`: two functions holomorphic on a preconnected open `W ⊂ ℂ` that agree on a real
  interval `(c, c + ε)` with `c ∈ W` agree on `W`.
* `exists_local_holo_ext`: a function `f : ℝ → ℂ` analytic at `x` is the restriction of a function
  holomorphic on a disc around `x` (the power series of `f` at `x`, with complex variable).
* `exists_holo_ext_Icc`: if `f : ℝ → ℂ` is analytic at every point of `[a, b]`, then there are
  `δ > 0` and `g` holomorphic on the `δ`-thickening of `[a, b]` in `ℂ` with `g = f` on `[a, b]`
  (local extensions glued with a Lebesgue number of the cover; they agree on overlaps by
  `eqOn_of_eq_real`). The thickening is convex (`convex_thickening_Icc`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

namespace QSeries.Analytic

/-- The identity theorem from a real interval. -/
lemma eqOn_of_eq_real {f g : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W) (hWc : IsPreconnected W)
    (hf : DifferentiableOn ℂ f W) (hg : DifferentiableOn ℂ g W) {c : ℝ} (hc : (c : ℂ) ∈ W)
    {ε : ℝ} (hε : 0 < ε) (h : ∀ x : ℝ, c < x → x < c + ε → f x = g x) : EqOn f g W := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (c : ℂ), f z = g z := by
    have ht : Tendsto (fun x : ℝ ↦ (x : ℂ)) (𝓝[>] c) (𝓝[≠] (c : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_ofReal.tendsto c).mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with x hx
      simp only [mem_compl_iff, mem_singleton_iff, ofReal_inj]
      exact ne_of_gt hx
    refine ht.frequently (Eventually.frequently ?_)
    filter_upwards [self_mem_nhdsWithin, Ioo_mem_nhdsGT (show c < c + ε by linarith)]
      with x hx hx2
    exact h x hx hx2.2
  exact (hf.analyticOnNhd hW).eqOn_of_preconnected_of_frequently_eq (hg.analyticOnNhd hW) hWc hc
    hfreq

/-- A real-analytic `f : ℝ → ℂ` extends holomorphically to a disc around each point. -/
lemma exists_local_holo_ext {f : ℝ → ℂ} {x : ℝ} (hf : AnalyticAt ℝ f x) :
    ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball (x : ℂ) r) ∧
      ∀ y : ℝ, |y - x| < r → g y = f y := by
  obtain ⟨p, R, hp⟩ := hf
  obtain ⟨ρ, hρ0, hρR⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hp.r_pos
  have hρp : (ρ : ℝ≥0∞) < p.radius := hρR.trans_le hp.r_le
  set q : FormalMultilinearSeries ℂ ℂ ℂ :=
    FormalMultilinearSeries.ofScalars ℂ (fun n ↦ p.coeff n) with hqdef
  obtain ⟨C, -, hC⟩ := p.norm_mul_pow_le_of_lt_radius hρp
  have hq : (ρ : ℝ≥0∞) ≤ q.radius := q.le_radius_of_bound C fun n ↦ by
    rw [hqdef, FormalMultilinearSeries.ofScalars_norm, ← p.norm_apply_eq_norm_coef]; exact hC n
  have hρ0' : (0 : ℝ≥0∞) < ρ := by exact_mod_cast hρ0
  have hq0 : 0 < q.radius := lt_of_lt_of_le hρ0' hq
  have hs := q.hasFPowerSeriesOnBall hq0
  refine ⟨ρ, by exact_mod_cast hρ0, fun z ↦ q.sum (z - x), ?_, ?_⟩
  · intro z hz
    have hz' : z - x ∈ Metric.eball (0 : ℂ) q.radius := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hq
      rw [mem_ball, dist_eq_norm] at hz
      have : (‖z - x‖₊ : ℝ≥0∞) < ρ := by exact_mod_cast hz
      exact this
    have ha := hs.analyticAt_of_mem hz'
    exact (DifferentiableAt.comp (g := q.sum) (f := fun z : ℂ ↦ z - x) z ha.differentiableAt
      (by fun_prop)).differentiableWithinAt
  · intro y hy
    have hy' : y - x ∈ Metric.eball (0 : ℝ) R := by
      rw [Metric.mem_eball, edist_zero_right]
      refine lt_of_lt_of_le ?_ hρR.le
      have : ‖y - x‖₊ < ρ := by
        rw [← NNReal.coe_lt_coe, coe_nnNorm, Real.norm_eq_abs]; exact hy
      exact_mod_cast this
    have h1 := hp.sum hy'
    rw [add_sub_cancel] at h1
    rw [h1]; simp only [FormalMultilinearSeries.sum]
    refine tsum_congr fun n ↦ ?_
    rw [hqdef, FormalMultilinearSeries.ofScalars_apply_eq, p.apply_eq_pow_smul_coeff,
      smul_eq_mul, Complex.real_smul]
    push_cast; ring

/-- The thickening of a real interval in `ℂ` is convex. -/
lemma convex_thickening_Icc (a b δ : ℝ) :
    Convex ℝ (thickening δ ((fun x : ℝ ↦ (x : ℂ)) '' Icc a b)) :=
  ((convex_Icc a b).linear_image Complex.ofRealCLM.toLinearMap).thickening δ

lemma isCompact_image_Icc (a b : ℝ) : IsCompact ((fun x : ℝ ↦ (x : ℂ)) '' Icc a b) :=
  isCompact_Icc.image continuous_ofReal

/-- Holomorphic extension of a function analytic on a compact real interval to a thickening. -/
theorem exists_holo_ext_Icc {f : ℝ → ℂ} {a b : ℝ} (hf : ∀ x ∈ Icc a b, AnalyticAt ℝ f x) :
    ∃ δ > 0, ∃ g : ℂ → ℂ,
      DifferentiableOn ℂ g (thickening δ ((fun x : ℝ ↦ (x : ℂ)) '' Icc a b)) ∧
      ∀ x ∈ Icc a b, g x = f x := by
  set K : Set ℂ := (fun x : ℝ ↦ (x : ℂ)) '' Icc a b
  have hloc : ∀ i : Icc a b, ∃ r > 0, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball ((i : ℝ) : ℂ) r) ∧
      ∀ y : ℝ, |y - i| < r → g y = f y := fun i ↦ exists_local_holo_ext (hf i i.2)
  choose r hr gi hgi hgf using hloc
  have hcov : K ⊆ ⋃ i : Icc a b, ball ((i : ℝ) : ℂ) (r i) := by
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr _)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (isCompact_image_Icc a b)
    (fun _ ↦ isOpen_ball) hcov
  set P : ℂ → Prop := fun z ↦ ∃ i : Icc a b, ∃ k ∈ K, z ∈ ball k δ ∧
    ball k δ ⊆ ball ((i : ℝ) : ℂ) (r i)
  classical
  set G : ℂ → ℂ := fun z ↦ if h : P z then gi (Classical.choose h) z else 0
  -- `G z` is given by a local extension at a disc containing `z`
  have hGspec : ∀ z, P z → ∃ i : Icc a b, z ∈ ball ((i : ℝ) : ℂ) (r i) ∧ G z = gi i z := by
    intro z hz
    refine ⟨Classical.choose hz, ?_, by simp only [G, hz, dite_true]⟩
    obtain ⟨k, -, hzk, hsub⟩ := Classical.choose_spec hz
    exact hsub hzk
  -- two local extensions agree where both are defined
  have hagree : ∀ (i j : Icc a b) (z : ℂ), z ∈ ball ((i : ℝ) : ℂ) (r i) →
      z ∈ ball ((j : ℝ) : ℂ) (r j) → gi i z = gi j z := by
    intro i j z hzi hzj
    set W := ball ((i : ℝ) : ℂ) (r i) ∩ ball ((j : ℝ) : ℂ) (r j)
    have hWo : IsOpen W := isOpen_ball.inter isOpen_ball
    have hre : ∀ (c : ℝ) (ρ : ℝ), z ∈ ball (c : ℂ) ρ → (z.re : ℂ) ∈ ball (c : ℂ) ρ := by
      intro c ρ hz
      rw [mem_ball, dist_eq_norm] at hz ⊢
      refine lt_of_le_of_lt ?_ hz
      rw [show (z.re : ℂ) - c = ((z.re - c : ℝ) : ℂ) by push_cast; ring, norm_real,
        Real.norm_eq_abs]
      have := abs_re_le_norm (z - c)
      simpa using this
    have hc : (z.re : ℂ) ∈ W := ⟨hre _ _ hzi, hre _ _ hzj⟩
    obtain ⟨ε, hε, hεW⟩ := Metric.isOpen_iff.1 hWo _ hc
    refine eqOn_of_eq_real hWo ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected
      ((hgi i).mono inter_subset_left) ((hgi j).mono inter_subset_right) hc hε
      (fun y hy1 hy2 ↦ ?_) ⟨hzi, hzj⟩
    have hyW : (y : ℂ) ∈ W := hεW (by
      rw [mem_ball, dist_eq_norm, show (y : ℂ) - z.re = ((y - z.re : ℝ) : ℂ) by push_cast; ring,
        norm_real, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith)
    have h1 : |y - (i : ℝ)| < r i := by
      have := hyW.1
      rwa [mem_ball, dist_eq_norm, show (y : ℂ) - ((i : ℝ) : ℂ) = ((y - i : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_eq_abs] at this
    have h2 : |y - (j : ℝ)| < r j := by
      have := hyW.2
      rwa [mem_ball, dist_eq_norm, show (y : ℂ) - ((j : ℝ) : ℂ) = ((y - j : ℝ) : ℂ) by
        push_cast; ring, norm_real, Real.norm_eq_abs] at this
    rw [hgf i y h1, hgf j y h2]
  refine ⟨δ, hδ, G, fun z0 hz0 ↦ ?_, fun x hx ↦ ?_⟩
  · obtain ⟨k0, hk0, hzk0⟩ := mem_thickening_iff.1 hz0
    obtain ⟨i0, hsub0⟩ := hleb k0 hk0
    have hz0b : z0 ∈ ball k0 δ := by rw [mem_ball]; exact hzk0
    have hloc : ∀ z ∈ ball k0 δ, G z = gi i0 z := by
      intro z hz
      obtain ⟨i, hzi, hG⟩ := hGspec z ⟨i0, k0, hk0, hz, hsub0⟩
      rw [hG, hagree i i0 z hzi (hsub0 hz)]
    have hev : G =ᶠ[𝓝 z0] gi i0 :=
      eventually_of_mem (isOpen_ball.mem_nhds hz0b) hloc
    exact (hev.differentiableAt_iff.2 ((hgi i0 _ (hsub0 hz0b)).differentiableAt
      (isOpen_ball.mem_nhds (hsub0 hz0b)))).differentiableWithinAt
  · have hk : (x : ℂ) ∈ K := ⟨x, hx, rfl⟩
    obtain ⟨i0, hsub0⟩ := hleb _ hk
    obtain ⟨i, hzi, hG⟩ := hGspec x ⟨i0, x, hk, mem_ball_self hδ, hsub0⟩
    rw [hG]
    refine hgf i x ?_
    rwa [mem_ball, dist_eq_norm, show (x : ℂ) - ((i : ℝ) : ℂ) = ((x - i : ℝ) : ℂ) by
      push_cast; ring, norm_real, Real.norm_eq_abs] at hzi

end QSeries.Analytic
