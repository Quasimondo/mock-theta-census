module

public import QSeries.Borel.Basic
public import QSeries.Borel.SokalSector
public import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Tactic

/-!
# Difference of two ray Laplace transforms that agree with one holomorphic function near `0`

`laplaceRay_sub_le`: let `g` be holomorphic on the disc `|ξ| < R`, `0 < R' < R`, `ψ₁ ≤ ψ₂`, and
let `B₁`, `B₂` be continuous along the rays `e^{iψ_k}[0, ∞)`, equal to `g` on `e^{iψ_k}[0, R']`,
with `|B_k(e^{iψ_k}t)| ≤ Ke^{ct}` (`c ≥ 0`). If `Re(e^{is}/z) ≥ a > c` for `s ∈ [ψ₁, ψ₂]` and
`|g| ≤ M` on the arc `R'e^{i[ψ₁, ψ₂]}`, then
`|L_{ψ₂}B₂(z) − L_{ψ₁}B₁(z)| ≤ (R'(ψ₂ − ψ₁)M + 2K/(a − c))·e^{−(a − c)R'}`
(Cauchy's theorem on the sector through a primitive of `g(ξ)e^{−ξ/z}` on the disc).

`eq_on_ray_of_hasSum`: a function holomorphic on a rotated strip and one holomorphic on a disc,
both sums of the same power series near `0`, agree on the ray segment inside the disc.
-/

@[expose] public section

open Complex Set MeasureTheory Metric

noncomputable section

namespace QSeries.Borel

lemma laplaceRay_split {ψ R' c K : ℝ} {B : ℂ → ℂ} {z : ℂ} (hR' : 0 ≤ R')
    (hc : ContinuousOn (fun t : ℝ => B (cexp (ψ * I) * t)) (Ici 0))
    (hB : ∀ t : ℝ, 0 ≤ t → ‖B (cexp (ψ * I) * t)‖ ≤ K * Real.exp (c * t))
    (hz : c < (cexp (ψ * I) / z).re) :
    laplaceRay ψ B z =
      (∫ t in (0 : ℝ)..R', cexp (-(cexp (ψ * I) * t / z)) * B (cexp (ψ * I) * t) * cexp (ψ * I)) +
      ∫ t in Ioi R', cexp (-(cexp (ψ * I) * t / z)) * B (cexp (ψ * I) * t) * cexp (ψ * I) := by
  have hi := integrableOn_laplaceRay hc hB hz
  rw [laplaceRay, ← Ioc_union_Ioi_eq_Ioi hR', setIntegral_union Ioc_disjoint_Ioi_same
    measurableSet_Ioi (hi.mono_set (Ioc_subset_Ioi_self)) (hi.mono_set (Ioi_subset_Ioi hR')),
    intervalIntegral.integral_of_le hR']

lemma norm_laplaceRay_tail_le {ψ R' c K a : ℝ} {B : ℂ → ℂ} {z : ℂ}
    (hB : ∀ t : ℝ, 0 ≤ t → ‖B (cexp (ψ * I) * t)‖ ≤ K * Real.exp (c * t))
    (hac : c < a) (ha : a ≤ (cexp (ψ * I) / z).re) (hR' : 0 ≤ R') :
    ‖∫ t in Ioi R', cexp (-(cexp (ψ * I) * t / z)) * B (cexp (ψ * I) * t) * cexp (ψ * I)‖ ≤
      K / (a - c) * Real.exp (-((a - c) * R')) := by
  have hneg : -(a - c) < 0 := by linarith
  have hg := (integrableOn_exp_mul_Ioi hneg R').const_mul K
  refine (norm_integral_le_of_norm_le hg ((ae_restrict_iff' measurableSet_Ioi).2
    (Filter.Eventually.of_forall fun t ht => ?_))).trans ?_
  · have ht0 : 0 ≤ t := hR'.trans (le_of_lt ht)
    rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp]
    have hre : (-(cexp (ψ * I) * t / z)).re = -(t * (cexp (ψ * I) / z).re) := by
      rw [neg_re, mul_div_right_comm, mul_comm, re_ofReal_mul]
    rw [hre]
    calc Real.exp (-(t * (cexp (ψ * I) / z).re)) * ‖B (cexp (ψ * I) * t)‖
        ≤ Real.exp (-(t * a)) * (K * Real.exp (c * t)) := by
          gcongr
          · exact hB t ht0
      _ = K * Real.exp (-(a - c) * t) := by
          rw [mul_comm (Real.exp _), mul_assoc, ← Real.exp_add]; congr 2; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi hneg]
    have : -Real.exp (-(a - c) * R') / -(a - c) = Real.exp (-((a - c) * R')) / (a - c) := by
      rw [neg_div_neg_eq, neg_mul]
    rw [this]; ring_nf; exact le_rfl

/-- The part `∫₀^{R'}` along the ray through a primitive `H` of `h` on the disc. -/
lemma laplaceRay_head_eq {ψ R R' : ℝ} {B h H : ℂ → ℂ} {z : ℂ} (hR' : 0 ≤ R') (hRR : R' < R)
    (hH : ∀ ξ ∈ ball (0 : ℂ) R, HasDerivAt H (h ξ) ξ)
    (hh : ∀ x ∈ Icc (0 : ℝ) R', h (cexp (ψ * I) * x) =
      cexp (-(cexp (ψ * I) * x / z)) * B (cexp (ψ * I) * x))
    (hc : ContinuousOn (fun t : ℝ => B (cexp (ψ * I) * t)) (Ici 0)) :
    (∫ t in (0 : ℝ)..R', cexp (-(cexp (ψ * I) * t / z)) * B (cexp (ψ * I) * t) * cexp (ψ * I)) =
      H (cexp (ψ * I) * R') - H (cexp (ψ * I) * (0 : ℝ)) := by
  have hmem : ∀ x ∈ uIcc (0 : ℝ) R', cexp (ψ * I) * x ∈ ball (0 : ℂ) R := by
    intro x hx
    rw [uIcc_of_le hR'] at hx
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
      Real.norm_of_nonneg hx.1]
    linarith [hx.2]
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ => H (cexp (ψ * I) * t))
    (fun x hx => ?_) ?_
  · have h1 : HasDerivAt (fun t : ℝ => cexp (ψ * I) * (t : ℂ)) (cexp (ψ * I)) x := by
      simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.const_mul (cexp (ψ * I))
    have h2 := (hH _ (hmem x hx)).comp x h1
    rw [hh x (by rwa [uIcc_of_le hR'] at hx)] at h2
    simp only [Function.comp_def] at h2
    convert h2 using 1
  · refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hR']
    refine ContinuousOn.mul (ContinuousOn.mul ?_ (hc.mono Icc_subset_Ici_self)) continuousOn_const
    exact (Continuous.cexp (by fun_prop)).continuousOn

/-- **Difference of two ray Laplace transforms** agreeing with a holomorphic `g` near `0`. -/
theorem laplaceRay_sub_le {g B₁ B₂ : ℂ → ℂ} {R R' ψ₁ ψ₂ K c M a : ℝ} {z : ℂ}
    (hR' : 0 < R') (hRR : R' < R) (hψ : ψ₁ ≤ ψ₂)
    (hg : DifferentiableOn ℂ g (ball 0 R))
    (hM : ∀ s ∈ Icc ψ₁ ψ₂, ‖g (cexp (s * I) * R')‖ ≤ M)
    (h1 : ∀ t ∈ Icc (0 : ℝ) R', B₁ (cexp (ψ₁ * I) * t) = g (cexp (ψ₁ * I) * t))
    (h2 : ∀ t ∈ Icc (0 : ℝ) R', B₂ (cexp (ψ₂ * I) * t) = g (cexp (ψ₂ * I) * t))
    (hc1 : ContinuousOn (fun t : ℝ => B₁ (cexp (ψ₁ * I) * t)) (Ici 0))
    (hc2 : ContinuousOn (fun t : ℝ => B₂ (cexp (ψ₂ * I) * t)) (Ici 0))
    (hK1 : ∀ t : ℝ, 0 ≤ t → ‖B₁ (cexp (ψ₁ * I) * t)‖ ≤ K * Real.exp (c * t))
    (hK2 : ∀ t : ℝ, 0 ≤ t → ‖B₂ (cexp (ψ₂ * I) * t)‖ ≤ K * Real.exp (c * t))
    (hc0 : 0 ≤ c) (hac : c < a) (ha : ∀ s ∈ Icc ψ₁ ψ₂, a ≤ (cexp (s * I) / z).re) :
    ‖laplaceRay ψ₂ B₂ z - laplaceRay ψ₁ B₁ z‖ ≤
      (R' * (ψ₂ - ψ₁) * M + 2 * (K / (a - c))) * Real.exp (-((a - c) * R')) := by
  have ha1 := ha ψ₁ ⟨le_rfl, hψ⟩
  have ha2 := ha ψ₂ ⟨hψ, le_rfl⟩
  have hd : DifferentiableOn ℂ (fun ξ => cexp (-(ξ / z)) * g ξ) (ball 0 R) :=
    ((Differentiable.cexp (by fun_prop)).differentiableOn).mul hg
  obtain ⟨H, hH⟩ := hd.isExactOn_ball
  -- the heads
  have hd1 := laplaceRay_head_eq (B := B₁) (ψ := ψ₁) (z := z) hR'.le hRR hH
    (fun x hx => by rw [h1 x hx]) hc1
  have hd2 := laplaceRay_head_eq (B := B₂) (ψ := ψ₂) (z := z) hR'.le hRR hH
    (fun x hx => by rw [h2 x hx]) hc2
  -- the tails
  have ht1 := norm_laplaceRay_tail_le hK1 hac ha1 hR'.le
  have ht2 := norm_laplaceRay_tail_le hK2 hac ha2 hR'.le
  -- the arc
  have harc : ‖H (cexp (ψ₂ * I) * R') - H (cexp (ψ₁ * I) * R')‖ ≤
      M * Real.exp (-(a * R')) * R' * (ψ₂ - ψ₁) := by
    have hmem : ∀ s : ℝ, cexp (s * I) * R' ∈ ball (0 : ℂ) R := fun s => by
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hR'.le]
      exact hRR
    have hder : ∀ s : ℝ, HasDerivAt (fun s : ℝ => H (cexp (s * I) * R'))
        (cexp (-(cexp (s * I) * R' / z)) * g (cexp (s * I) * R') * (I * cexp (s * I) * R')) s := by
      intro s
      have e1 : HasDerivAt (fun s : ℝ => cexp (s * I) * (R' : ℂ)) (I * cexp (s * I) * R') s := by
        have h0 : HasDerivAt (fun s : ℝ => (s : ℂ) * I) I s := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).mul_const I
        convert (h0.cexp.mul_const (R' : ℂ)) using 1
        ring
      exact (hH _ (hmem s)).comp s e1
    have hb := norm_image_sub_le_of_norm_deriv_le_segment' (a := ψ₁) (b := ψ₂)
      (f := fun s : ℝ => H (cexp (s * I) * R'))
      (fun s _ => (hder s).hasDerivWithinAt) (C := M * Real.exp (-(a * R')) * R') (fun s hs => by
        rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_I, Complex.norm_exp_ofReal_mul_I,
          Complex.norm_real, Real.norm_of_nonneg hR'.le, Complex.norm_exp]
        have hre : (-(cexp (s * I) * R' / z)).re = -(R' * (cexp (s * I) / z).re) := by
          rw [neg_re, mul_div_right_comm, mul_comm, re_ofReal_mul]
        rw [hre]
        have hs' : s ∈ Icc ψ₁ ψ₂ := Ico_subset_Icc_self hs
        have e2 : Real.exp (-(R' * (cexp (s * I) / z).re)) ≤ Real.exp (-(a * R')) := by
          exact Real.exp_le_exp.2 (by nlinarith [ha s hs', hR'])
        have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM s hs')
        calc Real.exp (-(R' * (cexp (s * I) / z).re)) * ‖g (cexp (s * I) * R')‖ * (1 * 1 * R')
            ≤ Real.exp (-(a * R')) * M * (1 * 1 * R') := by
              gcongr
              exact hM s hs'
          _ = M * Real.exp (-(a * R')) * R' := by ring) ψ₂ ⟨hψ, le_rfl⟩
    simpa using hb
  rw [laplaceRay_split hR'.le hc2 hK2 (by linarith), laplaceRay_split hR'.le hc1 hK1
    (by linarith), hd1, hd2]
  have e : H (cexp (ψ₂ * I) * R') - H (cexp (ψ₂ * I) * ((0 : ℝ) : ℂ)) +
      (∫ t in Ioi R', cexp (-(cexp (ψ₂ * I) * t / z)) * B₂ (cexp (ψ₂ * I) * t) * cexp (ψ₂ * I)) -
      (H (cexp (ψ₁ * I) * R') - H (cexp (ψ₁ * I) * ((0 : ℝ) : ℂ)) +
      ∫ t in Ioi R', cexp (-(cexp (ψ₁ * I) * t / z)) * B₁ (cexp (ψ₁ * I) * t) * cexp (ψ₁ * I)) =
      (H (cexp (ψ₂ * I) * R') - H (cexp (ψ₁ * I) * R')) +
      (∫ t in Ioi R', cexp (-(cexp (ψ₂ * I) * t / z)) * B₂ (cexp (ψ₂ * I) * t) * cexp (ψ₂ * I)) -
      ∫ t in Ioi R', cexp (-(cexp (ψ₁ * I) * t / z)) * B₁ (cexp (ψ₁ * I) * t) * cexp (ψ₁ * I) := by
    simp only [ofReal_zero, mul_zero]; ring
  rw [e]
  have hexp : Real.exp (-(a * R')) ≤ Real.exp (-((a - c) * R')) := by
    gcongr; nlinarith
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ψ₁ ⟨le_rfl, hψ⟩)
  have hA : M * Real.exp (-(a * R')) * R' * (ψ₂ - ψ₁) ≤
      R' * (ψ₂ - ψ₁) * M * Real.exp (-((a - c) * R')) := by
    have : 0 ≤ R' * (ψ₂ - ψ₁) * M := by
      have := sub_nonneg.2 hψ; positivity
    nlinarith
  calc _ ≤ ‖H (cexp (ψ₂ * I) * R') - H (cexp (ψ₁ * I) * R')‖ +
        ‖∫ t in Ioi R', cexp (-(cexp (ψ₂ * I) * t / z)) * B₂ (cexp (ψ₂ * I) * t) * cexp (ψ₂ * I)‖ +
        ‖∫ t in Ioi R', cexp (-(cexp (ψ₁ * I) * t / z)) * B₁ (cexp (ψ₁ * I) * t) *
          cexp (ψ₁ * I)‖ := norm_sub_le_of_le (norm_add_le _ _) le_rfl
    _ ≤ _ := by nlinarith

/-- Two holomorphic functions, on a rotated strip and on a disc, that are sums of the same power
series near `0` agree on the ray segment `e^{iψ}[0, R)`. -/
theorem eq_on_ray_of_hasSum {a : ℕ → ℂ} {B g : ℂ → ℂ} {ψ ρ R r : ℝ} (hρ : 0 < ρ) (hR : 0 < R)
    (hB : DifferentiableOn ℂ B {ξ : ℂ | cexp (-(ψ * I)) * ξ ∈ borelStrip ρ})
    (hg : DifferentiableOn ℂ g (ball 0 R)) (hr : 0 < r)
    (hBs : ∀ ξ ∈ ball (0 : ℂ) r, HasSum (fun k => a k * ξ ^ k / (k.factorial : ℂ)) (B ξ))
    (hgs : ∀ ξ ∈ ball (0 : ℂ) r, HasSum (fun k => a k * ξ ^ k / (k.factorial : ℂ)) (g ξ))
    {t : ℝ} (ht0 : 0 ≤ t) (htR : t < R) :
    B (cexp (ψ * I) * t) = g (cexp (ψ * I) * t) := by
  set U := ball (0 : ℂ) R ∩ {ξ : ℂ | cexp (-(ψ * I)) * ξ ∈ borelStrip ρ}
  have hU : IsOpen U := isOpen_ball.inter (isOpen_rot_borelStrip ψ ρ)
  have hUc : Convex ℝ U := (convex_ball 0 R).inter (convex_rot_borelStrip ψ ρ)
  have hmem : ∀ s : ℝ, 0 ≤ s → s < R → cexp (ψ * I) * s ∈ U := by
    intro s hs0 hsR
    refine ⟨?_, ⟨s, hs0, ?_⟩⟩
    · rw [mem_ball_zero_iff, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hs0]; exact hsR
    · rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul, sub_self,
        norm_zero]; exact hρ
  have h0 : (0 : ℂ) ∈ U := by simpa using hmem 0 le_rfl hR
  have hBa := (hB.mono inter_subset_right).analyticOnNhd hU
  have hga := (hg.mono inter_subset_left).analyticOnNhd hU
  have hev : B =ᶠ[nhds (0 : ℂ)] g :=
    Filter.eventuallyEq_of_mem (ball_mem_nhds 0 hr) fun ξ hξ => (hBs ξ hξ).unique (hgs ξ hξ)
  exact hBa.eqOn_of_preconnected_of_eventuallyEq hga hUc.isPreconnected h0 hev (hmem t ht0 htR)

end QSeries.Borel
