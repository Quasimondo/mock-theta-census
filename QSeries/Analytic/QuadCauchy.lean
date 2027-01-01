module

public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Complex.RemovableSingularity
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic

/-!
# Cauchy's theorem on quadrilaterals and the residue theorem on parallelograms

`segInt h a c = ∫₀¹ h(a + t(c − a))(c − a) dt` is the integral of `h` along the segment from `a`
to `c`.

* `segInt_quad`: **Cauchy's theorem for a bilinear patch.** If `h` is complex differentiable at
  every point of the bilinear patch `φ(s, t) = P₀ + s(P₁ − P₀) + t(P₃ − P₀) + stK`,
  `K = P₂ − P₁ − P₃ + P₀`, `0 ≤ s, t ≤ 1` (for a convex quadrilateral: of the closed
  quadrilateral), then the two paths `P₀ → P₁ → P₂` and `P₀ → P₃ → P₂` give the same integral.
  The proof is the divergence theorem in the coordinates `(s, t)` (as Mathlib's proof for
  rectangles), applied to `(h∘φ·∂_tφ, −h∘φ·∂_sφ)`, whose divergence vanishes.
* `pgramInt_inv_sub`: for the parallelogram with corners `y₀`, `y₀ + Se₁`, `y₀ + Se₁ + Te₂`,
  `y₀ + Te₂`, `Im(e₂/e₁) > 0`, and a point `p` inside, the boundary integral of `1/(y − p)` is
  `2πi`, by the principal logarithm on each side.
* `pgramInt_div_eq_sum_residues`: **the residue theorem for simple zeros on a parallelogram.**
  For `G`, `D` entire, if the zeros of `D` in the closed parallelogram form a finite set `Z` of
  interior points where `D' ≠ 0`, the boundary integral of `G/D` is `2πi Σ_{z ∈ Z} G(z)/D'(z)`.
  The function `G/D − Σ_z (G(z)/D'(z))/(y − z)` has removable singularities at `Z`
  (Mathlib's `differentiableOn_update_limUnder_of_isLittleO`).
-/

@[expose] public section

namespace QSeries.Analytic

open Complex Set Filter Topology MeasureTheory Metric
open scoped Interval Real

/-- The integral of `h` along the segment from `a` to `c`. -/
noncomputable def segInt (h : ℂ → ℂ) (a c : ℂ) : ℂ :=
  ∫ t in (0 : ℝ)..1, h (a + t * (c - a)) * (c - a)

/-- The bilinear patch with corners `P₀, P₁, P₂, P₃`. -/
def quadPatch (P₀ P₁ P₂ P₃ : ℂ) (p : ℝ × ℝ) : ℂ :=
  P₀ + p.1 * (P₁ - P₀) + p.2 * (P₃ - P₀) + p.1 * p.2 * (P₂ - P₁ - P₃ + P₀)

lemma differentiable_quadPatch (P₀ P₁ P₂ P₃ : ℂ) : Differentiable ℝ (quadPatch P₀ P₁ P₂ P₃) := by
  unfold quadPatch
  fun_prop

lemma hasDerivAt_affine (c₀ c₁ : ℂ) (s : ℝ) :
    HasDerivAt (fun s : ℝ ↦ c₀ + (s : ℂ) * c₁) c₁ s := by
  simpa using ((hasDerivAt_id s).ofReal_comp.mul_const c₁).const_add c₀

/-- `t ↦ h(c₀ + tc₁)·(d₀ + td₁)` has derivative `h'(c₀ + tc₁)c₁(d₀ + td₁) + h(c₀ + tc₁)d₁`. -/
lemma hasDerivAt_comp_affine_mul {h : ℂ → ℂ} (c₀ c₁ d₀ d₁ : ℂ) {s : ℝ}
    (hh : DifferentiableAt ℂ h (c₀ + (s : ℂ) * c₁)) :
    HasDerivAt (fun s : ℝ ↦ h (c₀ + (s : ℂ) * c₁) * (d₀ + (s : ℂ) * d₁))
      (deriv h (c₀ + (s : ℂ) * c₁) * c₁ * (d₀ + (s : ℂ) * d₁) +
        h (c₀ + (s : ℂ) * c₁) * d₁) s :=
  (hh.hasDerivAt.comp s (hasDerivAt_affine c₀ c₁ s)).mul (hasDerivAt_affine d₀ d₁ s)

/-- **Cauchy's theorem for a bilinear patch**: if `h` is complex differentiable at every point of
the patch `φ([0,1]²)`, the paths `P₀ → P₁ → P₂` and `P₀ → P₃ → P₂` give the same integral. -/
theorem segInt_quad {h : ℂ → ℂ} {P₀ P₁ P₂ P₃ : ℂ}
    (hd : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, DifferentiableAt ℂ h (quadPatch P₀ P₁ P₂ P₃ p)) :
    segInt h P₀ P₁ + segInt h P₁ P₂ = segInt h P₀ P₃ + segInt h P₃ P₂ := by
  set φ := quadPatch P₀ P₁ P₂ P₃ with hφ
  set A := P₁ - P₀
  set B := P₃ - P₀
  set K := P₂ - P₁ - P₃ + P₀
  set f : ℝ × ℝ → ℂ := fun p ↦ h (φ p) * (B + p.1 * K) with hf
  set g : ℝ × ℝ → ℂ := fun p ↦ -(h (φ p) * (A + p.2 * K)) with hg
  have hφd := differentiable_quadPatch P₀ P₁ P₂ P₃
  have hhφ : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, DifferentiableAt ℝ (fun p ↦ h (φ p)) p := fun p hp ↦
    ((hd p hp).restrictScalars ℝ).comp p (hφd p)
  have hfd : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, DifferentiableAt ℝ f p := fun p hp ↦
    (hhφ p hp).mul (by fun_prop)
  have hgd : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, DifferentiableAt ℝ g p := fun p hp ↦
    ((hhφ p hp).mul (by fun_prop)).neg
  -- the divergence vanishes
  have key : ∀ p ∈ Icc (0 : ℝ × ℝ) 1, fderiv ℝ f p (1, 0) + fderiv ℝ g p (0, 1) = 0 := by
    intro p hp
    have e1 : ∀ s : ℝ, φ (s, p.2) = (P₀ + p.2 * B) + (s : ℂ) * (A + p.2 * K) := fun s ↦ by
      simp only [hφ, quadPatch, A, B, K]; ring
    have e2 : ∀ t : ℝ, φ (p.1, t) = (P₀ + p.1 * A) + (t : ℂ) * (B + p.1 * K) := fun t ↦ by
      simp only [hφ, quadPatch, A, B, K]; ring
    have hl1 : HasDerivAt (fun s : ℝ ↦ (s, p.2)) ((1 : ℝ), (0 : ℝ)) p.1 :=
      (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
    have hl2 : HasDerivAt (fun t : ℝ ↦ (p.1, t)) ((0 : ℝ), (1 : ℝ)) p.2 :=
      (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
    have d1 := (hfd p hp).hasFDerivAt.comp_hasDerivAt (x := p.1) hl1
    have d2 := (hgd p hp).hasFDerivAt.comp_hasDerivAt (x := p.2) hl2
    have hp0 : DifferentiableAt ℂ h ((P₀ + p.2 * B) + (p.1 : ℂ) * (A + p.2 * K)) := by
      rw [← e1]; exact hd p hp
    have hp0' : DifferentiableAt ℂ h ((P₀ + p.1 * A) + (p.2 : ℂ) * (B + p.1 * K)) := by
      rw [← e2]; exact hd p hp
    have c1 := hasDerivAt_comp_affine_mul _ _ B K hp0
    have c2 := (hasDerivAt_comp_affine_mul _ _ A K hp0').neg
    have u1 : fderiv ℝ f p (1, 0) = deriv h ((P₀ + p.2 * B) + (p.1 : ℂ) * (A + p.2 * K)) *
        (A + p.2 * K) * (B + p.1 * K) + h ((P₀ + p.2 * B) + (p.1 : ℂ) * (A + p.2 * K)) * K := by
      refine d1.unique (c1.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
      simp only [Function.comp, hf, e1]
    have u2 : fderiv ℝ g p (0, 1) = -(deriv h ((P₀ + p.1 * A) + (p.2 : ℂ) * (B + p.1 * K)) *
        (B + p.1 * K) * (A + p.2 * K) + h ((P₀ + p.1 * A) + (p.2 : ℂ) * (B + p.1 * K)) * K) := by
      refine d2.unique (c2.congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_))
      simp only [Function.comp, hg, e2, Pi.neg_apply]
    have e3 : (P₀ + p.2 * B) + (p.1 : ℂ) * (A + p.2 * K) =
        (P₀ + p.1 * A) + (p.2 : ℂ) * (B + p.1 * K) := by ring
    rw [u1, u2, e3]; ring
  have hsub : Ioo (0 : ℝ × ℝ).1 (1 : ℝ × ℝ).1 ×ˢ Ioo (0 : ℝ × ℝ).2 (1 : ℝ × ℝ).2 \ ∅ ⊆
      Icc (0 : ℝ × ℝ) 1 := by
    rintro ⟨a, c⟩ ⟨⟨⟨ha0, ha1⟩, hc0, hc1⟩, -⟩
    exact ⟨⟨ha0.le, hc0.le⟩, ha1.le, hc1.le⟩
  have hdiv := integral_divergence_prod_Icc_of_hasFDerivAt_off_countable_of_le f g
    (fderiv ℝ f) (fderiv ℝ g) 0 1 zero_le_one ∅ countable_empty
    (fun p hp ↦ (hfd p hp).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hgd p hp).continuousAt.continuousWithinAt)
    (fun p hp ↦ (hfd p (hsub hp)).hasFDerivAt) (fun p hp ↦ (hgd p (hsub hp)).hasFDerivAt)
    (integrableOn_zero.congr_fun (fun p hp ↦ (key p hp).symm) measurableSet_Icc)
  rw [setIntegral_congr_fun measurableSet_Icc key, integral_zero] at hdiv
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one, hf, hg,
    intervalIntegral.integral_neg] at hdiv
  have s1 : segInt h P₃ P₂ = ∫ x in (0 : ℝ)..1, h (φ (x, 1)) * (A + 1 * K) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hφ, quadPatch, A, K]; push_cast; ring_nf
  have s2 : segInt h P₀ P₁ = ∫ x in (0 : ℝ)..1, h (φ (x, 0)) * (A + 0 * K) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hφ, quadPatch, A, K]; push_cast; ring_nf
  have s3 : segInt h P₁ P₂ = ∫ y in (0 : ℝ)..1, h (φ (1, y)) * (B + 1 * K) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hφ, quadPatch, B, K]; push_cast; ring_nf
  have s4 : segInt h P₀ P₃ = ∫ y in (0 : ℝ)..1, h (φ (0, y)) * (B + 0 * K) := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [hφ, quadPatch, B, K]; push_cast; ring_nf
  push_cast at hdiv
  simp only [zero_mul, one_mul, add_zero] at hdiv s1 s2 s3 s4
  rw [s1, s2, s3, s4]
  linear_combination -hdiv

/-- `segInt h a (a + Se) = ∫₀^S h(a + σe)·e dσ`. -/
lemma segInt_add_mul (h : ℂ → ℂ) (a e : ℂ) (S : ℝ) :
    segInt h a (a + S * e) = ∫ σ in (0 : ℝ)..S, h (a + σ * e) * e := by
  have := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun σ : ℝ ↦ h (a + σ * e) * e) S
  simp only [mul_zero, mul_one] at this
  rw [← this, segInt, Complex.real_smul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  simp only [add_sub_cancel_left]; push_cast; ring_nf

/-- `‖segInt h a c‖ ≤ B‖c − a‖` when `‖h‖ ≤ B` on the segment. -/
lemma norm_segInt_le {h : ℂ → ℂ} {a c : ℂ} {B : ℝ}
    (hB : ∀ t ∈ Icc (0 : ℝ) 1, ‖h (a + t * (c - a))‖ ≤ B) : ‖segInt h a c‖ ≤ B * ‖c - a‖ := by
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := 1)
    (f := fun t : ℝ ↦ h (a + t * (c - a)) * (c - a)) (C := B * ‖c - a‖) fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB t ⟨ht.1.le, ht.2⟩) (norm_nonneg _)
  simpa [segInt] using this

/-! ### Parallelograms -/

/-- The boundary integral of the parallelogram with corners `y₀`, `y₀ + Se₁`, `y₀ + Se₁ + Te₂`,
`y₀ + Te₂`: the path `y₀ → y₀ + Se₁ → y₀ + Se₁ + Te₂` minus the path through `y₀ + Te₂`. For
`Im(e₂/e₁) > 0` this is the positively oriented boundary. -/
noncomputable def pgramInt (h : ℂ → ℂ) (y₀ e₁ e₂ : ℂ) (S T : ℝ) : ℂ :=
  segInt h y₀ (y₀ + S * e₁) + segInt h (y₀ + S * e₁) (y₀ + S * e₁ + T * e₂) -
    (segInt h y₀ (y₀ + T * e₂) + segInt h (y₀ + T * e₂) (y₀ + S * e₁ + T * e₂))

/-- **Cauchy's theorem for a parallelogram.** -/
theorem pgramInt_eq_zero {h : ℂ → ℂ} {y₀ e₁ e₂ : ℂ} {S T : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, DifferentiableAt ℂ h (y₀ + s * e₁ + t * e₂)) :
    pgramInt h y₀ e₁ e₂ S T = 0 := by
  rw [pgramInt, segInt_quad (P₀ := y₀) (P₁ := y₀ + S * e₁) (P₂ := y₀ + S * e₁ + T * e₂)
    (P₃ := y₀ + T * e₂), sub_self]
  rintro ⟨a, c⟩ ⟨⟨ha0, hc0⟩, ha1, hc1⟩
  simp only [Prod.fst_zero, Prod.snd_zero, Prod.fst_one, Prod.snd_one] at *
  have h := hd (a * S) ?_ (c * T) ?_
  · convert h using 2
    simp only [quadPatch]; push_cast; ring
  · exact ⟨mul_nonneg ha0 hS, mul_le_of_le_one_left hS ha1⟩
  · exact ⟨mul_nonneg hc0 hT, mul_le_of_le_one_left hT hc1⟩

/-- The integral of `1/(y − p)` along a segment on which `ω(y − p)` stays in the slit plane. -/
lemma segInt_inv_sub {p a c ω : ℂ}
    (hs : ∀ t ∈ Icc (0 : ℝ) 1, ω * (a + t * (c - a) - p) ∈ slitPlane) :
    segInt (fun y ↦ (y - p)⁻¹) a c = log (ω * (c - p)) - log (ω * (a - p)) := by
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, a + t * (c - a) - p ≠ 0 := fun t ht h0 ↦ by
    have := hs t ht; rw [h0, mul_zero] at this; exact slitPlane_ne_zero this rfl
  have hω : ω ≠ 0 := fun h0 ↦ by
    have := hs 0 ⟨le_rfl, zero_le_one⟩; rw [h0, zero_mul] at this
    exact slitPlane_ne_zero this rfl
  have hD : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ log (ω * (a + t * (c - a) - p)))
      ((a + t * (c - a) - p)⁻¹ * (c - a)) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have h1 : HasDerivAt (fun t : ℝ ↦ ω * (a + t * (c - a) - p)) (ω * (c - a)) t := by
      have := (hasDerivAt_affine (a - p) (c - a) t).const_mul ω
      convert this using 2; ring
    convert h1.clog_real (hs t ht) using 1
    field_simp [hne t ht]
  rw [segInt, intervalIntegral.integral_eq_sub_of_hasDerivAt hD]
  · simp
  · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    have hc : ContinuousAt (fun t : ℝ ↦ a + t * (c - a) - p) t := by fun_prop
    exact ((hc.inv₀ (hne t ht)).mul continuousAt_const).continuousWithinAt

lemma log_neg_of_im_pos {z : ℂ} (hz : 0 < z.im) : log (-z) = log z - π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_sub_pi_of_im_pos hz]

lemma log_neg_of_im_neg {z : ℂ} (hz : z.im < 0) : log (-z) = log z + π * I := by
  apply Complex.ext <;> simp [log_re, log_im, arg_neg_eq_arg_add_pi_of_im_neg hz]

/-- The boundary integral of `1/(y − p)` over a parallelogram around `p` is `2πi`. -/
theorem pgramInt_inv_sub {y₀ e₁ e₂ : ℂ} {S T sp tp : ℝ} (he : 0 < (e₂ / e₁).im)
    (hs0 : 0 < sp) (hsS : sp < S) (ht0 : 0 < tp) (htT : tp < T) :
    pgramInt (fun y ↦ (y - (y₀ + sp * e₁ + tp * e₂))⁻¹) y₀ e₁ e₂ S T = 2 * π * I := by
  set p := y₀ + sp * e₁ + tp * e₂
  have he₁ : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he
  set w := e₂ / e₁ with hw
  have hz : ∀ s t : ℝ, e₁⁻¹ * (y₀ + s * e₁ + t * e₂ - p) =
      ((s - sp : ℝ) : ℂ) + ((t - tp : ℝ) : ℂ) * w := by
    intro s t; simp only [p, hw]; push_cast; field_simp; ring
  have key : ∀ s t : ℝ, (0 < s - sp ∨ t - tp ≠ 0) →
      ((s - sp : ℝ) + (t - tp : ℝ) * w : ℂ) ∈ slitPlane := by
    intro s t h
    rw [mem_slitPlane_iff]
    by_cases ht : t - tp = 0
    · left; simp [ht, h.resolve_right (not_not.2 ht)]
    · right; simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_zero]
      exact mul_ne_zero ht he.ne'
  have side : ∀ (a c ω : ℂ) (σ τ : ℝ → ℝ),
      (∀ t : ℝ, ω * (a + t * (c - a) - p) = (σ t - sp : ℝ) + (τ t - tp : ℝ) * w) →
      (∀ t : ℝ, 0 < σ t - sp ∨ τ t - tp ≠ 0) →
      ∀ t ∈ Icc (0 : ℝ) 1, ω * (a + t * (c - a) - p) ∈ slitPlane := by
    intro a c ω σ τ he hc t _
    rw [he t]; exact key _ _ (hc t)
  have h1 := segInt_inv_sub (side y₀ (y₀ + S * e₁) e₁⁻¹ (fun t ↦ t * S) (fun _ ↦ 0)
    (fun t ↦ by rw [← hz (t * S) 0]; congr 1; push_cast; ring) (fun t ↦ Or.inr (by linarith)))
  have h2 := segInt_inv_sub (side (y₀ + S * e₁) (y₀ + S * e₁ + T * e₂) e₁⁻¹ (fun _ ↦ S)
    (fun t ↦ t * T) (fun t ↦ by rw [← hz S (t * T)]; congr 1; push_cast; ring)
    (fun t ↦ Or.inl (by linarith)))
  have h3 := segInt_inv_sub (side y₀ (y₀ + T * e₂) (-e₁⁻¹) (fun _ ↦ 2 * sp)
    (fun t ↦ 2 * tp - t * T) (fun t ↦ by
      rw [show (((2 * sp - sp : ℝ) : ℂ) + ((2 * tp - t * T - tp : ℝ) : ℂ) * w) =
        -(((0 - sp : ℝ) : ℂ) + ((t * T - tp : ℝ) : ℂ) * w) by push_cast; ring, ← hz 0 (t * T)]
      push_cast; ring) (fun t ↦ Or.inl (by linarith)))
  have h4 := segInt_inv_sub (side (y₀ + T * e₂) (y₀ + S * e₁ + T * e₂) e₁⁻¹ (fun t ↦ t * S)
    (fun _ ↦ T) (fun t ↦ by rw [← hz (t * S) T]; congr 1; push_cast; ring)
    (fun t ↦ Or.inr (by linarith)))
  rw [pgramInt, h1, h2, h3, h4]
  have zA : e₁⁻¹ * (y₀ - p) = ((0 - sp : ℝ) : ℂ) + ((0 - tp : ℝ) : ℂ) * w := by
    rw [← hz 0 0]; push_cast; ring_nf
  have zD : e₁⁻¹ * (y₀ + T * e₂ - p) = ((0 - sp : ℝ) : ℂ) + ((T - tp : ℝ) : ℂ) * w := by
    rw [← hz 0 T]; push_cast; ring_nf
  have iA : (e₁⁻¹ * (y₀ - p)).im < 0 := by
    rw [zA]; simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_zero]
    nlinarith
  have iD : 0 < (e₁⁻¹ * (y₀ + T * e₂ - p)).im := by
    rw [zD]; simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_zero]
    nlinarith
  have nA : -e₁⁻¹ * (y₀ - p) = -(e₁⁻¹ * (y₀ - p)) := by ring
  have nD : -e₁⁻¹ * (y₀ + T * e₂ - p) = -(e₁⁻¹ * (y₀ + T * e₂ - p)) := by ring
  rw [nA, nD, log_neg_of_im_neg iA, log_neg_of_im_pos iD]
  ring

/-! ### The residue theorem for simple zeros -/

/-- Linearity of `segInt` for functions continuous along the segment. -/
lemma segInt_eq_sub_sum {f k : ℂ → ℂ} {g : ℂ → ℂ → ℂ} {P : Finset ℂ} {r : ℂ → ℂ} {a c : ℂ}
    (hgood : ∀ τ ∈ Icc (0 : ℝ) 1, ContinuousAt f (a + τ * (c - a)) ∧
      (∀ p ∈ P, ContinuousAt (g p) (a + τ * (c - a))) ∧
      k (a + τ * (c - a)) = f (a + τ * (c - a)) - ∑ p ∈ P, r p * g p (a + τ * (c - a))) :
    segInt k a c = segInt f a c - ∑ p ∈ P, r p * segInt (g p) a c := by
  have hl : ∀ τ : ℝ, ContinuousAt (fun τ : ℝ ↦ a + τ * (c - a)) τ := fun τ ↦ by fun_prop
  have hi : ∀ (u : ℂ → ℂ), (∀ τ ∈ Icc (0 : ℝ) 1, ContinuousAt u (a + τ * (c - a))) →
      IntervalIntegrable (fun τ : ℝ ↦ u (a + τ * (c - a)) * (c - a)) volume 0 1 := by
    intro u hu
    refine ContinuousOn.intervalIntegrable fun τ hτ ↦ ?_
    rw [uIcc_of_le zero_le_one] at hτ
    exact ((ContinuousAt.comp (g := u) (f := fun τ : ℝ ↦ a + τ * (c - a)) (hu τ hτ)
      (hl τ)).mul continuousAt_const).continuousWithinAt
  simp only [segInt]
  rw [intervalIntegral.integral_congr (g := fun τ : ℝ ↦ f (a + τ * (c - a)) * (c - a) -
      ∑ p ∈ P, r p * (g p (a + τ * (c - a)) * (c - a))) fun τ hτ ↦ ?_]
  · rw [intervalIntegral.integral_sub (hi f fun τ hτ ↦ (hgood τ hτ).1), 
      intervalIntegral.integral_finsetSum]
    · simp only [intervalIntegral.integral_const_mul]
    · exact fun p hp ↦ (hi (g p) fun τ hτ ↦ (hgood τ hτ).2.1 p hp).const_mul _
    · have := IntervalIntegrable.sum P fun p hp ↦
        (hi (g p) fun τ hτ ↦ (hgood τ hτ).2.1 p hp).const_mul (r p)
      convert this using 1; ext τ; simp
  · rw [uIcc_of_le zero_le_one] at hτ
    simp only [(hgood τ hτ).2.2, sub_mul, Finset.sum_mul, mul_assoc]

/-- **The residue theorem for simple zeros on a parallelogram.** For `G`, `D` entire and
`Im(e₂/e₁) > 0`: if the zeros of `D` in the closed parallelogram `y₀ + [0,S]e₁ + [0,T]e₂` are the
points `y₀ + z.1·e₁ + z.2·e₂`, `z ∈ Z`, all interior and with `D' ≠ 0`, then the boundary
integral of `G/D` is `2πi Σ_{z ∈ Z} G/D'`. -/
theorem pgramInt_div_eq_sum_residues {G D : ℂ → ℂ} {y₀ e₁ e₂ : ℂ} {S T : ℝ}
    (he : 0 < (e₂ / e₁).im) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hG : Differentiable ℂ G) (hD : Differentiable ℂ D) (Z : Finset (ℝ × ℝ))
    (hZ : ∀ z ∈ Z, 0 < z.1 ∧ z.1 < S ∧ 0 < z.2 ∧ z.2 < T)
    (hZ0 : ∀ z ∈ Z, D (y₀ + z.1 * e₁ + z.2 * e₂) = 0)
    (hZ' : ∀ z ∈ Z, deriv D (y₀ + z.1 * e₁ + z.2 * e₂) ≠ 0)
    (hzero : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, D (y₀ + s * e₁ + t * e₂) = 0 → (s, t) ∈ Z) :
    pgramInt (fun y ↦ G y / D y) y₀ e₁ e₂ S T =
      2 * π * I * ∑ z ∈ Z, G (y₀ + z.1 * e₁ + z.2 * e₂) / deriv D (y₀ + z.1 * e₁ + z.2 * e₂) := by
  set pt : ℝ × ℝ → ℂ := fun z ↦ y₀ + z.1 * e₁ + z.2 * e₂ with hpt
  have he₁ : e₁ ≠ 0 := fun h0 ↦ by simp [h0] at he
  have hinj : Function.Injective pt := by
    rintro ⟨s, t⟩ ⟨s', t'⟩ h
    simp only [hpt] at h
    have h1 : ((s - s' : ℝ) : ℂ) + ((t - t' : ℝ) : ℂ) * (e₂ / e₁) = 0 := by
      have : ((s - s' : ℝ) : ℂ) * e₁ + ((t - t' : ℝ) : ℂ) * e₂ = 0 := by
        push_cast; linear_combination h
      field_simp; linear_combination this
    have h2 := congrArg Complex.im h1
    simp only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, zero_add, add_zero,
      zero_im] at h2
    have ht : t - t' = 0 := (mul_eq_zero.1 h2).resolve_right he.ne'
    have h3 := congrArg Complex.re h1
    simp only [add_re, ofReal_re, mul_re, ofReal_im, ht, zero_mul, sub_zero, add_zero,
      zero_re] at h3
    simp only [Prod.mk.injEq]; constructor <;> linarith
  set P : Finset ℂ := Z.image pt with hP
  set r : ℂ → ℂ := fun c ↦ G c / deriv D c with hr
  set h : ℂ → ℂ := fun y ↦ G y / D y - ∑ c ∈ P, r c * (y - c)⁻¹ with hh
  set h' : ℂ → ℂ := fun y ↦ if y ∈ P then limUnder (𝓝[≠] y) h else h y with hh'
  have hPc : IsClosed (P : Set ℂ) := P.finite_toSet.isClosed
  -- points of the closed parallelogram outside `P` are not zeros of `D`
  have hnz : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, pt (s, t) ∉ P → D (pt (s, t)) ≠ 0 :=
    fun s hs t ht hnP h0 ↦ hnP (Finset.mem_image_of_mem pt (hzero s hs t ht h0))
  have hdh : ∀ y, y ∉ P → D y ≠ 0 → DifferentiableAt ℂ h y := fun y hy hDy ↦ by
    refine ((hG y).div (hD y) hDy).sub (DifferentiableAt.fun_sum fun c hc ↦ ?_)
    refine (differentiableAt_const _).mul ((differentiableAt_id.sub_const c).inv ?_)
    exact sub_ne_zero.2 fun e ↦ hy (by simp only [id] at e; rw [e]; exact hc)
  have hd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, DifferentiableAt ℂ h' (y₀ + s * e₁ + t * e₂) := by
    intro s hs t ht
    by_cases hy : pt (s, t) ∈ P
    · obtain ⟨z₀, hz₀, hz₀e⟩ := Finset.mem_image.1 hy
      change DifferentiableAt ℂ h' (pt (s, t))
      set y := pt (s, t) with hy_def
      have hDy : D y = 0 := hz₀e ▸ hZ0 z₀ hz₀
      have hD'y : deriv D y ≠ 0 := hz₀e ▸ hZ' z₀ hz₀
      have ev1 : ∀ᶠ z in 𝓝[≠] y, D z ≠ 0 := (hD y).hasDerivAt.eventually_ne hD'y
      have ev2 : ∀ᶠ z in 𝓝[≠] y, z ∉ P := by
        have hc : IsClosed ((P.erase y : Finset ℂ) : Set ℂ) := (P.erase y).finite_toSet.isClosed
        have := hc.isOpen_compl.mem_nhds (show y ∉ ((P.erase y : Finset ℂ) : Set ℂ) by simp)
        filter_upwards [nhdsWithin_le_nhds this, self_mem_nhdsWithin] with z hz hzy
        intro hzP; exact hz (Finset.mem_erase.2 ⟨hzy, hzP⟩)
      obtain ⟨ε, hε, hball⟩ : ∃ ε > 0, ∀ z ∈ ball y ε, z ≠ y → D z ≠ 0 ∧ z ∉ P := by
        have := ev1.and ev2
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at this
        obtain ⟨ε, hε, h⟩ := this
        exact ⟨ε, hε, fun z hz hzy ↦ h hz hzy⟩
      have hdon : DifferentiableOn ℂ h (ball y ε \ {y}) := fun z hz ↦
        (hdh z (hball z hz.1 hz.2).2 (hball z hz.1 hz.2).1).differentiableWithinAt
      have hsum : ∀ z, ∑ c ∈ P, r c * (z - c)⁻¹ =
          r y * (z - y)⁻¹ + ∑ c ∈ P.erase y, r c * (z - c)⁻¹ := fun z ↦
        (Finset.add_sum_erase P _ hy).symm
      have key : ∀ᶠ z in 𝓝[≠] y, (h z - h y) / (z - y)⁻¹ = (G z / slope D y z - r y) -
          (z - y) * ∑ c ∈ P.erase y, r c * (z - c)⁻¹ - h y * (z - y) := by
        filter_upwards [ev1, self_mem_nhdsWithin] with z hz hzy
        have hzy' : z - y ≠ 0 := sub_ne_zero.2 hzy
        have e : h z = G z / D z - (r y * (z - y)⁻¹ + ∑ c ∈ P.erase y, r c * (z - c)⁻¹) := by
          simp only [hh, hsum]
        rw [slope_def_field, hDy, sub_zero, e]
        field_simp
        ring
      have ho : (fun z ↦ h z - h y) =o[𝓝[≠] y] fun z ↦ (z - y)⁻¹ := by
        rw [Asymptotics.isLittleO_iff_tendsto (fun z hz ↦ by
          rw [inv_eq_zero, sub_eq_zero] at hz; rw [hz, sub_self])]
        refine Tendsto.congr' (EventuallyEq.symm key) ?_
        have t1 : Tendsto (fun z ↦ G z / slope D y z - r y) (𝓝[≠] y) (𝓝 0) := by
          rw [← sub_self (r y)]
          refine Tendsto.sub ?_ tendsto_const_nhds
          exact ((hG y).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).div
            (hasDerivAt_iff_tendsto_slope.1 (hD y).hasDerivAt) hD'y
        have t2 : Tendsto (fun z ↦ (z - y) * ∑ c ∈ P.erase y, r c * (z - c)⁻¹) (𝓝[≠] y)
            (𝓝 0) := by
          rw [show (0 : ℂ) = (y - y) * ∑ c ∈ P.erase y, r c * (y - c)⁻¹ by simp]
          refine Tendsto.mono_left (ContinuousAt.tendsto ?_) nhdsWithin_le_nhds
          refine (continuousAt_id.sub continuousAt_const).mul ?_
          refine tendsto_finsetSum _ fun c hc ↦ ?_
          have hyc : y - c ≠ 0 := sub_ne_zero.2 (Finset.ne_of_mem_erase hc).symm
          exact continuousAt_const.mul ((continuousAt_id.sub continuousAt_const).inv₀ hyc)
        have t3 : Tendsto (fun z ↦ h y * (z - y)) (𝓝[≠] y) (𝓝 0) := by
          rw [show (0 : ℂ) = h y * (y - y) by simp]
          exact ((continuousAt_const.mul
            (continuousAt_id.sub continuousAt_const)).tendsto).mono_left nhdsWithin_le_nhds
        simpa using (t1.sub t2).sub t3
      have hup := Complex.differentiableOn_update_limUnder_of_isLittleO (ball_mem_nhds y hε)
        hdon ho
      have heq : h' =ᶠ[𝓝 y] Function.update h y (limUnder (𝓝[≠] y) h) := by
        filter_upwards [ball_mem_nhds y hε] with z hz
        by_cases hzy : z = y
        · rw [hzy]; simp [hh', hy]
        · simp [hh', hzy, (hball z hz hzy).2]
      exact (hup.differentiableAt (ball_mem_nhds y hε)).congr_of_eventuallyEq heq
    · have he' : h' =ᶠ[𝓝 (pt (s, t))] h := by
        filter_upwards [hPc.isOpen_compl.mem_nhds hy] with z hz
        simp [hh', show z ∉ P from hz]
      exact (hdh _ hy (hnz s hs t ht hy)).congr_of_eventuallyEq he'
  have h0 := pgramInt_eq_zero hS hT hd
  -- the boundary avoids `P` and the zeros of `D`
  have hbd : ∀ s ∈ Icc 0 S, ∀ t ∈ Icc 0 T, (s = 0 ∨ s = S ∨ t = 0 ∨ t = T) →
      ContinuousAt (fun y ↦ G y / D y) (pt (s, t)) ∧
      (∀ c ∈ P, ContinuousAt (fun y ↦ (y - c)⁻¹) (pt (s, t))) ∧
      h' (pt (s, t)) = G (pt (s, t)) / D (pt (s, t)) - ∑ c ∈ P, r c * (pt (s, t) - c)⁻¹ := by
    intro s hs t ht hb
    have hnP : pt (s, t) ∉ P := by
      intro hm
      obtain ⟨z, hz, hze⟩ := Finset.mem_image.1 hm
      have := hinj hze
      subst this
      obtain ⟨h1, h2, h3, h4⟩ := hZ _ hz
      rcases hb with hb | hb | hb | hb <;> linarith
    refine ⟨((hG _).div (hD _) (hnz s hs t ht hnP)).continuousAt, fun c hc ↦ ?_, ?_⟩
    · exact (continuousAt_id.sub continuousAt_const).inv₀
        (sub_ne_zero.2 fun e ↦ hnP (by simp only [id] at e; rw [e]; exact hc))
    · simp [hh', hnP, hh]
  have hS0 : (0 : ℝ) ∈ Icc 0 S := ⟨le_rfl, hS⟩
  have hSS : S ∈ Icc 0 S := ⟨hS, le_rfl⟩
  have hT0 : (0 : ℝ) ∈ Icc 0 T := ⟨le_rfl, hT⟩
  have hTT : T ∈ Icc 0 T := ⟨hT, le_rfl⟩
  have hm : ∀ {τ : ℝ} {L : ℝ}, 0 ≤ L → τ ∈ Icc (0 : ℝ) 1 → τ * L ∈ Icc 0 L := fun hL hτ ↦
    ⟨mul_nonneg hτ.1 hL, mul_le_of_le_one_left hL hτ.2⟩
  have s1 := segInt_eq_sub_sum (k := h') (f := fun y ↦ G y / D y) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := r) (a := y₀) (c := y₀ + S * e₁) fun τ hτ ↦ by
      have e : y₀ + τ * (y₀ + S * e₁ - y₀) = pt (τ * S, 0) := by simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ (hm hS hτ) _ hT0 (Or.inr (Or.inr (Or.inl rfl)))
  have s2 := segInt_eq_sub_sum (k := h') (f := fun y ↦ G y / D y) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := r) (a := y₀ + S * e₁) (c := y₀ + S * e₁ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + S * e₁ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + S * e₁)) = pt (S, τ * T) := by
        simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ hSS _ (hm hT hτ) (Or.inr (Or.inl rfl))
  have s3 := segInt_eq_sub_sum (k := h') (f := fun y ↦ G y / D y) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := r) (a := y₀) (c := y₀ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + τ * (y₀ + T * e₂ - y₀) = pt (0, τ * T) := by simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ hS0 _ (hm hT hτ) (Or.inl rfl)
  have s4 := segInt_eq_sub_sum (k := h') (f := fun y ↦ G y / D y) (g := fun c y ↦ (y - c)⁻¹)
    (P := P) (r := r) (a := y₀ + T * e₂) (c := y₀ + S * e₁ + T * e₂) fun τ hτ ↦ by
      have e : y₀ + T * e₂ + τ * (y₀ + S * e₁ + T * e₂ - (y₀ + T * e₂)) = pt (τ * S, T) := by
        simp only [hpt]; push_cast; ring
      rw [e]; exact hbd _ (hm hS hτ) _ hTT (Or.inr (Or.inr (Or.inr rfl)))
  have hw : ∀ c ∈ P, pgramInt (fun y ↦ (y - c)⁻¹) y₀ e₁ e₂ S T = 2 * π * I := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 hc
    obtain ⟨h1, h2, h3, h4⟩ := hZ z hz
    exact pgramInt_inv_sub he h1 h2 h3 h4
  have hsplit : pgramInt h' y₀ e₁ e₂ S T = pgramInt (fun y ↦ G y / D y) y₀ e₁ e₂ S T -
      ∑ c ∈ P, r c * pgramInt (fun y ↦ (y - c)⁻¹) y₀ e₁ e₂ S T := by
    simp only [pgramInt, s1, s2, s3, s4, mul_add, mul_sub, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    ring
  rw [h0, Finset.sum_congr rfl fun c hc ↦ by rw [hw c hc], eq_comm, sub_eq_zero] at hsplit
  rw [hsplit, hP, Finset.sum_image fun a _ b _ e ↦ hinj e, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [hr, hpt]
  ring

/-! ### Moving rays to infinity -/

lemma segInt_self (h : ℂ → ℂ) (a : ℂ) : segInt h a a = 0 := by simp [segInt]

/-- **Translating a ray** across a half-strip without singularities: if `f` is holomorphic on
`y₀ + ℝ₊v + [0, h]w` and the far side tends to `0`, then
`∫₀^∞ f(y₀ + rv)v dr = ∫_{[y₀, y₀ + hw]} f + ∫₀^∞ f(y₀ + hw + rv)v dr`. -/
theorem integral_ray_translate {f : ℂ → ℂ} {y₀ v w : ℂ} {h : ℝ} (hh : 0 ≤ h)
    (hd : ∀ a : ℝ, 0 ≤ a → ∀ c ∈ Icc 0 h, DifferentiableAt ℂ f (y₀ + a * v + c * w))
    (hfar : Tendsto (fun R : ℝ ↦ segInt f (y₀ + R * v) (y₀ + R * v + h * w)) atTop (𝓝 0))
    (hi0 : IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ioi 0))
    (hi1 : IntegrableOn (fun r : ℝ ↦ f (y₀ + h * w + r * v) * v) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f (y₀ + r * v) * v =
      segInt f y₀ (y₀ + h * w) + ∫ r in Ioi (0 : ℝ), f (y₀ + h * w + r * v) * v := by
  have t0 := intervalIntegral_tendsto_integral_Ioi 0 hi0 tendsto_id
  have t1 := intervalIntegral_tendsto_integral_Ioi 0 hi1 tendsto_id
  have t := (t0.add hfar).sub t1
  rw [add_zero] at t
  have key := tendsto_nhds_unique t
    ((tendsto_const_nhds (x := segInt f y₀ (y₀ + h * w))).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
      have hp := pgramInt_eq_zero (h := f) (y₀ := y₀) (e₁ := v) (e₂ := w) hR hh
        fun s hs t ht ↦ hd s hs.1 t ht
      rw [pgramInt, sub_eq_zero] at hp
      have e : y₀ + R * v + h * w = y₀ + h * w + R * v := by ring
      simp only [id]
      rw [← segInt_add_mul, ← segInt_add_mul, ← e]
      linear_combination -hp))
  linear_combination key

/-- **Rotating a ray** across a sector without singularities: if `f` is holomorphic on
`g + ℝ₊v + ℝ₊w` and the integrals over the segments `[g + Rv, g + Rw]` tend to `0`, then
`∫₀^∞ f(g + rv)v dr = ∫₀^∞ f(g + rw)w dr`. -/
theorem integral_ray_rotate {f : ℂ → ℂ} {g v w : ℂ}
    (hd : ∀ a : ℝ, 0 ≤ a → ∀ c : ℝ, 0 ≤ c → DifferentiableAt ℂ f (g + a * v + c * w))
    (hfar : Tendsto (fun R : ℝ ↦ segInt f (g + R * v) (g + R * w)) atTop (𝓝 0))
    (hiv : IntegrableOn (fun r : ℝ ↦ f (g + r * v) * v) (Ioi 0))
    (hiw : IntegrableOn (fun r : ℝ ↦ f (g + r * w) * w) (Ioi 0)) :
    ∫ r in Ioi (0 : ℝ), f (g + r * v) * v = ∫ r in Ioi (0 : ℝ), f (g + r * w) * w := by
  have tv := intervalIntegral_tendsto_integral_Ioi 0 hiv tendsto_id
  have tw := intervalIntegral_tendsto_integral_Ioi 0 hiw tendsto_id
  have t := tv.add hfar
  rw [add_zero] at t
  refine tendsto_nhds_unique t (tw.congr' ?_)
  filter_upwards [eventually_ge_atTop 0] with R hR
  have hq := segInt_quad (h := f) (P₀ := g) (P₁ := g + R * v) (P₂ := g + R * w) (P₃ := g)
    fun p hp ↦ by
      have h1 : 0 ≤ p.1 := hp.1.1
      have h2 : 0 ≤ p.2 := hp.1.2
      have h2' : p.2 ≤ 1 := hp.2.2
      have e : quadPatch g (g + R * v) (g + R * w) g p =
          g + ((p.1 * (1 - p.2) * R : ℝ) : ℂ) * v + ((p.1 * p.2 * R : ℝ) : ℂ) * w := by
        simp only [quadPatch]; push_cast; ring
      rw [e]
      exact hd _ (by have : 0 ≤ 1 - p.2 := by linarith
                     positivity) _ (by positivity)
  rw [segInt_self, zero_add] at hq
  rw [id, ← segInt_add_mul, ← segInt_add_mul, hq]

/-- `(R + 1)e^{−κR² + LR} → 0`. -/
lemma tendsto_mul_exp_neg_sq {κ L : ℝ} (hκ : 0 < κ) :
    Tendsto (fun R : ℝ ↦ (R + 1) * Real.exp (-(κ * R ^ 2) + L * R)) atTop (𝓝 0) := by
  have hb : ∀ R : ℝ, -(κ * R ^ 2) + L * R ≤ -(κ / 2 * R ^ 2) + L ^ 2 / (2 * κ) := fun R ↦ by
    have : 0 ≤ (κ * R - L) ^ 2 / (2 * κ) := by positivity
    have e : (κ * R - L) ^ 2 / (2 * κ) = κ / 2 * R ^ 2 - L * R + L ^ 2 / (2 * κ) := by
      field_simp; ring
    linarith
  have hk2 : 0 < κ / 2 := by positivity
  have h1 : Tendsto (fun R : ℝ ↦ (1 / (κ / 2 * R) + 1 / (κ / 2 * R ^ 2)) *
      Real.exp (L ^ 2 / (2 * κ))) atTop (𝓝 0) := by
    have a1 : Tendsto (fun R : ℝ ↦ 1 / (κ / 2 * R)) atTop (𝓝 0) := by
      exact (tendsto_id.const_mul_atTop hk2).inv_tendsto_atTop.congr fun R ↦ by simp
    have a2 : Tendsto (fun R : ℝ ↦ 1 / (κ / 2 * R ^ 2)) atTop (𝓝 0) := by
      exact ((tendsto_pow_atTop two_ne_zero).const_mul_atTop hk2).inv_tendsto_atTop.congr
        fun R ↦ by simp
    simpa using (a1.add a2).mul_const (Real.exp (L ^ 2 / (2 * κ)))
  refine squeeze_zero' ?_ ?_ h1
  · filter_upwards [eventually_ge_atTop 0] with R hR; positivity
  · filter_upwards [eventually_gt_atTop 0] with R hR
    have e1 : Real.exp (-(κ * R ^ 2) + L * R) ≤
        Real.exp (L ^ 2 / (2 * κ)) * Real.exp (-(κ / 2 * R ^ 2)) := by
      rw [← Real.exp_add]; exact Real.exp_le_exp.2 (by linarith [hb R])
    have e2 : Real.exp (-(κ / 2 * R ^ 2)) ≤ 1 / (κ / 2 * R ^ 2) := by
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by positivity)
        (by linarith [Real.add_one_le_exp (κ / 2 * R ^ 2)])
    calc (R + 1) * Real.exp (-(κ * R ^ 2) + L * R)
        ≤ (R + 1) * (Real.exp (L ^ 2 / (2 * κ)) * (1 / (κ / 2 * R ^ 2))) :=
          mul_le_mul_of_nonneg_left (e1.trans (mul_le_mul_of_nonneg_left e2
            (Real.exp_pos _).le)) (by positivity)
      _ = _ := by field_simp

/-- A ray integral converges absolutely if the integrand is continuous on the ray and
bounded by `Ce^{−κr² + Lr}` far out. -/
theorem integrableOn_ray_of_bound {f : ℂ → ℂ} {y₀ v : ℂ}
    (hc : ∀ r : ℝ, 0 ≤ r → ContinuousAt f (y₀ + r * v)) {C κ L r₀ : ℝ} (hκ : 0 < κ)
    (hb : ∀ r : ℝ, r₀ ≤ r → ‖f (y₀ + r * v)‖ ≤ C * Real.exp (-(κ * r ^ 2) + L * r)) :
    IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ioi 0) := by
  set r₁ := max r₀ 0
  have hcont : ContinuousOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ici 0) := fun r hr ↦
    (((hc r hr).comp (f := fun r : ℝ ↦ y₀ + r * v) (by fun_prop)).mul
      continuousAt_const).continuousWithinAt
  have h1 : IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Icc 0 r₁) :=
    (hcont.mono Icc_subset_Ici_self).integrableOn_compact isCompact_Icc
  have hk2 : 0 < κ / 2 := by positivity
  have h2 : IntegrableOn (fun r : ℝ ↦ f (y₀ + r * v) * v) (Ioi r₁) := by
    refine Integrable.mono' (((integrable_exp_neg_mul_sq hk2).const_mul
      (|C| * ‖v‖ * Real.exp (L ^ 2 / (2 * κ)))).integrableOn) ?_
      ((ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun r hr ↦ ?_))
    · exact (hcont.mono fun r hr ↦ le_trans (le_max_right _ _) (le_of_lt hr)).aestronglyMeasurable
        measurableSet_Ioi
    · have hr0 : r₀ ≤ r := le_trans (le_max_left _ _) (le_of_lt hr)
      have hq : -(κ * r ^ 2) + L * r ≤ -(κ / 2) * r ^ 2 + L ^ 2 / (2 * κ) := by
        have : 0 ≤ (κ * r - L) ^ 2 / (2 * κ) := by positivity
        have e : (κ * r - L) ^ 2 / (2 * κ) = κ / 2 * r ^ 2 - L * r + L ^ 2 / (2 * κ) := by
          field_simp; ring
        linarith
      rw [norm_mul]
      calc ‖f (y₀ + r * v)‖ * ‖v‖ ≤ |C| * Real.exp (-(κ * r ^ 2) + L * r) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((hb r hr0).trans (mul_le_mul_of_nonneg_right
              (le_abs_self C) (Real.exp_pos _).le)) (norm_nonneg _)
        _ ≤ |C| * Real.exp (-(κ / 2) * r ^ 2 + L ^ 2 / (2 * κ)) * ‖v‖ := by gcongr
        _ = _ := by rw [Real.exp_add]; ring
  refine (h1.union h2).mono_set fun r hr ↦ ?_
  rcases le_or_gt r r₁ with h | h
  · exact Or.inl ⟨le_of_lt hr, h⟩
  · exact Or.inr h

/-- Segment integrals of length `O(R)` with integrand `O(e^{−κR² + LR})` tend to `0`. -/
theorem tendsto_segInt_zero {f : ℂ → ℂ} {a c : ℝ → ℂ} {C κ L K : ℝ} (hκ : 0 < κ)
    (hlen : ∀ᶠ R in atTop, ‖c R - a R‖ ≤ K * (R + 1))
    (hb : ∀ᶠ R in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖f (a R + t * (c R - a R))‖ ≤ C * Real.exp (-(κ * R ^ 2) + L * R)) :
    Tendsto (fun R ↦ segInt f (a R) (c R)) atTop (𝓝 0) := by
  have t := (tendsto_mul_exp_neg_sq (L := L) hκ).const_mul (|C| * K)
  rw [mul_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [hlen, hb] with R h1 h2
  have h3 := norm_segInt_le (B := |C| * Real.exp (-(κ * R ^ 2) + L * R)) fun t ht ↦
    (h2 t ht).trans (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.exp_pos _).le)
  calc ‖segInt f (a R) (c R)‖ ≤ |C| * Real.exp (-(κ * R ^ 2) + L * R) * ‖c R - a R‖ := h3
    _ ≤ |C| * Real.exp (-(κ * R ^ 2) + L * R) * (K * (R + 1)) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by ring

end QSeries.Analytic
