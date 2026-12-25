module

public import MockTheta.N71E2Meas
public import MockTheta.MinusLaplaceA
import Mathlib.Tactic

/-!
# v225 Lemma P286, step 6: the part `x + r ≤ γ` (generic form)

A copy of `N71E2Near` (v218, Lemma P270) with the weaker hypothesis of v225: `(P(y), sω) ∈ Ω`
only for `0 ≤ s ≤ r²/2 − y²/2` (in the text: `|s| ≤ γ − |f(u)|`).

The computation of the proof of Lemma P242 of v210 (as in `MinusLaplaceA`), along the ray of
direction `ω` (`|ω| = 1`) and at a real `T > 0` (`T = |τ|`, so that `e^{−rω/τ} = e^{−r/T}`).
Data: continuous `a, P : ℝ → ℂ` (`a(y) = A(û(y))û′(y)`, `P(y) = û(y)` on the real segment
`|y| ≤ r` of the rotated Morse coordinate) with `(P(y), sω) ∈ Ω` for `|y| ≤ r`, `0 ≤ s ≤ r²/2`
(`n77_e_gG`). With `m(W, s) = a(W)E(P(W), sω) + a(−W)E(P(−W), sω)`:

* `n77_e_gnear_eq_J`: `∫₀^r e^{−W²/(2T)}∫₀^{r²/2 − W²/2} e^{−s/T}m(W, s) ds dW =
  ∫₀^r e^{−W²/(2T)}W²J(W) dW`, `J(W) = ∫₀¹ m(yW, (1 − y²)W²/2) dy` (Fubini over the triangle
  and `σ = W²/2`);
* `n77_e_gmain_eq`: the main term `∫₀^{r²/2} e^{−x/T}x^{−1/2}𝔟(x) dx` with
  `𝔟((W²/2)) = ((a(W) + a(−W)) + ωW²J(W))/√2` in the variable `W = (2x)^{1/2}`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N77

open MockTheta.N71

open V210 (Econv Omega Sset)

/-- The hypotheses on the data `a, P` along `|y| ≤ r` and the direction `ω`. -/
structure n77_e_gG (a P : ℝ → ℂ) (ω : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  ca : Continuous a
  cP : Continuous P
  om : ∀ y ∈ Icc (-r) r, ∀ s : ℝ, 0 ≤ s → s ≤ r ^ 2 / 2 - y ^ 2 / 2 →
    ((P y, (s : ℂ) * ω) : ℂ × ℂ) ∈ Omega

/-- `m(W, s) = a(W)E(P(W), sω) + a(−W)E(P(−W), sω)` (`√2·ẽ(W²/2, s)` on the ray). -/
def n77_e_gmS (a P : ℝ → ℂ) (ω : ℂ) (W s : ℝ) : ℂ :=
  a W * Econv (P W, (s : ℂ) * ω) + a (-W) * Econv (P (-W), (s : ℂ) * ω)

/-- `e^{−σ/T}m(W, σ − W²/2)` at `p = (W, σ)`. -/
def n77_e_gFz (a P : ℝ → ℂ) (ω : ℂ) (T : ℝ) (p : ℝ × ℝ) : ℂ :=
  cexp (-(p.2 : ℂ) / (T : ℂ)) * n77_e_gmS a P ω p.1 (p.2 - p.1 ^ 2 / 2)

/-- `h(σ) = e^{−σ/T}(2σ)^{1/2}∫₀¹ m(y(2σ)^{1/2}, (1 − y²)σ) dy`. -/
def n77_e_ghS (a P : ℝ → ℂ) (ω : ℂ) (T : ℝ) (σ : ℝ) : ℂ :=
  cexp (-(σ : ℂ) / (T : ℂ)) * ((√(2 * σ) : ℂ) *
    ∫ y in (0 : ℝ)..1, n77_e_gmS a P ω (y * √(2 * σ)) ((1 - y ^ 2) * σ))

/-- `J(W) = ∫₀¹ m(yW, (1 − y²)W²/2) dy`. -/
def n77_e_gJf (a P : ℝ → ℂ) (ω : ℂ) (W : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..1, n77_e_gmS a P ω (y * W) ((1 - y ^ 2) * W ^ 2 / 2)

/-- `N(W) = ∫₀^{r²/2 − W²/2} e^{−s/T}m(W, s) ds`. -/
def n77_e_gNf (a P : ℝ → ℂ) (ω : ℂ) (T r W : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..(r ^ 2 / 2 - W ^ 2 / 2), cexp (-(s : ℂ) / (T : ℂ)) * n77_e_gmS a P ω W s

/-- `𝔟(W²/2) = ((a(W) + a(−W)) + ωW²J(W))/√2`. -/
def n77_e_gBg (a P : ℝ → ℂ) (ω : ℂ) (W : ℝ) : ℂ :=
  ((a W + a (-W)) + ω * (W : ℂ) ^ 2 * n77_e_gJf a P ω W) / (√2 : ℂ)

variable {a P : ℝ → ℂ} {ω : ℂ} {r : ℝ}

lemma n77_e_gcontinuousAt_mS {X : Type*} [TopologicalSpace X] (hG : n77_e_gG a P ω r)
    {f g : X → ℝ} {x0 : X} (hf : ContinuousAt f x0) (hg : ContinuousAt g x0)
    (hW : f x0 ∈ Icc (-r) r) (h0 : 0 ≤ g x0) (h1 : g x0 ≤ r ^ 2 / 2 - f x0 ^ 2 / 2) :
    ContinuousAt (fun x ↦ n77_e_gmS a P ω (f x) (g x)) x0 := by
  have hW' : -f x0 ∈ Icc (-r) r := ⟨by linarith [hW.2], by linarith [hW.1]⟩
  have hO1 := hG.om _ hW (g x0) h0 h1
  have hO2 := hG.om _ hW' (g x0) h0 (by rw [neg_sq]; exact h1)
  have cg : ContinuousAt (fun x ↦ ((g x : ℂ) * ω)) x0 :=
    (Complex.continuous_ofReal.continuousAt.comp hg).mul continuousAt_const
  have c1 : ContinuousAt (fun x ↦ a (f x)) x0 := hG.ca.continuousAt.comp hf
  have c2 : ContinuousAt (fun x ↦ a (-f x)) x0 := hG.ca.continuousAt.comp hf.neg
  have c3 : ContinuousAt (fun x ↦ Econv (P (f x), (g x : ℂ) * ω)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((P (f x), (g x : ℂ) * ω) : ℂ × ℂ))
      (V210.continuousAt_Econv hO1) ((hG.cP.continuousAt.comp hf).prodMk cg)
  have c4 : ContinuousAt (fun x ↦ Econv (P (-f x), (g x : ℂ) * ω)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((P (-f x), (g x : ℂ) * ω) : ℂ × ℂ))
      (V210.continuousAt_Econv hO2) ((hG.cP.continuousAt.comp hf.neg).prodMk cg)
  exact (c1.mul c3).add (c2.mul c4)

/-! ### Fubini over the triangle -/

lemma n77_e_gcontinuousOn_Fz (hG : n77_e_gG a P ω r) (T : ℝ) :
    ContinuousOn (n77_e_gFz a P ω T) (V211.RsetR r) := by
  rintro p ⟨⟨⟨h1, h2⟩, ⟨-, h4⟩⟩, h5⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / (T : ℂ))).continuousAt.mul
    ?_
  have h5' : p.1 ^ 2 / 2 ≤ p.2 := h5
  exact n77_e_gcontinuousAt_mS hG (f := fun p : ℝ × ℝ ↦ p.1)
    (g := fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2 / 2) (by fun_prop) (by fun_prop)
    ⟨by linarith [hG.pos], h2⟩ (by linarith) (by linarith)

lemma n77_e_gintegrable_ind (hG : n77_e_gG a P ω r) (T : ℝ) :
    Integrable (Sset.indicator (n77_e_gFz a P ω T))
      ((volume.restrict (Ioc (0 : ℝ) r)).prod (volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2)))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := (V211.isCompact_RsetR r).exists_bound_of_continuousOn
    (n77_e_gcontinuousOn_Fz hG T)
  have hsub : V211.TboxR r ⊆ Icc 0 r ×ˢ Icc 0 (r ^ 2 / 2) :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hT : volume (V211.TboxR r) < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmS : MeasurableSet Sset := V210.isClosed_Sset.measurableSet
  have hmT : MeasurableSet (V211.TboxR r) := measurableSet_Ioc.prod measurableSet_Ioc
  refine IntegrableOn.of_bound hT ?_ (max M 0) ?_
  · rw [aestronglyMeasurable_indicator_iff hmS, Measure.restrict_restrict hmS]
    have hsub2 : Sset ∩ V211.TboxR r ⊆ V211.RsetR r := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
    exact ((n77_e_gcontinuousOn_Fz hG T).mono hsub2).aestronglyMeasurable (hmS.inter hmT)
  · refine ae_restrict_of_forall_mem hmT fun p hp ↦ ?_
    by_cases hS : p ∈ Sset
    · rw [indicator_of_mem hS]; exact (hM p ⟨hsub hp, hS⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hS, norm_zero]; exact le_max_right _ _

lemma n77_e_gslice_W (T : ℝ) {W : ℝ} (hW : W ∈ Ioc 0 r) :
    ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (n77_e_gFz a P ω T) (W, σ) =
      cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * n77_e_gNf a P ω T r W := by
  have hW2 := V211.W_sq_le' hW.1.le hW.2
  have e1 : (fun σ ↦ Sset.indicator (n77_e_gFz a P ω T) (W, σ)) =
      (Ici (W ^ 2 / 2)).indicator (fun σ ↦ n77_e_gFz a P ω T (W, σ)) := by
    funext σ
    by_cases h : W ^ 2 / 2 ≤ σ
    · rw [indicator_of_mem (show (W, σ) ∈ Sset from h), indicator_of_mem (show σ ∈ Ici _ from h)]
    · rw [indicator_of_notMem (show (W, σ) ∉ Sset from h),
        indicator_of_notMem (show σ ∉ Ici _ from h)]
  rw [e1, setIntegral_indicator measurableSet_Ici]
  have e2 : Ioc 0 (r ^ 2 / 2) ∩ Ici (W ^ 2 / 2) = Icc (W ^ 2 / 2) (r ^ 2 / 2) := by
    have hpos : 0 < W ^ 2 / 2 := by have := hW.1; positivity
    ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by linarith, h'⟩, h⟩
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW2, n77_e_gNf,
    ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_right (fun σ ↦ n77_e_gFz a P ω T (W, σ))
    (W ^ 2 / 2) (a := 0) (b := r ^ 2 / 2 - W ^ 2 / 2)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [n77_e_gFz]
  rw [show x + W ^ 2 / 2 - W ^ 2 / 2 = x by ring, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma n77_e_gslice_sigma (hr : 0 < r) (T : ℝ) {σ : ℝ} (hσ : σ ∈ Ioc 0 (r ^ 2 / 2)) :
    ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n77_e_gFz a P ω T) (W, σ) = n77_e_ghS a P ω T σ := by
  set c := √(2 * σ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hc2 : c ^ 2 = 2 * σ := Real.sq_sqrt (by linarith [hσ.1])
  have hcs : c ≤ r := by
    rw [hc, ← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt (by linarith [hσ.2])
  have e0 : ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n77_e_gFz a P ω T) (W, σ) =
      ∫ W in Ioc (0 : ℝ) r, (Iic c).indicator (fun W ↦ n77_e_gFz a P ω T (W, σ)) W := by
    refine setIntegral_congr_fun measurableSet_Ioc fun W hW ↦ ?_
    have hiff : W ^ 2 / 2 ≤ σ ↔ W ≤ c := by
      rw [hc, Real.le_sqrt hW.1.le (by linarith [hσ.1])]; constructor <;> intro h <;> linarith
    by_cases h : W ≤ c
    · rw [indicator_of_mem (show W ∈ Iic c from h), indicator_of_mem
        (show (W, σ) ∈ Sset from hiff.2 h)]
    · rw [indicator_of_notMem (show W ∉ Iic c from h), indicator_of_notMem
        (show (W, σ) ∉ Sset from fun h' ↦ h (hiff.1 h'))]
  rw [e0, setIntegral_indicator measurableSet_Iic,
    show Ioc 0 r ∩ Iic c = Ioc 0 c by
      ext W; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hcs⟩, h3⟩,
    ← intervalIntegral.integral_of_le hc0.le]
  have h := intervalIntegral.integral_comp_mul_left (fun W ↦ n77_e_gFz a P ω T (W, σ)) hc0.ne'
    (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  have h' : ∫ W in (0 : ℝ)..c, n77_e_gFz a P ω T (W, σ) =
      c • ∫ y in (0 : ℝ)..1, n77_e_gFz a P ω T (c * y, σ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  rw [h', n77_e_ghS, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [n77_e_gFz]
  have e3 : σ - (c * y) ^ 2 / 2 = (1 - y ^ 2) * σ := by rw [mul_pow, hc2]; ring
  rw [e3, mul_comm c y]
  ring

lemma n77_e_gnear_eq (hG : n77_e_gG a P ω r) (T : ℝ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) *
      n77_e_gNf a P ω T r W) volume 0 r ∧
    IntervalIntegrable (n77_e_ghS a P ω T) volume 0 (r ^ 2 / 2) ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * n77_e_gNf a P ω T r W =
      ∫ σ in (0 : ℝ)..(r ^ 2 / 2), n77_e_ghS a P ω T σ := by
  have hr := hG.pos
  have hI := n77_e_gintegrable_ind hG T
  have hL := hI.integral_prod_left
  have hR := hI.integral_prod_right
  have hA : ∀ᵐ W ∂(volume.restrict (Ioc (0 : ℝ) r)),
      ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (n77_e_gFz a P ω T) (W, σ) =
        cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * n77_e_gNf a P ω T r W :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun W hW ↦ n77_e_gslice_W T hW
  have hB : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2))),
      ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n77_e_gFz a P ω T) (W, σ) = n77_e_ghS a P ω T σ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ n77_e_gslice_sigma hr T hσ
  have hsg : 0 ≤ r ^ 2 / 2 := by positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 (hL.congr hA),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsg).2 (hR.congr hB), ?_⟩
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hsg,
    ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact integral_integral_swap (f := fun W σ ↦ Sset.indicator (n77_e_gFz a P ω T) (W, σ)) hI

lemma n77_e_ghS_sq (T : ℝ) {W : ℝ} (hW : 0 ≤ W) :
    (W : ℝ) • n77_e_ghS a P ω T (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * ((W : ℂ) ^ 2 * n77_e_gJf a P ω W) := by
  have e : √(2 * (W ^ 2 / 2)) = W := by
    rw [show 2 * (W ^ 2 / 2) = W ^ 2 by ring, Real.sqrt_sq hW]
  rw [n77_e_ghS, e, Complex.real_smul, n77_e_gJf]
  have e2 : ∀ y : ℝ, (1 - y ^ 2) * (W ^ 2 / 2) = (1 - y ^ 2) * W ^ 2 / 2 := fun y ↦ by ring
  simp_rw [e2]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / (T : ℂ)) = cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) := by
    congr 1; push_cast; ring
  rw [e3]; ring

lemma n77_e_gnear_eq_J (hG : n77_e_gG a P ω r) (T : ℝ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) *
      n77_e_gNf a P ω T r W) volume 0 r ∧
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) *
      ((W : ℂ) ^ 2 * n77_e_gJf a P ω W)) volume 0 r ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * n77_e_gNf a P ω T r W =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) *
        ((W : ℂ) ^ 2 * n77_e_gJf a P ω W) := by
  have hr := hG.pos
  obtain ⟨h1, h2, h3⟩ := n77_e_gnear_eq hG T
  obtain ⟨h4, h5⟩ := V211.subst_sq' hr (g := n77_e_ghS a P ω T)
  have hc : ∀ W ∈ [[(0 : ℝ), r]], (W : ℝ) • n77_e_ghS a P ω T (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) * ((W : ℂ) ^ 2 * n77_e_gJf a P ω W) := fun W hW ↦ by
    rw [uIcc_of_le hr.le] at hW; exact n77_e_ghS_sq T hW.1
  refine ⟨h1, (h5.2 h2).congr fun W hW ↦ hc W (uIoc_subset_uIcc hW), ?_⟩
  rw [h3, ← h4]; exact intervalIntegral.integral_congr hc

/-- The main term `∫₀^{r²/2} e^{−x/T}x^{−1/2}𝔟(x) dx` in the variable `W = (2x)^{1/2}`. -/
lemma n77_e_gmain_eq (hr : 0 < r) (T : ℝ) :
    ∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / (T : ℂ)) * (((√x)⁻¹ : ℝ) : ℂ) *
        n77_e_gBg a P ω (√(2 * x)) =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) *
        ((a W + a (-W)) + ω * (W : ℂ) ^ 2 * n77_e_gJf a P ω W) := by
  rw [← (V211.subst_sq' hr (g := fun x : ℝ ↦ cexp (-(x : ℂ) / (T : ℂ)) *
    (((√x)⁻¹ : ℝ) : ℂ) * n77_e_gBg a P ω (√(2 * x)))).1]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun W hW ↦ ?_)
  rw [uIoc_of_le hr.le] at hW
  have hW0 := hW.1
  have e1 : √(W ^ 2 / 2) = W / √2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hW0.le]
  have e2 : √(2 * (W ^ 2 / 2)) = W := by
    rw [show 2 * (W ^ 2 / 2) = W ^ 2 by ring, Real.sqrt_sq hW0.le]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / (T : ℂ)) = cexp (-(W : ℂ) ^ 2 / (2 * (T : ℂ))) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, n77_e_gBg, Complex.real_smul]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.2 hW0.ne'
  push_cast
  field_simp

end MockTheta.N77
