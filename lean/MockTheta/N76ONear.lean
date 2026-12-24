module

public import MockTheta.N71E2Piece
import Mathlib.Tactic

/-!
# v229 Lemma P297, step 4: Fubini on the lifts for a ray that is not the ray of `τ` (generic)

The computation of `MockTheta.N71E2Near`, `MockTheta.N71E2Piece` (step 6 of the proof of Lemma
P270 of v218) with a complex parameter `T` in place of the real `T = |τ|`: along the ray of the
direction `ω` (`|ω| = 1`) and for `τ = Tω`, `e^{−rω/τ} = e^{−r/T}` with `|e^{−r/T}| = e^{−rk}`,
`k = Re(1/T)` (for v229: `T = τ/e^{iψ₀}`, `k = 𝗄 = cos(φ − ψ₀)/|τ|`). Data: continuous `a, P`
with `(P(y), sω) ∈ Ω` on the triangle `0 ≤ s ≤ r²/2 − y²/2` (`n76_o_GD`; the hypothesis of
`N71E2Near` asks it on the rectangle `s ≤ r²/2`), `m(W, s) = a(W)E(P(W), sω) + a(−W)E(P(−W), sω)`:

* `n76_o_near_eq_J`, `n76_o_main_eq`: Fubini over the triangle and `σ = W²/2`;
* `n76_o_piece_eq`: `∫_{−r}^{r} e^{−y²/(2T)}a(y)(1 + ωL(y)) dy =
  ∫₀^{r²/2} e^{−x/T}x^{−1/2}𝔟(x) dx + ω∫₀^r e^{−W²/(2T)}F(W) dW`,
  `L(y) = ∫₀^∞ e^{−x/T}E(P(y), xω) dx`;
* `n76_o_generic`: if `|a| ≤ M_a`, `|E(P(y), xω)| ≤ c·e^{2(cx)^{1/2}}` and `k > 1`, the rest is at
  most `r·2M_a·c·e^c·e^{r²/2}·e^{−(r²/2)k}/(k − 1)`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open V210 (Econv Omega Sset)

variable {a P : ℝ → ℂ} {ω : ℂ} {r : ℝ}

/-- The hypotheses on the data `a, P` along `|y| ≤ r` and the direction `ω`. -/
structure n76_o_GD (a P : ℝ → ℂ) (ω : ℂ) (r : ℝ) : Prop where
  pos : 0 < r
  ca : Continuous a
  cP : Continuous P
  om : ∀ y ∈ Icc (-r) r, ∀ s : ℝ, 0 ≤ s → s ≤ r ^ 2 / 2 - y ^ 2 / 2 →
    ((P y, (s : ℂ) * ω) : ℂ × ℂ) ∈ Omega

/-- `m(W, s) = a(W)E(P(W), sω) + a(−W)E(P(−W), sω)` (`√2·ẽ(W²/2, s)` on the ray). -/
def n76_o_mS (a P : ℝ → ℂ) (ω : ℂ) (W s : ℝ) : ℂ :=
  a W * Econv (P W, (s : ℂ) * ω) + a (-W) * Econv (P (-W), (s : ℂ) * ω)

/-- `e^{−σ/T}m(W, σ − W²/2)` at `p = (W, σ)`. -/
def n76_o_Fz (a P : ℝ → ℂ) (ω : ℂ) (T : ℂ) (p : ℝ × ℝ) : ℂ :=
  cexp (-(p.2 : ℂ) / T) * n76_o_mS a P ω p.1 (p.2 - p.1 ^ 2 / 2)

/-- `h(σ) = e^{−σ/T}(2σ)^{1/2}∫₀¹ m(y(2σ)^{1/2}, (1 − y²)σ) dy`. -/
def n76_o_hS (a P : ℝ → ℂ) (ω : ℂ) (T : ℂ) (σ : ℝ) : ℂ :=
  cexp (-(σ : ℂ) / T) * ((√(2 * σ) : ℂ) *
    ∫ y in (0 : ℝ)..1, n76_o_mS a P ω (y * √(2 * σ)) ((1 - y ^ 2) * σ))

/-- `J(W) = ∫₀¹ m(yW, (1 − y²)W²/2) dy`. -/
def n76_o_Jf (a P : ℝ → ℂ) (ω : ℂ) (W : ℝ) : ℂ :=
  ∫ y in (0 : ℝ)..1, n76_o_mS a P ω (y * W) ((1 - y ^ 2) * W ^ 2 / 2)

/-- `N(W) = ∫₀^{r²/2 − W²/2} e^{−s/T}m(W, s) ds`. -/
def n76_o_Nf (a P : ℝ → ℂ) (ω : ℂ) (T : ℂ) (r W : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..(r ^ 2 / 2 - W ^ 2 / 2), cexp (-(s : ℂ) / T) * n76_o_mS a P ω W s

/-- `𝔟(W²/2) = ((a(W) + a(−W)) + ωW²J(W))/√2`. -/
def n76_o_Bg (a P : ℝ → ℂ) (ω : ℂ) (W : ℝ) : ℂ :=
  ((a W + a (-W)) + ω * (W : ℂ) ^ 2 * n76_o_Jf a P ω W) / (√2 : ℂ)


lemma n76_o_continuousAt_mS {X : Type*} [TopologicalSpace X] (hG : n76_o_GD a P ω r)
    {f g : X → ℝ} {x0 : X} (hf : ContinuousAt f x0) (hg : ContinuousAt g x0)
    (hW : f x0 ∈ Icc (-r) r) (h0 : 0 ≤ g x0)
    (h1 : g x0 ≤ r ^ 2 / 2 - f x0 ^ 2 / 2) :
    ContinuousAt (fun x ↦ n76_o_mS a P ω (f x) (g x)) x0 := by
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

lemma n76_o_continuousOn_Fz (hG : n76_o_GD a P ω r) (T : ℂ) :
    ContinuousOn (n76_o_Fz a P ω T) (V211.RsetR r) := by
  rintro p ⟨⟨⟨h1, h2⟩, ⟨-, h4⟩⟩, h5⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / T)).continuousAt.mul
    ?_
  have h5' : p.1 ^ 2 / 2 ≤ p.2 := h5
  exact n76_o_continuousAt_mS hG (f := fun p : ℝ × ℝ ↦ p.1)
    (g := fun p : ℝ × ℝ ↦ p.2 - p.1 ^ 2 / 2) (by fun_prop) (by fun_prop)
    ⟨by linarith [hG.pos], h2⟩ (by linarith) (by linarith)

lemma n76_o_integrable_ind (hG : n76_o_GD a P ω r) (T : ℂ) :
    Integrable (Sset.indicator (n76_o_Fz a P ω T))
      ((volume.restrict (Ioc (0 : ℝ) r)).prod (volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2)))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := (V211.isCompact_RsetR r).exists_bound_of_continuousOn
    (n76_o_continuousOn_Fz hG T)
  have hsub : V211.TboxR r ⊆ Icc 0 r ×ˢ Icc 0 (r ^ 2 / 2) :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hT : volume (V211.TboxR r) < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmS : MeasurableSet Sset := V210.isClosed_Sset.measurableSet
  have hmT : MeasurableSet (V211.TboxR r) := measurableSet_Ioc.prod measurableSet_Ioc
  refine IntegrableOn.of_bound hT ?_ (max M 0) ?_
  · rw [aestronglyMeasurable_indicator_iff hmS, Measure.restrict_restrict hmS]
    have hsub2 : Sset ∩ V211.TboxR r ⊆ V211.RsetR r := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
    exact ((n76_o_continuousOn_Fz hG T).mono hsub2).aestronglyMeasurable (hmS.inter hmT)
  · refine ae_restrict_of_forall_mem hmT fun p hp ↦ ?_
    by_cases hS : p ∈ Sset
    · rw [indicator_of_mem hS]; exact (hM p ⟨hsub hp, hS⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hS, norm_zero]; exact le_max_right _ _

lemma n76_o_slice_W (T : ℂ) {W : ℝ} (hW : W ∈ Ioc 0 r) :
    ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (n76_o_Fz a P ω T) (W, σ) =
      cexp (-(W : ℂ) ^ 2 / (2 * T)) * n76_o_Nf a P ω T r W := by
  have hW2 := V211.W_sq_le' hW.1.le hW.2
  have e1 : (fun σ ↦ Sset.indicator (n76_o_Fz a P ω T) (W, σ)) =
      (Ici (W ^ 2 / 2)).indicator (fun σ ↦ n76_o_Fz a P ω T (W, σ)) := by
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
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW2, n76_o_Nf,
    ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_right (fun σ ↦ n76_o_Fz a P ω T (W, σ))
    (W ^ 2 / 2) (a := 0) (b := r ^ 2 / 2 - W ^ 2 / 2)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [n76_o_Fz]
  rw [show x + W ^ 2 / 2 - W ^ 2 / 2 = x by ring, ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma n76_o_slice_sigma (hr : 0 < r) (T : ℂ) {σ : ℝ} (hσ : σ ∈ Ioc 0 (r ^ 2 / 2)) :
    ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n76_o_Fz a P ω T) (W, σ) = n76_o_hS a P ω T σ := by
  set c := √(2 * σ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hc2 : c ^ 2 = 2 * σ := Real.sq_sqrt (by linarith [hσ.1])
  have hcs : c ≤ r := by
    rw [hc, ← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt (by linarith [hσ.2])
  have e0 : ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n76_o_Fz a P ω T) (W, σ) =
      ∫ W in Ioc (0 : ℝ) r, (Iic c).indicator (fun W ↦ n76_o_Fz a P ω T (W, σ)) W := by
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
  have h := intervalIntegral.integral_comp_mul_left (fun W ↦ n76_o_Fz a P ω T (W, σ)) hc0.ne'
    (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  have h' : ∫ W in (0 : ℝ)..c, n76_o_Fz a P ω T (W, σ) =
      c • ∫ y in (0 : ℝ)..1, n76_o_Fz a P ω T (c * y, σ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  rw [h', n76_o_hS, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [n76_o_Fz]
  have e3 : σ - (c * y) ^ 2 / 2 = (1 - y ^ 2) * σ := by rw [mul_pow, hc2]; ring
  rw [e3, mul_comm c y]
  ring

lemma n76_o_near_eq (hG : n76_o_GD a P ω r) (T : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * T)) *
      n76_o_Nf a P ω T r W) volume 0 r ∧
    IntervalIntegrable (n76_o_hS a P ω T) volume 0 (r ^ 2 / 2) ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * T)) * n76_o_Nf a P ω T r W =
      ∫ σ in (0 : ℝ)..(r ^ 2 / 2), n76_o_hS a P ω T σ := by
  have hr := hG.pos
  have hI := n76_o_integrable_ind hG T
  have hL := hI.integral_prod_left
  have hR := hI.integral_prod_right
  have hA : ∀ᵐ W ∂(volume.restrict (Ioc (0 : ℝ) r)),
      ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (n76_o_Fz a P ω T) (W, σ) =
        cexp (-(W : ℂ) ^ 2 / (2 * T)) * n76_o_Nf a P ω T r W :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun W hW ↦ n76_o_slice_W T hW
  have hB : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2))),
      ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n76_o_Fz a P ω T) (W, σ) = n76_o_hS a P ω T σ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ n76_o_slice_sigma hr T hσ
  have hsg : 0 ≤ r ^ 2 / 2 := by positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 (hL.congr hA),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsg).2 (hR.congr hB), ?_⟩
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hsg,
    ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact integral_integral_swap (f := fun W σ ↦ Sset.indicator (n76_o_Fz a P ω T) (W, σ)) hI

lemma n76_o_hS_sq (T : ℂ) {W : ℝ} (hW : 0 ≤ W) :
    (W : ℝ) • n76_o_hS a P ω T (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * T)) * ((W : ℂ) ^ 2 * n76_o_Jf a P ω W) := by
  have e : √(2 * (W ^ 2 / 2)) = W := by
    rw [show 2 * (W ^ 2 / 2) = W ^ 2 by ring, Real.sqrt_sq hW]
  rw [n76_o_hS, e, Complex.real_smul, n76_o_Jf]
  have e2 : ∀ y : ℝ, (1 - y ^ 2) * (W ^ 2 / 2) = (1 - y ^ 2) * W ^ 2 / 2 := fun y ↦ by ring
  simp_rw [e2]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / T) = cexp (-(W : ℂ) ^ 2 / (2 * T)) := by
    congr 1; push_cast; ring
  rw [e3]; ring

lemma n76_o_near_eq_J (hG : n76_o_GD a P ω r) (T : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * T)) *
      n76_o_Nf a P ω T r W) volume 0 r ∧
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * T)) *
      ((W : ℂ) ^ 2 * n76_o_Jf a P ω W)) volume 0 r ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * T)) * n76_o_Nf a P ω T r W =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * T)) *
        ((W : ℂ) ^ 2 * n76_o_Jf a P ω W) := by
  have hr := hG.pos
  obtain ⟨h1, h2, h3⟩ := n76_o_near_eq hG T
  obtain ⟨h4, h5⟩ := V211.subst_sq' hr (g := n76_o_hS a P ω T)
  have hc : ∀ W ∈ [[(0 : ℝ), r]], (W : ℝ) • n76_o_hS a P ω T (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * T)) * ((W : ℂ) ^ 2 * n76_o_Jf a P ω W) := fun W hW ↦ by
    rw [uIcc_of_le hr.le] at hW; exact n76_o_hS_sq T hW.1
  refine ⟨h1, (h5.2 h2).congr fun W hW ↦ hc W (uIoc_subset_uIcc hW), ?_⟩
  rw [h3, ← h4]; exact intervalIntegral.integral_congr hc

/-- The main term `∫₀^{r²/2} e^{−x/T}x^{−1/2}𝔟(x) dx` in the variable `W = (2x)^{1/2}`. -/
lemma n76_o_main_eq (hr : 0 < r) (T : ℂ) :
    ∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / T) * (((√x)⁻¹ : ℝ) : ℂ) *
        n76_o_Bg a P ω (√(2 * x)) =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * T)) *
        ((a W + a (-W)) + ω * (W : ℂ) ^ 2 * n76_o_Jf a P ω W) := by
  rw [← (V211.subst_sq' hr (g := fun x : ℝ ↦ cexp (-(x : ℂ) / T) *
    (((√x)⁻¹ : ℝ) : ℂ) * n76_o_Bg a P ω (√(2 * x)))).1]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun W hW ↦ ?_)
  rw [uIoc_of_le hr.le] at hW
  have hW0 := hW.1
  have e1 : √(W ^ 2 / 2) = W / √2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hW0.le]
  have e2 : √(2 * (W ^ 2 / 2)) = W := by
    rw [show 2 * (W ^ 2 / 2) = W ^ 2 by ring, Real.sqrt_sq hW0.le]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / T) = cexp (-(W : ℂ) ^ 2 / (2 * T)) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, n76_o_Bg, Complex.real_smul]
  have h2 : (0 : ℝ) < √2 := by positivity
  have h2' : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 h2.ne'
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.2 hW0.ne'
  push_cast
  field_simp

/-- `L(y) = ∫₀^∞ e^{−x/T}E(P(y), xω) dx`. -/
def n76_o_Lap (P : ℝ → ℂ) (ω : ℂ) (T : ℂ) (y : ℝ) : ℂ :=
  ∫ x in Ioi (0 : ℝ), cexp (-(x : ℂ) / T) * Econv (P y, (x : ℂ) * ω)

/-- The part `x > r²/2 − W²/2` of the folded Laplace integral at `W`. -/
def n76_o_Far (a P : ℝ → ℂ) (ω : ℂ) (T : ℂ) (r W : ℝ) : ℂ :=
  ∫ x : ℝ in Ioi (r ^ 2 / 2 - W ^ 2 / 2), cexp (-(x : ℂ) / T) * n76_o_mS a P ω W x

/-- The integrand of the piece: `e^{−y²/(2T)}a(y)(1 + ωL(y))`. -/
def n76_o_K (a P : ℝ → ℂ) (ω : ℂ) (T : ℂ) (y : ℝ) : ℂ :=
  cexp (-(y : ℂ) ^ 2 / (2 * T)) * (a y * (1 + ω * n76_o_Lap P ω T y))


lemma n76_o_fold {k : ℝ → ℂ} {b : ℝ} (hb : 0 ≤ b) (hk : IntervalIntegrable k volume (-b) b) :
    IntervalIntegrable (fun s ↦ k s + k (-s)) volume 0 b ∧
      ∫ s in (-b)..b, k s = ∫ s in (0 : ℝ)..b, (k s + k (-s)) := by
  have h1 : IntervalIntegrable k volume (-b) 0 :=
    hk.mono_set (by rw [uIcc_of_le (by linarith), uIcc_of_le (by linarith)]
                    exact Icc_subset_Icc le_rfl hb)
  have h2 : IntervalIntegrable k volume 0 b :=
    hk.mono_set (by rw [uIcc_of_le hb, uIcc_of_le (by linarith)]
                    exact Icc_subset_Icc (by linarith) le_rfl)
  have h3 : IntervalIntegrable (fun s ↦ k (-s)) volume 0 b := by
    have := (IntervalIntegrable.iff_comp_neg (f := k) (a := -b) (b := 0)).1 h1
    rw [neg_neg, neg_zero] at this
    exact this.symm
  refine ⟨h2.add h3, ?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add h2 h3, add_comm]
  congr 1
  rw [intervalIntegral.integral_comp_neg]; simp

/-! ### The piece -/

lemma n76_o_pointwise (T : ℂ)
    (hL : ∀ y ∈ Icc (-r) r, IntegrableOn
      (fun x : ℝ ↦ cexp (-(x : ℂ) / T) * Econv (P y, (x : ℂ) * ω)) (Ioi 0))
    {W : ℝ} (hW : W ∈ Icc 0 r) :
    a W * n76_o_Lap P ω T W + a (-W) * n76_o_Lap P ω T (-W) =
      n76_o_Nf a P ω T r W + n76_o_Far a P ω T r W := by
  set X := r ^ 2 / 2 - W ^ 2 / 2
  have hX0 : 0 ≤ X := by have := V211.W_sq_le' hW.1 hW.2; simp only [X]; linarith
  set f : ℝ → ℝ → ℂ := fun y x ↦ cexp (-(x : ℂ) / T) * Econv (P y, (x : ℂ) * ω)
  have hW1 : W ∈ Icc (-r) r := ⟨by linarith [hW.1, hW.2], hW.2⟩
  have hW2 : -W ∈ Icc (-r) r := ⟨by linarith [hW.2], by linarith [hW.1, hW.2]⟩
  have i1 := hL W hW1
  have i2 := hL (-W) hW2
  have j1 : IntervalIntegrable (f W) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX0).2 (i1.mono_set Ioc_subset_Ioi_self)
  have j2 : IntervalIntegrable (f (-W)) volume 0 X :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hX0).2 (i2.mono_set Ioc_subset_Ioi_self)
  have k1 : IntegrableOn (f W) (Ioi X) := i1.mono_set (Ioi_subset_Ioi hX0)
  have k2 : IntegrableOn (f (-W)) (Ioi X) := i2.mono_set (Ioi_subset_Ioi hX0)
  have s1 : n76_o_Lap P ω T W = (∫ x in (0 : ℝ)..X, f W x) + ∫ x in Ioi X, f W x :=
    (intervalIntegral.integral_interval_add_Ioi i1 k1).symm
  have s2 : n76_o_Lap P ω T (-W) = (∫ x in (0 : ℝ)..X, f (-W) x) + ∫ x in Ioi X, f (-W) x :=
    (intervalIntegral.integral_interval_add_Ioi i2 k2).symm
  have hN : n76_o_Nf a P ω T r W =
      a W * (∫ x in (0 : ℝ)..X, f W x) + a (-W) * ∫ x in (0 : ℝ)..X, f (-W) x := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add (j1.const_mul _) (j2.const_mul _), n76_o_Nf]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [f, n76_o_mS]; ring
  have hF : n76_o_Far a P ω T r W =
      a W * (∫ x in Ioi X, f W x) + a (-W) * ∫ x in Ioi X, f (-W) x := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (k1.const_mul _) (k2.const_mul _), n76_o_Far]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [f, n76_o_mS]; ring
  rw [hN, hF, s1, s2]; ring

/-- The piece: main term plus `ω∫₀^r e^{−W²/(2T)}F(W) dW`. -/
lemma n76_o_piece_eq (hG : n76_o_GD a P ω r) (T : ℂ)
    (hL : ∀ y ∈ Icc (-r) r, IntegrableOn
      (fun x : ℝ ↦ cexp (-(x : ℂ) / T) * Econv (P y, (x : ℂ) * ω)) (Ioi 0))
    (hk : IntervalIntegrable (n76_o_K a P ω T) volume (-r) r) :
    ∫ y in (-r)..r, n76_o_K a P ω T y =
      (∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / T) * (((√x)⁻¹ : ℝ) : ℂ) *
        n76_o_Bg a P ω (√(2 * x))) +
      ω * ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * T)) * n76_o_Far a P ω T r W := by
  have hr := hG.pos
  set g : ℝ → ℂ := fun W ↦ cexp (-(W : ℂ) ^ 2 / (2 * T))
  have hgc : Continuous g := by fun_prop
  obtain ⟨htot, hfold⟩ := n76_o_fold hr.le hk
  rw [hfold, n76_o_main_eq hr]
  have hT : ∀ W ∈ [[(0 : ℝ), r]], n76_o_K a P ω T W + n76_o_K a P ω T (-W) =
      g W * (a W + a (-W)) + ω * (g W * n76_o_Nf a P ω T r W) +
        ω * (g W * n76_o_Far a P ω T r W) := by
    intro W hW
    rw [uIcc_of_le hr.le] at hW
    have hp := n76_o_pointwise (a := a) T hL hW
    simp only [n76_o_K, g]
    rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl, neg_sq]
    linear_combination (cexp (-(W : ℂ) ^ 2 / (2 * T))) * ω * hp
  obtain ⟨hN, hJ, hNJ⟩ := n76_o_near_eq_J hG T
  have hA : IntervalIntegrable (fun W ↦ g W * (a W + a (-W))) volume 0 r :=
    (hgc.mul (hG.ca.add (hG.ca.comp continuous_neg))).intervalIntegrable _ _
  have hF : IntervalIntegrable (fun W ↦ ω * (g W * n76_o_Far a P ω T r W)) volume 0 r := by
    have h := (htot.sub hA).sub (hN.const_mul ω)
    refine h.congr fun W hW ↦ ?_
    have := hT W (uIoc_subset_uIcc hW)
    change _ - _ - _ = _
    rw [this]; ring
  rw [intervalIntegral.integral_congr hT,
    intervalIntegral.integral_add (hA.add (hN.const_mul ω)) hF,
    intervalIntegral.integral_add hA (hN.const_mul ω), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, hNJ, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add hA (hJ.const_mul ω)]
  congr 1
  refine intervalIntegral.integral_congr fun W _ ↦ ?_
  simp only [g]; ring

/-! ### Bounds (`k = Re(1/T) > 1`) -/

lemma n76_o_norm_cexp_div (x : ℝ) (T : ℂ) :
    ‖cexp (-(x : ℂ) / T)‖ = Real.exp (-(x * (1 / T).re)) := by
  rw [norm_exp, show -(x : ℂ) / T = -((x : ℂ) * (1 / T)) by ring, neg_re, re_ofReal_mul]

lemma n76_o_norm_gauss (y : ℝ) {T : ℂ} (hk : 0 < (1 / T).re) :
    ‖cexp (-(y : ℂ) ^ 2 / (2 * T))‖ ≤ 1 := by
  rw [norm_exp, Real.exp_le_one_iff,
    show -(y : ℂ) ^ 2 / (2 * T) = -(((y ^ 2 / 2 : ℝ) : ℂ) * (1 / T)) by push_cast; ring, neg_re,
    re_ofReal_mul]
  have : 0 ≤ y ^ 2 / 2 := by positivity
  nlinarith

lemma n76_o_lap_pt {c x : ℝ} {T : ℂ} (hc : 0 ≤ c) (hx : 0 ≤ x) {E : ℂ}
    (hE : ‖E‖ ≤ c * Real.exp (2 * √(c * x))) :
    ‖cexp (-(x : ℂ) / T) * E‖ ≤ c * Real.exp c * Real.exp (-((1 / T).re - 1) * x) := by
  rw [norm_mul, n76_o_norm_cexp_div]
  have h2 : 2 * √(c * x) ≤ 1 * x + c / 1 := V210.two_sqrt_le hc hx one_pos
  calc Real.exp (-(x * (1 / T).re)) * ‖E‖ ≤
        Real.exp (-(x * (1 / T).re)) * (c * Real.exp (1 * x + c / 1)) := by
        gcongr; exact hE.trans (by gcongr)
    _ = c * Real.exp c * Real.exp (-((1 / T).re - 1) * x) := by
        rw [mul_left_comm, mul_assoc, ← Real.exp_add, ← Real.exp_add]
        congr 2; ring

lemma n76_o_measurable_F (hP : Continuous P) (T : ℂ) :
    Measurable fun q : ℝ × ℝ ↦ cexp (-(q.2 : ℂ) / T) * Econv (P q.1, (q.2 : ℂ) * ω) := by
  refine (by fun_prop : Continuous fun q : ℝ × ℝ ↦ cexp (-(q.2 : ℂ) / T)).measurable.mul
    (N71.n71_e2_measurable_Econv.comp ?_)
  exact (by fun_prop : Continuous fun q : ℝ × ℝ ↦ ((P q.1, (q.2 : ℂ) * ω) : ℂ × ℂ)).measurable

lemma n76_o_integrableOn_lap (hP : Continuous P) {c : ℝ} {T : ℂ} (hc : 0 ≤ c)
    (hk : 1 < (1 / T).re) {y : ℝ}
    (hE : ∀ x : ℝ, 0 ≤ x → ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x))) :
    IntegrableOn (fun x : ℝ ↦ cexp (-(x : ℂ) / T) * Econv (P y, (x : ℂ) * ω)) (Ioi 0) := by
  have hb : 0 < (1 / T).re - 1 := by linarith
  have hm : Measurable fun x : ℝ ↦ cexp (-(x : ℂ) / T) * Econv (P y, (x : ℂ) * ω) :=
    (n76_o_measurable_F hP T).comp (by fun_prop : Measurable fun x : ℝ ↦ ((y, x) : ℝ × ℝ))
  refine ((exp_neg_integrableOn_Ioi 0 hb).const_mul (c * Real.exp c)).mono'
    hm.aestronglyMeasurable ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x hx ↦ ?_)
  exact n76_o_lap_pt hc (le_of_lt hx) (hE x (le_of_lt hx))

lemma n76_o_integral_exp_Ioi {b : ℝ} (hb : 0 < b) (X : ℝ) :
    ∫ x in Ioi X, Real.exp (-b * x) = Real.exp (-b * X) / b := by
  rw [integral_exp_mul_Ioi (by linarith) X]; field_simp

lemma n76_o_norm_Lap_le {c : ℝ} {T : ℂ} (hc : 0 ≤ c) (hk : 1 < (1 / T).re) {y : ℝ}
    (hE : ∀ x : ℝ, 0 ≤ x → ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x))) :
    ‖n76_o_Lap P ω T y‖ ≤ c * Real.exp c / ((1 / T).re - 1) := by
  have hb : 0 < (1 / T).re - 1 := by linarith
  have h := norm_integral_le_of_norm_le
    ((exp_neg_integrableOn_Ioi 0 hb).const_mul (c * Real.exp c))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : 0 < x) ↦
      n76_o_lap_pt (T := T) hc (le_of_lt hx) (hE x (le_of_lt hx))))
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, n76_o_integral_exp_Ioi hb, mul_zero, Real.exp_zero]
  ring

lemma n76_o_intervalIntegrable_K (hG : n76_o_GD a P ω r) (hω : ‖ω‖ = 1) {c Ma : ℝ} {T : ℂ}
    (hc : 0 ≤ c) (hMa : ∀ y ∈ Icc (-r) r, ‖a y‖ ≤ Ma)
    (hE : ∀ y ∈ Icc (-r) r, ∀ x : ℝ, 0 ≤ x →
      ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x)))
    (hk : 1 < (1 / T).re) :
    IntervalIntegrable (n76_o_K a P ω T) volume (-r) r := by
  have hr := hG.pos
  have hb : 0 < (1 / T).re - 1 := by linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)]
  have hLm : StronglyMeasurable (n76_o_Lap P ω T) :=
    (n76_o_measurable_F hG.cP T).stronglyMeasurable.integral_prod_right'
      (ν := volume.restrict (Ioi (0 : ℝ)))
  have hm : AEStronglyMeasurable (n76_o_K a P ω T) (volume.restrict (Ioc (-r) r)) := by
    exact (by fun_prop : Continuous fun y : ℝ ↦ cexp (-(y : ℂ) ^ 2 / (2 * T)))
      |>.aestronglyMeasurable.mul (hG.ca.aestronglyMeasurable.mul
        (aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul hLm.aestronglyMeasurable)))
  refine IntegrableOn.of_bound measure_Ioc_lt_top hm
    (Ma * (1 + c * Real.exp c / ((1 / T).re - 1))) ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc fun y hy ↦ ?_
  have hy' : y ∈ Icc (-r) r := Ioc_subset_Icc_self hy
  have hg := n76_o_norm_gauss y (T := T) (by linarith)
  have hl := n76_o_norm_Lap_le hc hk (hE y hy')
  have h1 : ‖1 + ω * n76_o_Lap P ω T y‖ ≤ 1 + c * Real.exp c / ((1 / T).re - 1) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_one, norm_mul, hω, one_mul]; linarith
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa y hy')
  rw [n76_o_K, norm_mul, norm_mul]
  calc ‖cexp (-(y : ℂ) ^ 2 / (2 * T))‖ * (‖a y‖ * ‖1 + ω * n76_o_Lap P ω T y‖)
      ≤ 1 * (Ma * (1 + c * Real.exp c / ((1 / T).re - 1))) := by
        gcongr
        exact hMa y hy'
    _ = _ := one_mul _

lemma n76_o_norm_Far_le {c Ma : ℝ} {T : ℂ} (hc : 0 ≤ c) (hMa : ∀ y ∈ Icc (-r) r, ‖a y‖ ≤ Ma)
    (hE : ∀ y ∈ Icc (-r) r, ∀ x : ℝ, 0 ≤ x →
      ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x)))
    (hk : 1 < (1 / T).re) {W : ℝ} (hW : W ∈ Icc 0 r) :
    ‖n76_o_Far a P ω T r W‖ ≤ 2 * Ma * (c * Real.exp c) / ((1 / T).re - 1) *
      Real.exp (-((1 / T).re - 1) * (r ^ 2 / 2 - W ^ 2 / 2)) := by
  set X := r ^ 2 / 2 - W ^ 2 / 2
  set b := (1 / T).re - 1
  have hb : 0 < b := by simp only [b]; linarith
  have hW1 : W ∈ Icc (-r) r := ⟨by linarith [hW.1, hW.2], hW.2⟩
  have hW2 : -W ∈ Icc (-r) r := ⟨by linarith [hW.2], by linarith [hW.1, hW.2]⟩
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa W hW1)
  have hX0 : 0 ≤ X := by have := V211.W_sq_le' hW.1 hW.2; simp only [X]; linarith
  rw [n76_o_Far]
  have h := norm_integral_le_of_norm_le
    (f := fun x : ℝ ↦ cexp (-(x : ℂ) / T) * n76_o_mS a P ω W x)
    ((exp_neg_integrableOn_Ioi X hb).const_mul (2 * Ma * (c * Real.exp c)))
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun x (hx : X < x) ↦ by
      have hx0 : 0 ≤ x := hX0.trans hx.le
      have e1 := n76_o_lap_pt (T := T) hc hx0 (hE W hW1 x hx0)
      have e2 := n76_o_lap_pt (T := T) hc hx0 (hE (-W) hW2 x hx0)
      have e : cexp (-(x : ℂ) / T) * n76_o_mS a P ω W x =
          a W * (cexp (-(x : ℂ) / T) * Econv (P W, (x : ℂ) * ω)) +
            a (-W) * (cexp (-(x : ℂ) / T) * Econv (P (-W), (x : ℂ) * ω)) := by
        rw [n76_o_mS]; ring
      rw [e]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul (a W), norm_mul (a (-W))]
      have h1 := hMa W hW1
      have h2 := hMa (-W) hW2
      calc ‖a W‖ * ‖cexp (-(x : ℂ) / T) * Econv (P W, (x : ℂ) * ω)‖ +
            ‖a (-W)‖ * ‖cexp (-(x : ℂ) / T) * Econv (P (-W), (x : ℂ) * ω)‖
          ≤ Ma * (c * Real.exp c * Real.exp (-b * x)) +
            Ma * (c * Real.exp c * Real.exp (-b * x)) := by gcongr
        _ = 2 * Ma * (c * Real.exp c) * Real.exp (-b * x) := by ring))
  refine h.trans (le_of_eq ?_)
  rw [integral_const_mul, n76_o_integral_exp_Ioi hb]
  ring

/-- The generic part of step 4: the piece minus the main term is
`O(e^{−(r²/2)k}/(k − 1))`, `k = Re(1/T) > 1`. -/
theorem n76_o_generic (hG : n76_o_GD a P ω r) (hω : ‖ω‖ = 1) {c Ma : ℝ} {T : ℂ} (hc : 0 ≤ c)
    (hMa : ∀ y ∈ Icc (-r) r, ‖a y‖ ≤ Ma)
    (hE : ∀ y ∈ Icc (-r) r, ∀ x : ℝ, 0 ≤ x →
      ‖Econv (P y, (x : ℂ) * ω)‖ ≤ c * Real.exp (2 * √(c * x)))
    (hk : 1 < (1 / T).re) :
    ‖(∫ y in (-r)..r, n76_o_K a P ω T y) -
        ∫ x in (0 : ℝ)..(r ^ 2 / 2), cexp (-(x : ℂ) / T) * (((√x)⁻¹ : ℝ) : ℂ) *
          n76_o_Bg a P ω (√(2 * x))‖ ≤
      r * (2 * Ma * (c * Real.exp c) * Real.exp (r ^ 2 / 2)) / ((1 / T).re - 1) *
        Real.exp (-(r ^ 2 / 2 * (1 / T).re)) := by
  have hr := hG.pos
  set b := (1 / T).re - 1
  have hb : 0 < b := by simp only [b]; linarith
  have hL : ∀ y ∈ Icc (-r) r, IntegrableOn
      (fun x : ℝ ↦ cexp (-(x : ℂ) / T) * Econv (P y, (x : ℂ) * ω)) (Ioi 0) :=
    fun y hy ↦ n76_o_integrableOn_lap hG.cP hc hk (hE y hy)
  rw [n76_o_piece_eq hG T hL (n76_o_intervalIntegrable_K hG hω hc hMa hE hk),
    add_sub_cancel_left, norm_mul, hω, one_mul]
  have hMa0 : 0 ≤ Ma := (norm_nonneg _).trans (hMa 0 ⟨by linarith, hr.le⟩)
  have hb2 : ∀ W ∈ Ι (0 : ℝ) r, ‖cexp (-(W : ℂ) ^ 2 / (2 * T)) * n76_o_Far a P ω T r W‖ ≤
      2 * Ma * (c * Real.exp c) * Real.exp (r ^ 2 / 2) / b *
        Real.exp (-(r ^ 2 / 2 * (1 / T).re)) := by
    intro W hW
    rw [uIoc_of_le hr.le] at hW
    have hW' : W ∈ Icc 0 r := ⟨hW.1.le, hW.2⟩
    have hF := n76_o_norm_Far_le hc hMa hE hk hW'
    rw [norm_mul, show -(W : ℂ) ^ 2 / (2 * T) = -(((W ^ 2 / 2 : ℝ) : ℂ) * (1 / T)) by
      push_cast; ring, norm_exp, neg_re, re_ofReal_mul]
    have hX : r ^ 2 / 2 - W ^ 2 / 2 ≤ r ^ 2 / 2 := by nlinarith [sq_nonneg W]
    calc Real.exp (-(W ^ 2 / 2 * (1 / T).re)) * ‖n76_o_Far a P ω T r W‖
        ≤ Real.exp (-(W ^ 2 / 2 * (1 / T).re)) * (2 * Ma * (c * Real.exp c) / b *
            Real.exp (-b * (r ^ 2 / 2 - W ^ 2 / 2))) := by gcongr
      _ = 2 * Ma * (c * Real.exp c) / b * Real.exp (r ^ 2 / 2 - W ^ 2 / 2) *
            Real.exp (-(r ^ 2 / 2 * (1 / T).re)) := by
          have key : Real.exp (-(W ^ 2 / 2 * (1 / T).re)) *
              Real.exp (-b * (r ^ 2 / 2 - W ^ 2 / 2)) =
              Real.exp (r ^ 2 / 2 - W ^ 2 / 2) * Real.exp (-(r ^ 2 / 2 * (1 / T).re)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [b]; ring
          calc _ = 2 * Ma * (c * Real.exp c) / b * (Real.exp (-(W ^ 2 / 2 * (1 / T).re)) *
                Real.exp (-b * (r ^ 2 / 2 - W ^ 2 / 2))) := by ring
            _ = _ := by rw [key]; ring
      _ ≤ 2 * Ma * (c * Real.exp c) / b * Real.exp (r ^ 2 / 2) *
            Real.exp (-(r ^ 2 / 2 * (1 / T).re)) := by gcongr
      _ = _ := by ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb2).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos hr]; ring

end MockTheta.N76
