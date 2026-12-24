module

public import MockTheta.N76PU
import Mathlib.Tactic

/-!
# v232 Lemma P304 (b): the piece `Γ₀ = u([−𝗌₀, 𝗌₀])` of the path

The computation of the piece `Γ₀` in the proof of Lemma P242 (b) of v210 (`V210.piece_eq`,
`V210.norm_eps1_le`) with `σ₁ = γ₀ = A₀`, `𝗌₁ = 𝗌₀ = (2A₀)^{1/2}`, the extension `u` of the path of
Lemma P303 (`n76_qd_HypU`), `E` holomorphic on `Ω′` instead of `Ω`, and `|σ| ≤ Λ` for any `Λ`:
`∫_{Γ₀} = e^{A₀/τ}[∫₀^{A₀} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ + ε₁]` with `|ε₁| ≤ C·t·e^{−A₀ϰ}`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory Metric
open scoped Interval

noncomputable section

namespace MockTheta.N76

open MockTheta.V210

section

variable {U : ℂ → ℂ} {δ : ℝ}

lemma n76_qd_Fint_path (hU : n76_qd_HypU U δ) {τ : ℂ} (hτ : 0 < τ.re) {s : ℝ}
    (hs : |s| ≤ n76_qd_S) :
    Fint τ (U s) * deriv U s =
      cexp (A0 / τ) * (cexp (-(s : ℂ) ^ 2 / (2 * τ)) * (aS U s * (1 + LapE τ (U s)))) := by
  rw [Fint_eq hτ (hU.im_pos _ (n76_qd_mem_N hU.pos hs)), hU.phi hs, aS]
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have e : cexp ((A0 - (s : ℂ) ^ 2 / 2) / τ) =
      cexp (A0 / τ) * cexp (-(s : ℂ) ^ 2 / (2 * τ)) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [e]; ring

lemma n76_qd_mem_Om_of (hU : n76_qd_HypU U δ) {z x : ℂ} (hz : z ∈ n76_qd_N δ) (hx : x.im = 0) :
    ((U z, x) : ℂ × ℂ) ∈ n76_qd_Om :=
  ⟨hU.im_pos _ hz, by rw [hx, abs_zero]; exact mul_pos Real.pi_pos (hU.im_pos _ hz)⟩

lemma n76_qd_continuousAt_mS {X : Type*} [TopologicalSpace X] (hU : n76_qd_HypU U δ)
    {f g : X → ℂ} {x0 : X} (hf : ContinuousAt f x0) (hg : ContinuousAt g x0)
    (hfN : f x0 ∈ n76_qd_N δ) (hgr : (g x0).im = 0) :
    ContinuousAt (fun x ↦ mS U (f x) (g x)) x0 := by
  have hfN' := n76_qd_neg_mem_N hfN
  have hO1 := n76_qd_mem_Om_of hU hfN hgr
  have hO2 := n76_qd_mem_Om_of hU hfN' hgr
  have hE : ∀ p ∈ n76_qd_Om, ContinuousAt Econv p := fun p hp ↦
    ((n76_qd_Econv_diff p hp).differentiableAt (n76_qd_isOpen_Om.mem_nhds hp)).continuousAt
  have c1 : ContinuousAt (fun x ↦ aS U (f x)) x0 :=
    ContinuousAt.comp (g := aS U) (f := f) (hU.diffAt_aS hfN).continuousAt hf
  have c2 : ContinuousAt (fun x ↦ aS U (-f x)) x0 :=
    ContinuousAt.comp (g := aS U) (f := fun x ↦ -f x) (hU.diffAt_aS hfN').continuousAt hf.neg
  have c3 : ContinuousAt (fun x ↦ Econv (U (f x), g x)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((U (f x), g x) : ℂ × ℂ)) (hE _ hO1)
      ((ContinuousAt.comp (g := U) (f := f) (hU.diffAt hfN).continuousAt hf).prodMk hg)
  have c4 : ContinuousAt (fun x ↦ Econv (U (-f x), g x)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((U (-f x), g x) : ℂ × ℂ)) (hE _ hO2)
      ((ContinuousAt.comp (g := U) (f := fun x ↦ -f x) (hU.diffAt hfN').continuousAt
        hf.neg).prodMk hg)
  exact (c1.mul c3).add (c2.mul c4)

/-! ### The part `r + s ≤ A₀` of the double integral -/

/-- The closed region `0 ≤ W ≤ 𝗌₀`, `W²/2 ≤ σ ≤ A₀`. -/
def n76_qd_Rset : Set (ℝ × ℝ) := (Icc 0 n76_qd_S ×ˢ Icc 0 A0) ∩ Sset

lemma n76_qd_isCompact_Rset : IsCompact n76_qd_Rset :=
  (isCompact_Icc.prod isCompact_Icc).inter_right isClosed_Sset

lemma n76_qd_W_sq_le {W : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ n76_qd_S) : W ^ 2 / 2 ≤ A0 :=
  n76_qd_sq_lt (by rwa [abs_of_nonneg h0])

lemma n76_qd_continuousOn_Fz (hU : n76_qd_HypU U δ) (τ : ℂ) :
    ContinuousOn (Fz U τ) n76_qd_Rset := by
  rintro p ⟨⟨⟨h1, h2⟩, -⟩, -⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / τ)).continuousAt.mul ?_
  exact n76_qd_continuousAt_mS hU (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ))
    (g := fun p : ℝ × ℝ ↦ ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ)) (by fun_prop) (by fun_prop)
    (n76_qd_mem_N hU.pos (by rwa [abs_of_nonneg h1])) (ofReal_im _)

/-- The box `(0, 𝗌₀] × (0, A₀]`. -/
def n76_qd_Tbox : Set (ℝ × ℝ) := Ioc 0 n76_qd_S ×ˢ Ioc 0 A0

lemma n76_qd_integrable_ind (hU : n76_qd_HypU U δ) (τ : ℂ) :
    Integrable (Sset.indicator (Fz U τ))
      ((volume.restrict (Ioc (0 : ℝ) n76_qd_S)).prod (volume.restrict (Ioc (0 : ℝ) A0))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := n76_qd_isCompact_Rset.exists_bound_of_continuousOn
    (n76_qd_continuousOn_Fz hU τ)
  have hsub : n76_qd_Tbox ⊆ Icc 0 n76_qd_S ×ˢ Icc 0 A0 :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hT : volume n76_qd_Tbox < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmS : MeasurableSet Sset := isClosed_Sset.measurableSet
  have hmT : MeasurableSet n76_qd_Tbox := measurableSet_Ioc.prod measurableSet_Ioc
  refine IntegrableOn.of_bound hT ?_ (max M 0) ?_
  · rw [aestronglyMeasurable_indicator_iff hmS, Measure.restrict_restrict hmS]
    have hsub2 : Sset ∩ n76_qd_Tbox ⊆ n76_qd_Rset := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
    exact ((n76_qd_continuousOn_Fz hU τ).mono hsub2).aestronglyMeasurable (hmS.inter hmT)
  · refine ae_restrict_of_forall_mem hmT fun p hp ↦ ?_
    by_cases hS : p ∈ Sset
    · rw [indicator_of_mem hS]; exact (hM p ⟨hsub hp, hS⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hS, norm_zero]; exact le_max_right _ _

/-- `N(W) = ∫₀^{A₀ − W²/2} e^{−s/τ}·√2·ẽ(W²/2, s) ds`. -/
def n76_qd_Nf (U : ℂ → ℂ) (τ : ℂ) (W : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..(A0 - W ^ 2 / 2), cexp (-(s : ℂ) / τ) * mS U W s

lemma n76_qd_slice_W (τ : ℂ) {W : ℝ} (hW : W ∈ Ioc 0 n76_qd_S) :
    ∫ σ in Ioc (0 : ℝ) A0, Sset.indicator (Fz U τ) (W, σ) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n76_qd_Nf U τ W := by
  have hW2 := n76_qd_W_sq_le hW.1.le hW.2
  have hpos : 0 < W ^ 2 / 2 := by have := hW.1; positivity
  have e1 : (fun σ ↦ Sset.indicator (Fz U τ) (W, σ)) =
      (Ici (W ^ 2 / 2)).indicator (fun σ ↦ Fz U τ (W, σ)) := by
    funext σ
    by_cases h : W ^ 2 / 2 ≤ σ
    · rw [indicator_of_mem (show (W, σ) ∈ Sset from h), indicator_of_mem (show σ ∈ Ici _ from h)]
    · rw [indicator_of_notMem (show (W, σ) ∉ Sset from h),
        indicator_of_notMem (show σ ∉ Ici _ from h)]
  rw [e1, setIntegral_indicator measurableSet_Ici]
  have e2 : Ioc 0 A0 ∩ Ici (W ^ 2 / 2) = Icc (W ^ 2 / 2) A0 := by
    ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by linarith, h'⟩, h⟩
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW2, n76_qd_Nf,
    ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_right (fun σ ↦ Fz U τ (W, σ)) (W ^ 2 / 2)
    (a := 0) (b := A0 - W ^ 2 / 2)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [Fz]
  rw [show ((x + W ^ 2 / 2 - W ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) by push_cast; ring,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma n76_qd_slice_sigma (τ : ℂ) {σ : ℝ} (hσ : σ ∈ Ioc 0 A0) :
    ∫ W in Ioc (0 : ℝ) n76_qd_S, Sset.indicator (Fz U τ) (W, σ) = hS U τ σ := by
  set c := √(2 * σ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hc2 : c ^ 2 = 2 * σ := Real.sq_sqrt (by linarith [hσ.1])
  have hcs : c ≤ n76_qd_S := by
    unfold n76_qd_S; exact Real.sqrt_le_sqrt (by linarith [hσ.2])
  have e0 : ∫ W in Ioc (0 : ℝ) n76_qd_S, Sset.indicator (Fz U τ) (W, σ) =
      ∫ W in Ioc (0 : ℝ) n76_qd_S, (Iic c).indicator (fun W ↦ Fz U τ (W, σ)) W := by
    refine setIntegral_congr_fun measurableSet_Ioc fun W hW ↦ ?_
    have hiff : W ^ 2 / 2 ≤ σ ↔ W ≤ c := by
      rw [hc, Real.le_sqrt hW.1.le (by linarith [hσ.1])]; constructor <;> intro h <;> linarith
    by_cases h : W ≤ c
    · rw [indicator_of_mem (show W ∈ Iic c from h), indicator_of_mem
        (show (W, σ) ∈ Sset from hiff.2 h)]
    · rw [indicator_of_notMem (show W ∉ Iic c from h), indicator_of_notMem
        (show (W, σ) ∉ Sset from fun h' ↦ h (hiff.1 h'))]
  rw [e0, setIntegral_indicator measurableSet_Iic,
    show Ioc 0 n76_qd_S ∩ Iic c = Ioc 0 c by
      ext W; simp only [mem_inter_iff, mem_Ioc, mem_Iic]
      constructor
      · rintro ⟨⟨h1, -⟩, h3⟩; exact ⟨h1, h3⟩
      · rintro ⟨h1, h3⟩; exact ⟨⟨h1, h3.trans hcs⟩, h3⟩,
    ← intervalIntegral.integral_of_le hc0.le]
  have h := intervalIntegral.integral_comp_mul_left (fun W ↦ Fz U τ (W, σ)) hc0.ne'
    (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  have h' : ∫ W in (0 : ℝ)..c, Fz U τ (W, σ) = c • ∫ y in (0 : ℝ)..1, Fz U τ (c * y, σ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  rw [h', hS, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [Fz]
  have e3 : (((σ - (c * y) ^ 2 / 2 : ℝ)) : ℂ) = (1 - (y : ℂ) ^ 2) * σ := by
    rw [mul_pow, hc2]; push_cast; ring
  rw [e3, show ((c * y : ℝ) : ℂ) = (y : ℂ) * (c : ℂ) by push_cast; ring]
  ring

lemma n76_qd_near_eq (hU : n76_qd_HypU U δ) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n76_qd_Nf U τ W) volume 0
      n76_qd_S ∧
    IntervalIntegrable (hS U τ) volume 0 A0 ∧
    ∫ W in (0 : ℝ)..n76_qd_S, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n76_qd_Nf U τ W =
      ∫ σ in (0 : ℝ)..A0, hS U τ σ := by
  have hI := n76_qd_integrable_ind hU τ
  have hL := hI.integral_prod_left
  have hR := hI.integral_prod_right
  have hA : ∀ᵐ W ∂(volume.restrict (Ioc (0 : ℝ) n76_qd_S)),
      ∫ σ in Ioc (0 : ℝ) A0, Sset.indicator (Fz U τ) (W, σ) =
        cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n76_qd_Nf U τ W :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun W hW ↦ n76_qd_slice_W τ hW
  have hB : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) A0)),
      ∫ W in Ioc (0 : ℝ) n76_qd_S, Sset.indicator (Fz U τ) (W, σ) = hS U τ σ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ n76_qd_slice_sigma τ hσ
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le n76_qd_S_pos.le).2 (hL.congr hA),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le n76_qd_A0_pos.le).2 (hR.congr hB), ?_⟩
  rw [intervalIntegral.integral_of_le n76_qd_S_pos.le,
    intervalIntegral.integral_of_le n76_qd_A0_pos.le,
    ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact integral_integral_swap (f := fun W σ ↦ Sset.indicator (Fz U τ) (W, σ)) hI

lemma n76_qd_subst_sq {g : ℝ → ℂ} :
    ∫ W in (0 : ℝ)..n76_qd_S, (W : ℝ) • g (W ^ 2 / 2) = ∫ σ in (0 : ℝ)..A0, g σ ∧
    (IntervalIntegrable (fun W : ℝ ↦ (W : ℝ) • g (W ^ 2 / 2)) volume 0 n76_qd_S ↔
      IntervalIntegrable g volume 0 A0) := by
  have hf : ContinuousOn (fun W : ℝ ↦ W ^ 2 / 2) [[0, n76_qd_S]] := by fun_prop
  have hff' : ∀ x ∈ Ioo (min 0 n76_qd_S) (max 0 n76_qd_S),
      HasDerivAt (fun W : ℝ ↦ W ^ 2 / 2) x x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).pow 2).div_const 2
  have hf' : ∀ x ∈ Ioo (min 0 n76_qd_S) (max 0 n76_qd_S), (0 : ℝ) ≤ x := fun x hx ↦ by
    rw [min_eq_left n76_qd_S_pos.le] at hx; exact hx.1.le
  have e0 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  have e1 : n76_qd_S ^ 2 / 2 = A0 := by rw [n76_qd_S_sq]; ring
  have h1 := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g) hf hff' hf'
  have h2 := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := g) hf hff' hf'
  simp only [Function.comp_def, e0, e1] at h1 h2
  exact ⟨h1, h2⟩

lemma n76_qd_near_eq_J (hU : n76_qd_HypU U δ) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n76_qd_Nf U τ W) volume 0
      n76_qd_S ∧
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf U W))
      volume 0 n76_qd_S ∧
    ∫ W in (0 : ℝ)..n76_qd_S, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n76_qd_Nf U τ W =
      ∫ W in (0 : ℝ)..n76_qd_S, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf U W) := by
  obtain ⟨h1, h2, h3⟩ := n76_qd_near_eq hU τ
  obtain ⟨h4, h5⟩ := n76_qd_subst_sq (g := hS U τ)
  have hc : ∀ W ∈ [[(0 : ℝ), n76_qd_S]], (W : ℝ) • hS U τ (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf U W) := fun W hW ↦ by
    rw [uIcc_of_le n76_qd_S_pos.le] at hW; exact hS_sq τ hW.1
  refine ⟨h1, (h5.2 h2).congr fun W hW ↦ hc W (uIoc_subset_uIcc hW), ?_⟩
  rw [h3, ← h4]; exact intervalIntegral.integral_congr hc

/-- The main term `∫₀^{A₀} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ` in the variable `W = (2σ)^{1/2}`. -/
lemma n76_qd_main_eq (U : ℂ → ℂ) (τ : ℂ) :
    ∫ σ in (0 : ℝ)..A0, cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB U σ =
      ∫ W in (0 : ℝ)..n76_qd_S, cexp (-(W : ℂ) ^ 2 / (2 * τ)) *
        ((aS U W + aS U (-W)) + (W : ℂ) ^ 2 * Jf U W) := by
  rw [← (n76_qd_subst_sq
    (g := fun σ : ℝ ↦ cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB U σ)).1]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun W hW ↦ ?_)
  rw [uIoc_of_le n76_qd_S_pos.le] at hW
  have hW0 := hW.1
  have e1 : √(W ^ 2 / 2) = W / √2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hW0.le]
  have e2 : bB U ((W ^ 2 / 2 : ℝ) : ℂ) = Bw U W := by
    rw [bB, show 2 * ((W ^ 2 / 2 : ℝ) : ℂ) = (W : ℂ) ^ 2 by push_cast; ring, cpow_sq_half hW0.le]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / τ) = cexp (-(W : ℂ) ^ 2 / (2 * τ)) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, ← sqrt2_Bw, Complex.real_smul]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.2 hW0.ne'
  push_cast
  field_simp

/-- `∫_{A₀ − W²/2}^∞ e^{−s/τ}·√2·ẽ(W²/2, s) ds`, the part `r + s > A₀`. -/
def n76_qd_Far (U : ℂ → ℂ) (τ : ℂ) (W : ℝ) : ℂ :=
  ∫ s : ℝ in Ioi (A0 - W ^ 2 / 2), cexp (-(s : ℂ) / τ) * mS U W s

lemma n76_qd_im_pos (hU : n76_qd_HypU U δ) {s : ℝ} (hs : |s| ≤ n76_qd_S) : 0 < (U s).im :=
  hU.im_pos _ (n76_qd_mem_N hU.pos hs)

lemma n76_qd_lap_split (hU : n76_qd_HypU U δ) {τ : ℂ} (hτ : 0 < τ.re) {W : ℝ} (hW0 : 0 ≤ W)
    (hW1 : W ≤ n76_qd_S) :
    aS U W * LapE τ (U W) + aS U (-W) * LapE τ (U (-W)) =
      n76_qd_Nf U τ W + n76_qd_Far U τ W := by
  have hp := n76_qd_im_pos hU (s := W) (by rwa [abs_of_nonneg hW0])
  have hm := n76_qd_im_pos hU (s := -W) (by rwa [abs_neg, abs_of_nonneg hW0])
  rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl] at hm
  have i1 := (integrableOn_lapE hp hτ).const_mul (aS U W)
  have i2 := (integrableOn_lapE hm hτ).const_mul (aS U (-W))
  have hX : 0 ≤ A0 - W ^ 2 / 2 := by linarith [n76_qd_W_sq_le hW0 hW1]
  have hsum : IntegrableOn (fun s : ℝ ↦ cexp (-(s : ℂ) / τ) * mS U W s) (Ioi 0) :=
    IntegrableOn.congr_fun (i1.add i2) (fun s _ ↦ by simp only [Pi.add_apply, mS]; ring)
      measurableSet_Ioi
  rw [LapE, LapE, ← integral_const_mul, ← integral_const_mul, ← integral_add i1 i2]
  rw [show (∫ s in Ioi (0 : ℝ), (aS U W * (cexp (-(s : ℂ) / τ) * Econv (U W, s)) +
      aS U (-W) * (cexp (-(s : ℂ) / τ) * Econv (U (-W), s)))) =
      ∫ s in Ioi (0 : ℝ), cexp (-(s : ℂ) / τ) * mS U W s from
    setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by simp only [mS]; ring]
  rw [← Ioc_union_Ioi_eq_Ioi hX, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    (hsum.mono_set Ioc_subset_Ioi_self) (hsum.mono_set (Ioi_subset_Ioi hX)),
    n76_qd_Nf, n76_qd_Far, intervalIntegral.integral_of_le hX]

lemma n76_qd_continuousOn_path (hU : n76_qd_HypU U δ) {τ : ℂ} (hτ : 0 < τ.re) :
    ContinuousOn (fun s : ℝ ↦ Fint τ (U s) * deriv U s) (Icc (-n76_qd_S) n76_qd_S) :=
  fun s hs ↦ by
  have hb := n76_qd_mem_N hU.pos (abs_le.2 hs)
  have hdu := hU.diffAt hb
  have hF : ContinuousAt (Fint τ) (U s) := (continuousOn_Fint hτ).continuousAt
    ((isOpen_lt continuous_const continuous_im).mem_nhds (hU.im_pos _ hb))
  have h1 : ContinuousAt (fun s : ℝ ↦ Fint τ (U s)) s :=
    ContinuousAt.comp (g := Fint τ ∘ U) (f := fun s : ℝ ↦ (s : ℂ))
      (hF.comp hdu.continuousAt) (by fun_prop)
  have h2 : ContinuousAt (fun s : ℝ ↦ deriv U s) s :=
    ContinuousAt.comp (g := deriv U) (f := fun s : ℝ ↦ (s : ℂ))
      (((hU.diff.deriv (n76_qd_isOpen_N δ)) _ hb).differentiableAt
        ((n76_qd_isOpen_N δ).mem_nhds hb)).continuousAt (by fun_prop)
  exact (h1.mul h2).continuousWithinAt

/-- `ε₁ = ∫₀^{𝗌₀} e^{−W²/(2τ)}·(the part r + s > A₀) dW`. -/
def n76_qd_eps1 (U : ℂ → ℂ) (τ : ℂ) : ℂ :=
  ∫ W in (0 : ℝ)..n76_qd_S, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n76_qd_Far U τ W

/-- The piece `Γ₀`. -/
lemma n76_qd_piece_eq (hU : n76_qd_HypU U δ) {τ : ℂ} (hτ : 0 < τ.re) :
    ∫ s in (-n76_qd_S)..n76_qd_S, Fint τ (U s) * deriv U s = cexp (A0 / τ) *
      ((∫ σ in (0 : ℝ)..A0, cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB U σ) +
        n76_qd_eps1 U τ) := by
  have hS0 := n76_qd_S_pos
  have hc := n76_qd_continuousOn_path hU hτ
  rw [fold_integral hS0.le hc, n76_qd_main_eq]
  set E0 := cexp (A0 / τ)
  have hE0 : E0 ≠ 0 := Complex.exp_ne_zero _
  set g : ℝ → ℂ := fun W ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ))
  have hT : ∀ W ∈ [[(0 : ℝ), n76_qd_S]], Fint τ (U W) * deriv U W +
      Fint τ (U (-W : ℝ)) * deriv U (-W : ℝ) =
      E0 * (g W * (aS U W + aS U (-W)) + g W * n76_qd_Nf U τ W + g W * n76_qd_Far U τ W) := by
    intro W hW
    rw [uIcc_of_le hS0.le] at hW
    have h1 : |W| ≤ n76_qd_S := by rw [abs_of_nonneg hW.1]; exact hW.2
    have h2 : |-W| ≤ n76_qd_S := by rwa [abs_neg]
    rw [n76_qd_Fint_path hU hτ h1, n76_qd_Fint_path hU hτ h2]
    have hs := n76_qd_lap_split hU hτ hW.1 hW.2
    simp only [g]
    rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl, neg_sq]
    linear_combination (E0 * cexp (-(W : ℂ) ^ 2 / (2 * τ))) * hs
  obtain ⟨hN, hJ, hNJ⟩ := n76_qd_near_eq_J hU τ
  have hgc : Continuous g := by fun_prop
  have haS : ContinuousOn (fun W : ℝ ↦ aS U W + aS U (-W)) [[0, n76_qd_S]] := fun W hW ↦ by
    rw [uIcc_of_le hS0.le] at hW
    have hb := n76_qd_mem_N hU.pos (s := W) (by rw [abs_of_nonneg hW.1]; exact hW.2)
    have hb' := n76_qd_neg_mem_N hb
    exact (((hU.diffAt_aS hb).continuousAt.comp (f := fun W : ℝ ↦ (W : ℂ))
      (by fun_prop)).add ((hU.diffAt_aS hb').continuousAt.comp
        (f := fun W : ℝ ↦ -(W : ℂ)) (by fun_prop))).continuousWithinAt
  have hA : IntervalIntegrable (fun W ↦ g W * (aS U W + aS U (-W))) volume 0 n76_qd_S :=
    (hgc.continuousOn.mul haS).intervalIntegrable
  have htot : IntervalIntegrable (fun W : ℝ ↦ Fint τ (U W) * deriv U W +
      Fint τ (U (-W : ℝ)) * deriv U (-W : ℝ)) volume 0 n76_qd_S := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hS0.le]
    refine (hc.mono (Icc_subset_Icc (by linarith) le_rfl)).add ?_
    exact (hc.comp continuous_neg.continuousOn fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hF : IntervalIntegrable (fun W ↦ g W * n76_qd_Far U τ W) volume 0 n76_qd_S := by
    have h := ((htot.const_mul E0⁻¹).sub hA).sub hN
    refine h.congr fun W hW ↦ ?_
    have := hT W (uIoc_subset_uIcc hW)
    rw [this, inv_mul_cancel_left₀ hE0]; simp only [g]; ring
  rw [intervalIntegral.integral_congr hT, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hA.add hN) hF, intervalIntegral.integral_add hA hN, hNJ,
    ← intervalIntegral.integral_add hA hJ, n76_qd_eps1]
  congr 2
  · refine intervalIntegral.integral_congr fun W _ ↦ ?_
    simp only [g]; ring

/-! ### The bound for `ε₁` -/

lemma n76_qd_exists_im_min (hU : n76_qd_HypU U δ) :
    ∃ m : ℝ, 0 < m ∧ ∀ s : ℝ, |s| ≤ n76_qd_S → m ≤ (U s).im := by
  have hc : ContinuousOn (fun s : ℝ ↦ (U s).im) (Icc (-n76_qd_S) n76_qd_S) := fun s hs ↦
    (continuous_im.continuousAt.comp ((hU.diffAt (n76_qd_mem_N hU.pos
      (abs_le.2 hs))).continuousAt.comp (continuous_ofReal.continuousAt))).continuousWithinAt
  obtain ⟨s0, hs0, hmin⟩ := isCompact_Icc.exists_isMinOn
    (nonempty_Icc.2 (by linarith [n76_qd_S_pos])) hc
  exact ⟨(U s0).im, n76_qd_im_pos hU (abs_le.2 hs0), fun s hs ↦ hmin (abs_le.1 hs)⟩

/-- `c_m = e^{−m}/(6(1 − e^{−m}))`. -/
def n76_qd_cm (m : ℝ) : ℝ := Real.exp (-m) / (6 * (1 - Real.exp (-m)))

lemma n76_qd_cm_nonneg {m : ℝ} (hm : 0 < m) : 0 ≤ n76_qd_cm m :=
  div_nonneg (Real.exp_pos _).le (by linarith [Real.exp_lt_one_iff.2 (by linarith : -m < 0)])

lemma n76_qd_cz_le {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : m ≤ w.im) :
    cz (cexp (I * w)) ≤ n76_qd_cm m := by
  rw [cz, n76_qd_cm, norm_exp_Iu_eq]
  have h1 : Real.exp (-w.im) ≤ Real.exp (-m) := Real.exp_le_exp.2 (by linarith)
  have h2 : Real.exp (-m) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  exact div_le_div₀ (Real.exp_pos _).le h1 (by linarith) (by linarith)

lemma n76_qd_norm_Econv {m : ℝ} (hm : 0 < m) {w : ℂ} (hw : m ≤ w.im) {s : ℝ} (hs : 0 ≤ s) :
    ‖Econv (w, (s : ℂ))‖ ≤ n76_qd_cm m * Real.exp (2 * √(n76_qd_cm m * s)) := by
  have hz := norm_exp_Iu_lt (show 0 < w.im by linarith)
  have h1 := norm_Econv_real_le hz s
  have h2 := n76_qd_cz_le hm hw
  rw [abs_of_nonneg hs] at h1
  have h0 := n76_qd_cm_nonneg hm
  refine h1.trans ?_
  gcongr

lemma n76_qd_bound_aS (hU : n76_qd_HypU U δ) :
    ∃ Ma, 0 ≤ Ma ∧ ∀ s : ℝ, |s| ≤ n76_qd_S → ‖aS U s‖ ≤ Ma := by
  have hc : ContinuousOn (fun s : ℝ ↦ aS U s) (Icc (-n76_qd_S) n76_qd_S) := fun s hs ↦ by
    have hb := n76_qd_mem_N hU.pos (abs_le.2 hs)
    exact ((hU.diffAt_aS hb).continuousAt.comp (f := fun s : ℝ ↦ (s : ℂ))
      (by fun_prop)).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  exact ⟨max M 0, le_max_right _ _, fun s hs ↦ (hM s (abs_le.1 hs)).trans (le_max_left _ _)⟩

lemma n76_qd_norm_mS_le {m : ℝ} (hm : 0 < m) (hmU : ∀ s : ℝ, |s| ≤ n76_qd_S → m ≤ (U s).im)
    {Ma : ℝ} (hMa : ∀ s : ℝ, |s| ≤ n76_qd_S → ‖aS U s‖ ≤ Ma) {W : ℝ} (hW : |W| ≤ n76_qd_S)
    {s : ℝ} (hs : 0 ≤ s) :
    ‖mS U W s‖ ≤ 2 * Ma * (n76_qd_cm m * Real.exp (2 * √(n76_qd_cm m * s))) := by
  have hW' : |-W| ≤ n76_qd_S := by rwa [abs_neg]
  have e1 := n76_qd_norm_Econv hm (hmU W hW) hs
  have e2 := n76_qd_norm_Econv hm (hmU (-W) hW') hs
  rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl] at e2
  have a1 := hMa W hW
  have a2 := hMa (-W) hW'
  rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl] at a2
  rw [mS]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  have hE : 0 ≤ n76_qd_cm m * Real.exp (2 * √(n76_qd_cm m * s)) :=
    mul_nonneg (n76_qd_cm_nonneg hm) (Real.exp_pos _).le
  have hM : 0 ≤ Ma := (norm_nonneg _).trans a1
  have m1 := mul_le_mul a1 e1 (norm_nonneg _) hM
  have m2 := mul_le_mul a2 e2 (norm_nonneg _) hM
  linarith

lemma n76_qd_norm_Far_le {m : ℝ} (hm : 0 < m) (hmU : ∀ s : ℝ, |s| ≤ n76_qd_S → m ≤ (U s).im)
    {Ma : ℝ} (hMa0 : 0 ≤ Ma) (hMa : ∀ s : ℝ, |s| ≤ n76_qd_S → ‖aS U s‖ ≤ Ma) {Λ : ℝ}
    {t σ : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 2) (hσ : σ ^ 2 ≤ Λ ^ 2) {W : ℝ} (hW0 : 0 ≤ W)
    (hW1 : W ≤ n76_qd_S) :
    ‖n76_qd_Far U ((t : ℂ) * (1 + σ * I)) W‖ ≤
      2 * Ma * n76_qd_cm m * Real.exp ((1 + Λ ^ 2) * n76_qd_cm m) *
      (Real.exp (-((1 - t) * (1 / (t * (1 + σ ^ 2))) * (A0 - W ^ 2 / 2))) /
        ((1 - t) * (1 / (t * (1 + σ ^ 2))))) := by
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  set c := n76_qd_cm m
  have hc0 : 0 ≤ c := n76_qd_cm_nonneg hm
  have hκ0 : 0 < κ := by positivity
  have htκ : t * κ = 1 / (1 + σ ^ 2) := by rw [hκ]; field_simp
  have hk : 0 < (1 - t) * κ := mul_pos (by linarith) hκ0
  set K := 2 * Ma * c * Real.exp ((1 + Λ ^ 2) * c)
  have hX : 0 ≤ A0 - W ^ 2 / 2 := by linarith [n76_qd_W_sq_le hW0 hW1]
  have hint := (exp_neg_integrableOn_Ioi (A0 - W ^ 2 / 2) hk).const_mul K
  rw [n76_qd_Far]
  refine (norm_integral_le_of_norm_le hint ?_).trans (le_of_eq ?_)
  · refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦ ?_)
    have hs0 : 0 ≤ s := hX.trans (le_of_lt hs)
    rw [norm_mul, norm_cexp_neg_div, re_inv_tau ht]
    have h1 := n76_qd_norm_mS_le hm hmU hMa (W := W) (by rwa [abs_of_nonneg hW0]) hs0
    have h2 : 2 * √(c * s) ≤ t * κ * s + c / (t * κ) :=
      two_sqrt_le hc0 hs0 (by positivity)
    have h3 : c / (t * κ) ≤ (1 + Λ ^ 2) * c := by
      rw [htκ, div_div_eq_mul_div, div_one]
      nlinarith
    calc Real.exp (-κ * s) * ‖mS U W s‖
        ≤ Real.exp (-κ * s) * (2 * Ma * (c * Real.exp (t * κ * s + (1 + Λ ^ 2) * c))) := by
          gcongr
          exact h1.trans (by gcongr; linarith)
      _ = K * Real.exp (-((1 - t) * κ) * s) := by
          simp only [K]
          rw [show t * κ * s + (1 + Λ ^ 2) * c = (1 + Λ ^ 2) * c + t * κ * s by ring,
            Real.exp_add]
          have : Real.exp (-((1 - t) * κ) * s) = Real.exp (-κ * s) * Real.exp (t * κ * s) := by
            rw [← Real.exp_add]; ring_nf
          rw [this]; ring
  · rw [integral_const_mul, integral_exp_mul_Ioi (by linarith) _]
    rw [neg_mul, neg_div_neg_eq]

/-- `|ε₁| ≤ C·t·e^{−A₀ϰ}` for `|σ| ≤ Λ`. -/
lemma n76_qd_norm_eps1_le (hU : n76_qd_HypU U δ) (Λ : ℝ) :
    ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → σ ^ 2 ≤ Λ ^ 2 →
      ‖n76_qd_eps1 U ((t : ℂ) * (1 + σ * I))‖ ≤
        C * t * Real.exp (-(A0 * (1 / (t * (1 + σ ^ 2))))) := by
  obtain ⟨m, hm, hmU⟩ := n76_qd_exists_im_min hU
  obtain ⟨Ma, hMa0, hMa⟩ := n76_qd_bound_aS hU
  set c := n76_qd_cm m
  have hc0 : 0 ≤ c := n76_qd_cm_nonneg hm
  set K := 2 * Ma * c * Real.exp ((1 + Λ ^ 2) * c)
  have hK : 0 ≤ K := by positivity
  have hA := n76_qd_A0_bounds
  refine ⟨K * Real.exp (1 / 2) * (2 * (1 + Λ ^ 2)) * n76_qd_S, fun t σ ht ht1 hσ ↦ ?_⟩
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  have htκ : t * κ = 1 / (1 + σ ^ 2) := by rw [hκ]; field_simp
  have htκ1 : t * κ ≤ 1 := by rw [htκ, div_le_one (by positivity)]; nlinarith
  have hk : 0 < (1 - t) * κ := mul_pos (by linarith) hκ0
  have hinv : 1 / ((1 - t) * κ) ≤ 2 * (1 + Λ ^ 2) * t := by
    rw [div_le_iff₀ hk]
    have h16 : 1 / (1 + Λ ^ 2) ≤ t * κ := by
      rw [htκ]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hΛ : 0 < 1 + Λ ^ 2 := by positivity
    have : 1 ≤ (1 + Λ ^ 2) * (t * κ) := by
      rw [div_le_iff₀ hΛ] at h16; linarith
    nlinarith
  rw [n76_qd_eps1]
  have hb : ∀ W ∈ uIoc (0 : ℝ) n76_qd_S,
      ‖cexp (-(W : ℂ) ^ 2 / (2 * ((t : ℂ) * (1 + σ * I)))) *
        n76_qd_Far U ((t : ℂ) * (1 + σ * I)) W‖ ≤
        K * Real.exp (1 / 2) * (2 * (1 + Λ ^ 2)) * t * Real.exp (-(A0 * κ)) := by
    intro W hW
    rw [uIoc_of_le n76_qd_S_pos.le] at hW
    have hW0 := hW.1.le
    have hr := n76_qd_W_sq_le hW0 hW.2
    rw [norm_mul, norm_gauss_W t σ W ht]
    have hF := n76_qd_norm_Far_le hm hmU hMa0 hMa ht ht1 hσ hW0 hW.2
    rw [← hκ] at hF ⊢
    have hE : -κ * (W ^ 2 / 2) + -((1 - t) * κ * (A0 - W ^ 2 / 2)) ≤
        1 / 2 + -(A0 * κ) := by
      have hr0 : 0 ≤ W ^ 2 / 2 := by positivity
      have : t * κ * (A0 - W ^ 2 / 2) ≤ 1 / 2 := by
        calc t * κ * (A0 - W ^ 2 / 2) ≤ 1 * (A0 - W ^ 2 / 2) := by
              gcongr
          _ ≤ 1 / 2 := by linarith
      nlinarith
    calc Real.exp (-κ * (W ^ 2 / 2)) * ‖n76_qd_Far U ((t : ℂ) * (1 + σ * I)) W‖
        ≤ Real.exp (-κ * (W ^ 2 / 2)) * (K * (Real.exp (-((1 - t) * κ * (A0 - W ^ 2 / 2))) /
            ((1 - t) * κ))) := by gcongr
      _ = K * Real.exp (-κ * (W ^ 2 / 2) + -((1 - t) * κ * (A0 - W ^ 2 / 2))) *
            (1 / ((1 - t) * κ)) := by rw [Real.exp_add]; ring
      _ ≤ K * Real.exp (1 / 2 + -(A0 * κ)) * (2 * (1 + Λ ^ 2) * t) := by
          gcongr
      _ = K * Real.exp (1 / 2) * (2 * (1 + Λ ^ 2)) * t * Real.exp (-(A0 * κ)) := by
          rw [Real.exp_add]; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos n76_qd_S_pos]; ring

end

end MockTheta.N76
