module

public import MockTheta.MinusModel
import Mathlib.Tactic

/-!
# v211: the piece `Γ₀` and the function `𝔟_i` (Lemma P246 (a) and part of (b))

For a map `û(𝗌)`, holomorphic on `|𝗌| < R ≤ 1` with values in `GdW` (`HypL`), and `0 < r < R`,
`σ₁ = r²/2`: the integral over `[−r, r]` of `e^{−𝗌²/(2τ)}a(𝗌)(1 + ∫₀^{1/2} e^{−s/τ}E(û(𝗌), s) ds)`
is
`∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ + ε′` with `|ε′| ≤ C·e^{−σ₁ϰ}` (`piece_eqL`, `norm_epsL_le`),
as in the proof of Lemma P242 of v210 (fold, split at `s = σ₁ − 𝗌²/2`, Fubini, `σ = W²/2`); and
`𝔟 = bB û` (the definitions of v210) is holomorphic on `|σ| < R²/2`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.V211

open V210 (aS mS Bw bB Fz Sset hS Jf Econv Omega)

/-- The hypotheses on the path map `û` used for `Γ₀` and `𝔟`. -/
structure HypL (u : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  le1 : R ≤ 1
  diff : DifferentiableOn ℂ u (ball 0 R)
  good : MapsTo u (ball 0 R) GdW

variable {u : ℂ → ℂ} {R : ℝ}

lemma mem_Omega_of {w : ℂ} (hw : w ∈ GdW) {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ((w, x) : ℂ × ℂ) ∈ Omega := by
  change ‖x‖ < π * infDist w V210.S2pi
  linarith [hw.2]

lemma differentiableAt_aS' (hu : HypL u R) {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) :
    DifferentiableAt ℂ (aS u) s := by
  have hdu := hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have h1 : DifferentiableAt ℂ (fun s ↦ V210.Aamp (u s)) s :=
    DifferentiableAt.comp (g := V210.Aamp) (f := u) s (differentiableAt_Aamp' (hu.good hs).1) hdu
  exact h1.mul (((hu.diff.deriv isOpen_ball) s hs).differentiableAt (isOpen_ball.mem_nhds hs))

lemma neg_mem_ball {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) : -s ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hs

lemma continuousAt_mS' {X : Type*} [TopologicalSpace X] (hu : HypL u R)
    {f g : X → ℂ} {x0 : X} (hf : ContinuousAt f x0) (hg : ContinuousAt g x0)
    (hs : f x0 ∈ ball (0 : ℂ) R) (hx : ‖g x0‖ ≤ 1 / 2) :
    ContinuousAt (fun x ↦ mS u (f x) (g x)) x0 := by
  have hb' := neg_mem_ball hs
  have hu1 : ContinuousAt u (f x0) :=
    (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt
  have hu2 : ContinuousAt u (-f x0) :=
    (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb')).continuousAt
  have hO1 := mem_Omega_of (hu.good hs) hx
  have hO2 := mem_Omega_of (hu.good hb') hx
  have c1 : ContinuousAt (fun x ↦ aS u (f x)) x0 :=
    ContinuousAt.comp (g := aS u) (f := f) (differentiableAt_aS' hu hs).continuousAt hf
  have c2 : ContinuousAt (fun x ↦ aS u (-f x)) x0 :=
    ContinuousAt.comp (g := aS u) (f := fun x ↦ -f x)
      (differentiableAt_aS' hu hb').continuousAt hf.neg
  have c3 : ContinuousAt (fun x ↦ Econv (u (f x), g x)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((u (f x), g x) : ℂ × ℂ))
      (V210.continuousAt_Econv hO1) ((ContinuousAt.comp (g := u) (f := f) hu1 hf).prodMk hg)
  have c4 : ContinuousAt (fun x ↦ Econv (u (-f x), g x)) x0 :=
    ContinuousAt.comp (g := Econv) (f := fun x ↦ ((u (-f x), g x) : ℂ × ℂ))
      (V210.continuousAt_Econv hO2) ((ContinuousAt.comp (g := u) (f := fun x ↦ -f x) hu2
        hf.neg).prodMk hg)
  exact (c1.mul c3).add (c2.mul c4)

/-! ### The bracket `1 + ∫₀^{1/2} e^{−s/τ}E(û, s) ds` (the cut `s₁ = 1/2`) -/

/-- The bracket of the model `𝔪`. -/
def brW (τ w : ℂ) : ℂ :=
  1 + ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * Econv (w, (x : ℂ))

lemma brW_eq (τ w : ℂ) : brW τ w =
    1 + (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..1, cexp (-((y : ℂ) / 2) / τ) * Econv (w, (y : ℂ) / 2) := by
  rw [brW]
  congr 1
  have h := intervalIntegral.integral_comp_div
    (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * Econv (w, (x : ℂ))) (a := 0) (b := 1) two_ne_zero
  simp only [zero_div, ofReal_div, ofReal_ofNat] at h
  rw [h, Complex.real_smul]
  push_cast
  ring

lemma differentiableOn_brW (τ : ℂ) : DifferentiableOn ℂ (brW τ) GdW := by
  set g : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1, p.2 / 2)
  have hg : Continuous g := by fun_prop
  have hV : IsOpen (g ⁻¹' Omega) := V210.isOpen_Omega.preimage hg
  have hk : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ cexp (-(p.2 / 2) / τ) * Econv (g p))
      (g ⁻¹' Omega) := by
    intro p hp
    refine DifferentiableAt.differentiableWithinAt ?_
    have hE := (V210.lemmaP239_a.1 _ hp).differentiableAt (V210.isOpen_Omega.mem_nhds hp)
    exact (by fun_prop : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ cexp (-(p.2 / 2) / τ)) p).mul
      (DifferentiableAt.comp (g := Econv) (f := g) p hE (by fun_prop))
  have h := V210.integral_holo hV hk isOpen_GdW fun w hw y hy ↦ by
    change ((w, (y : ℂ) / 2) : ℂ × ℂ) ∈ Omega
    refine mem_Omega_of hw ?_
    rw [show (y : ℂ) / 2 = ((y / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hy.1])]
    linarith [hy.2]
  have e : brW τ = fun w ↦
      1 + (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..1, cexp (-((y : ℂ) / 2) / τ) * Econv (w, (y : ℂ) / 2) :=
    funext (brW_eq τ)
  rw [e]
  exact (differentiableOn_const 1).add (h.const_mul _)

/-! ### The part `r + s ≤ σ₁` of the double integral -/

/-- `[0, r] × [0, σ₁] ∩ {W²/2 ≤ σ}`, `σ₁ = r²/2`. -/
def RsetR (r : ℝ) : Set (ℝ × ℝ) := (Icc 0 r ×ˢ Icc 0 (r ^ 2 / 2)) ∩ Sset

lemma isCompact_RsetR (r : ℝ) : IsCompact (RsetR r) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right V210.isClosed_Sset

lemma W_sq_le' {r W : ℝ} (h0 : 0 ≤ W) (h1 : W ≤ r) : W ^ 2 / 2 ≤ r ^ 2 / 2 := by
  have := pow_le_pow_left₀ h0 h1 2; linarith

lemma sg_le_one (hu : HypL u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) : r ^ 2 / 2 ≤ 1 / 2 := by
  have := hu.le1; nlinarith

lemma continuousOn_Fz' (hu : HypL u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) (τ : ℂ) :
    ContinuousOn (Fz u τ) (RsetR r) := by
  rintro p ⟨⟨⟨h1, h2⟩, ⟨-, h4⟩⟩, h5⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / τ)).continuousAt.mul ?_
  have h5' : p.1 ^ 2 / 2 ≤ p.2 := h5
  have hs1 := sg_le_one hu hr hrR
  refine continuousAt_mS' hu (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ))
    (g := fun p : ℝ × ℝ ↦ ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ)) (by fun_prop) (by fun_prop) ?_ ?_
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h1]; linarith
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg p.1]

/-- The box `(0, r] × (0, σ₁]`. -/
def TboxR (r : ℝ) : Set (ℝ × ℝ) := Ioc 0 r ×ˢ Ioc 0 (r ^ 2 / 2)

lemma integrable_ind' (hu : HypL u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) (τ : ℂ) :
    Integrable (Sset.indicator (Fz u τ))
      ((volume.restrict (Ioc (0 : ℝ) r)).prod (volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2)))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := (isCompact_RsetR r).exists_bound_of_continuousOn
    (continuousOn_Fz' hu hr hrR τ)
  have hsub : TboxR r ⊆ Icc 0 r ×ˢ Icc 0 (r ^ 2 / 2) :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hT : volume (TboxR r) < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmS : MeasurableSet Sset := V210.isClosed_Sset.measurableSet
  have hmT : MeasurableSet (TboxR r) := measurableSet_Ioc.prod measurableSet_Ioc
  refine IntegrableOn.of_bound hT ?_ (max M 0) ?_
  · rw [aestronglyMeasurable_indicator_iff hmS, Measure.restrict_restrict hmS]
    have hsub2 : Sset ∩ TboxR r ⊆ RsetR r := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
    exact ((continuousOn_Fz' hu hr hrR τ).mono hsub2).aestronglyMeasurable (hmS.inter hmT)
  · refine ae_restrict_of_forall_mem hmT fun p hp ↦ ?_
    by_cases hS : p ∈ Sset
    · rw [indicator_of_mem hS]; exact (hM p ⟨hsub hp, hS⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hS, norm_zero]; exact le_max_right _ _

/-- `N(W) = ∫₀^{σ₁ − W²/2} e^{−s/τ}·√2·ẽ(W²/2, s) ds`. -/
def NfR (u : ℂ → ℂ) (τ : ℂ) (r W : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..(r ^ 2 / 2 - W ^ 2 / 2), cexp (-(s : ℂ) / τ) * mS u W s

lemma slice_W' {r : ℝ} (τ : ℂ) {W : ℝ} (hW : W ∈ Ioc 0 r) :
    ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (Fz u τ) (W, σ) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * NfR u τ r W := by
  have hW2 := W_sq_le' hW.1.le hW.2
  have hpos : 0 < W ^ 2 / 2 := by have := hW.1; positivity
  have e1 : (fun σ ↦ Sset.indicator (Fz u τ) (W, σ)) =
      (Ici (W ^ 2 / 2)).indicator (fun σ ↦ Fz u τ (W, σ)) := by
    funext σ
    by_cases h : W ^ 2 / 2 ≤ σ
    · rw [indicator_of_mem (show (W, σ) ∈ Sset from h), indicator_of_mem (show σ ∈ Ici _ from h)]
    · rw [indicator_of_notMem (show (W, σ) ∉ Sset from h),
        indicator_of_notMem (show σ ∉ Ici _ from h)]
  rw [e1, setIntegral_indicator measurableSet_Ici]
  have e2 : Ioc 0 (r ^ 2 / 2) ∩ Ici (W ^ 2 / 2) = Icc (W ^ 2 / 2) (r ^ 2 / 2) := by
    ext σ; simp only [mem_inter_iff, mem_Ioc, mem_Ici, mem_Icc]
    constructor
    · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨by linarith, h'⟩, h⟩
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW2, NfR,
    ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_right (fun σ ↦ Fz u τ (W, σ)) (W ^ 2 / 2)
    (a := 0) (b := r ^ 2 / 2 - W ^ 2 / 2)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [Fz]
  rw [show ((x + W ^ 2 / 2 - W ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) by push_cast; ring,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma slice_sigma' {r : ℝ} (hr : 0 < r) (τ : ℂ) {σ : ℝ} (hσ : σ ∈ Ioc 0 (r ^ 2 / 2)) :
    ∫ W in Ioc (0 : ℝ) r, Sset.indicator (Fz u τ) (W, σ) = hS u τ σ := by
  set c := √(2 * σ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hc2 : c ^ 2 = 2 * σ := Real.sq_sqrt (by linarith [hσ.1])
  have hcs : c ≤ r := by
    rw [hc, ← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt (by linarith [hσ.2])
  have e0 : ∫ W in Ioc (0 : ℝ) r, Sset.indicator (Fz u τ) (W, σ) =
      ∫ W in Ioc (0 : ℝ) r, (Iic c).indicator (fun W ↦ Fz u τ (W, σ)) W := by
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
  have h := intervalIntegral.integral_comp_mul_left (fun W ↦ Fz u τ (W, σ)) hc0.ne'
    (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  have h' : ∫ W in (0 : ℝ)..c, Fz u τ (W, σ) = c • ∫ y in (0 : ℝ)..1, Fz u τ (c * y, σ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  rw [h', hS, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [Fz]
  have e3 : (((σ - (c * y) ^ 2 / 2 : ℝ)) : ℂ) = (1 - (y : ℂ) ^ 2) * σ := by
    rw [mul_pow, hc2]; push_cast; ring
  rw [e3, show ((c * y : ℝ) : ℂ) = (y : ℂ) * (c : ℂ) by push_cast; ring]
  ring

lemma near_eq' (hu : HypL u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * NfR u τ r W) volume 0 r ∧
    IntervalIntegrable (hS u τ) volume 0 (r ^ 2 / 2) ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * NfR u τ r W =
      ∫ σ in (0 : ℝ)..(r ^ 2 / 2), hS u τ σ := by
  have hI := integrable_ind' hu hr hrR τ
  have hL := hI.integral_prod_left
  have hR := hI.integral_prod_right
  have hA : ∀ᵐ W ∂(volume.restrict (Ioc (0 : ℝ) r)),
      ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (Fz u τ) (W, σ) =
        cexp (-(W : ℂ) ^ 2 / (2 * τ)) * NfR u τ r W :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun W hW ↦ slice_W' τ hW
  have hB : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2))),
      ∫ W in Ioc (0 : ℝ) r, Sset.indicator (Fz u τ) (W, σ) = hS u τ σ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ slice_sigma' hr τ hσ
  have hsg : 0 ≤ r ^ 2 / 2 := by positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 (hL.congr hA),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsg).2 (hR.congr hB), ?_⟩
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hsg,
    ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact integral_integral_swap (f := fun W σ ↦ Sset.indicator (Fz u τ) (W, σ)) hI

lemma subst_sq' {r : ℝ} (hr : 0 < r) {g : ℝ → ℂ} :
    ∫ W in (0 : ℝ)..r, (W : ℝ) • g (W ^ 2 / 2) = ∫ σ in (0 : ℝ)..(r ^ 2 / 2), g σ ∧
    (IntervalIntegrable (fun W : ℝ ↦ (W : ℝ) • g (W ^ 2 / 2)) volume 0 r ↔
      IntervalIntegrable g volume 0 (r ^ 2 / 2)) := by
  have hf : ContinuousOn (fun W : ℝ ↦ W ^ 2 / 2) [[0, r]] := by fun_prop
  have hff' : ∀ x ∈ Ioo (min 0 r) (max 0 r),
      HasDerivAt (fun W : ℝ ↦ W ^ 2 / 2) x x := fun x _ ↦ by
    simpa using ((hasDerivAt_id x).pow 2).div_const 2
  have hf' : ∀ x ∈ Ioo (min 0 r) (max 0 r), (0 : ℝ) ≤ x := fun x hx ↦ by
    rw [min_eq_left hr.le] at hx; exact hx.1.le
  have e0 : (0 : ℝ) ^ 2 / 2 = 0 := by norm_num
  have h1 := intervalIntegral.integral_deriv_smul_comp_of_deriv_nonneg (g := g) hf hff' hf'
  have h2 := intervalIntegral.integrable_deriv_smul_comp_iff_of_deriv_nonneg (g := g) hf hff' hf'
  simp only [Function.comp_def, e0] at h1 h2
  exact ⟨h1, h2⟩

lemma near_eq_J' (hu : HypL u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * NfR u τ r W) volume 0 r ∧
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W))
      volume 0 r ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * NfR u τ r W =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W) := by
  obtain ⟨h1, h2, h3⟩ := near_eq' hu hr hrR τ
  obtain ⟨h4, h5⟩ := subst_sq' hr (g := hS u τ)
  have hc : ∀ W ∈ [[(0 : ℝ), r]], (W : ℝ) • hS u τ (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * Jf u W) := fun W hW ↦ by
    rw [uIcc_of_le hr.le] at hW; exact V210.hS_sq τ hW.1
  refine ⟨h1, (h5.2 h2).congr fun W hW ↦ hc W (uIoc_subset_uIcc hW), ?_⟩
  rw [h3, ← h4]; exact intervalIntegral.integral_congr hc

/-- The main term `∫₀^{σ₁} e^{−σ/τ}σ^{−1/2}𝔟(σ) dσ` in the variable `W = (2σ)^{1/2}`. -/
lemma main_eq' (u : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (τ : ℂ) :
    ∫ σ in (0 : ℝ)..(r ^ 2 / 2), cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB u σ =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) *
        ((aS u W + aS u (-W)) + (W : ℂ) ^ 2 * Jf u W) := by
  rw [← (subst_sq' hr (g := fun σ : ℝ ↦ cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) *
    bB u σ)).1]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun W hW ↦ ?_)
  rw [uIoc_of_le hr.le] at hW
  have hW0 := hW.1
  have e1 : √(W ^ 2 / 2) = W / √2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hW0.le]
  have e2 : bB u ((W ^ 2 / 2 : ℝ) : ℂ) = Bw u W := by
    rw [bB, show 2 * ((W ^ 2 / 2 : ℝ) : ℂ) = (W : ℂ) ^ 2 by push_cast; ring,
      V210.cpow_sq_half hW0.le]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / τ) = cexp (-(W : ℂ) ^ 2 / (2 * τ)) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, ← V210.sqrt2_Bw, Complex.real_smul]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.2 hW0.ne'
  push_cast
  field_simp

/-! ### Assembling `Γ₀` -/

/-- The part `r + s > σ₁` of the double integral at `W`. -/
def FarL (u : ℂ → ℂ) (τ : ℂ) (r W : ℝ) : ℂ :=
  ∫ x in (r ^ 2 / 2 - W ^ 2 / 2)..(1 / 2), cexp (-(x : ℂ) / τ) * mS u W x

/-- `ε′ = ∫₀^r e^{−W²/(2τ)}·(the part r + s > σ₁) dW`. -/
def epsL (u : ℂ → ℂ) (τ : ℂ) (r : ℝ) : ℂ :=
  ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * FarL u τ r W

lemma real_mem_ball {r s : ℝ} (hrR : r < R) (hs : |s| ≤ r) : (s : ℂ) ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; linarith

lemma continuousOn_E_line (hu : HypL u R) {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) (τ : ℂ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * Econv (u s, (x : ℂ))) (Icc 0 (1 / 2)) :=
  fun x hx ↦ ((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).continuousAt.mul
    (ContinuousAt.comp (g := Econv) (f := fun x : ℝ ↦ ((u s, (x : ℂ)) : ℂ × ℂ))
      (V210.continuousAt_Econv (mem_Omega_of (hu.good hs)
        (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2))) (by fun_prop)))
    |>.continuousWithinAt

lemma continuousOn_mS_line (hu : HypL u R) {W : ℝ} (hW : (W : ℂ) ∈ ball (0 : ℂ) R) (τ : ℂ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * mS u W x) (Icc 0 (1 / 2)) := fun x hx ↦
  ((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).continuousAt.mul
    (continuousAt_mS' hu (f := fun _ : ℝ ↦ (W : ℂ)) (g := fun x : ℝ ↦ (x : ℂ))
      continuousAt_const (by fun_prop) hW
      (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2))).continuousWithinAt

lemma piece_eqL (hu : HypL u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) (τ : ℂ) :
    ∫ s in (-r)..r, cexp (-(s : ℂ) ^ 2 / (2 * τ)) * (aS u s * brW τ (u s)) =
      (∫ σ in (0 : ℝ)..(r ^ 2 / 2), cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) * bB u σ) +
        epsL u τ r := by
  have hs1 := sg_le_one hu hr hrR
  set g : ℝ → ℂ := fun W ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ))
  have hgc : Continuous g := by fun_prop
  have hball : ∀ s ∈ Icc (-r) r, (s : ℂ) ∈ ball (0 : ℂ) R := fun s hs ↦
    real_mem_ball hrR (abs_le.2 hs)
  have hk : ContinuousOn (fun s : ℝ ↦ cexp (-(s : ℂ) ^ 2 / (2 * τ)) * (aS u s * brW τ (u s)))
      (Icc (-r) r) := fun s hs ↦ by
    have hb := hball s hs
    have h1 : ContinuousAt (fun s : ℝ ↦ aS u s) s :=
      (differentiableAt_aS' hu hb).continuousAt.comp (f := fun s : ℝ ↦ (s : ℂ)) (by fun_prop)
    have hcu : ContinuousAt u (s : ℂ) :=
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
    have hbr : ContinuousAt (brW τ) (u s) :=
      ((differentiableOn_brW τ).differentiableAt (isOpen_GdW.mem_nhds (hu.good hb))).continuousAt
    have h2 : ContinuousAt (fun s : ℝ ↦ brW τ (u s)) s :=
      hbr.comp (f := fun s : ℝ ↦ u s) (hcu.comp (f := fun s : ℝ ↦ (s : ℂ)) (by fun_prop))
    exact ((hgc.continuousAt).mul (h1.mul h2)).continuousWithinAt
  rw [V210.fold_integral hr.le hk, main_eq' u hr]
  have hT : ∀ W ∈ [[(0 : ℝ), r]], cexp (-(W : ℂ) ^ 2 / (2 * τ)) * (aS u W * brW τ (u W)) +
      cexp (-((-W : ℝ) : ℂ) ^ 2 / (2 * τ)) * (aS u ((-W : ℝ) : ℂ) * brW τ (u ((-W : ℝ) : ℂ))) =
      g W * (aS u W + aS u (-W)) + g W * NfR u τ r W + g W * FarL u τ r W := by
    intro W hW
    rw [uIcc_of_le hr.le] at hW
    have hb : (W : ℂ) ∈ ball (0 : ℂ) R := real_mem_ball hrR (by rw [abs_of_nonneg hW.1]; exact hW.2)
    have hb' := neg_mem_ball hb
    have hX0 : 0 ≤ r ^ 2 / 2 - W ^ 2 / 2 := by linarith [W_sq_le' hW.1 hW.2]
    have hX1 : r ^ 2 / 2 - W ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg W]
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have i1 := (continuousOn_E_line hu hb τ).intervalIntegrable_of_Icc (μ := volume) h12
    have i2 := (continuousOn_E_line hu hb' τ).intervalIntegrable_of_Icc (μ := volume) h12
    have i3 := (continuousOn_mS_line hu hb τ).intervalIntegrable_of_Icc (μ := volume) h12
    have hsplit : ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * mS u W x =
        NfR u τ r W + FarL u τ r W := by
      have hs1 : [[(0 : ℝ), r ^ 2 / 2 - W ^ 2 / 2]] ⊆ [[(0 : ℝ), 1 / 2]] := by
        rw [uIcc_of_le hX0, uIcc_of_le h12]; exact Icc_subset_Icc le_rfl hX1
      have hs2 : [[r ^ 2 / 2 - W ^ 2 / 2, 1 / 2]] ⊆ [[(0 : ℝ), 1 / 2]] := by
        rw [uIcc_of_le hX1, uIcc_of_le h12]; exact Icc_subset_Icc hX0 le_rfl
      rw [NfR, FarL, intervalIntegral.integral_add_adjacent_intervals (i3.mono_set hs1)
        (i3.mono_set hs2)]
    have hm : ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * mS u W x =
        aS u W * (∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * Econv (u W, (x : ℂ))) +
        aS u (-W) * ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * Econv (u (-W), (x : ℂ)) := by
      have e : (∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * mS u W x) =
          ∫ x in (0 : ℝ)..(1 / 2), (aS u W * (cexp (-(x : ℂ) / τ) * Econv (u W, (x : ℂ))) +
            aS u (-W) * (cexp (-(x : ℂ) / τ) * Econv (u (-W), (x : ℂ)))) :=
        intervalIntegral.integral_congr fun x _ ↦ by simp only [mS]; ring
      rw [e, intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl, neg_sq]
    simp only [g, brW]
    linear_combination (cexp (-(W : ℂ) ^ 2 / (2 * τ))) * (hm.symm.trans hsplit)
  obtain ⟨hN, hJ, hNJ⟩ := near_eq_J' hu hr hrR τ
  have haS : ContinuousOn (fun W : ℝ ↦ aS u W + aS u (-W)) [[0, r]] := fun W hW ↦ by
    rw [uIcc_of_le hr.le] at hW
    have hb : (W : ℂ) ∈ ball (0 : ℂ) R := real_mem_ball hrR (by rw [abs_of_nonneg hW.1]; exact hW.2)
    have hb' := neg_mem_ball hb
    exact (((differentiableAt_aS' hu hb).continuousAt.comp (f := fun W : ℝ ↦ (W : ℂ))
      (by fun_prop)).add ((differentiableAt_aS' hu hb').continuousAt.comp
        (f := fun W : ℝ ↦ -(W : ℂ)) (by fun_prop))).continuousWithinAt
  have hA : IntervalIntegrable (fun W ↦ g W * (aS u W + aS u (-W))) volume 0 r :=
    (hgc.continuousOn.mul haS).intervalIntegrable
  have htot : IntervalIntegrable (fun W : ℝ ↦
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * (aS u W * brW τ (u W)) +
      cexp (-((-W : ℝ) : ℂ) ^ 2 / (2 * τ)) * (aS u ((-W : ℝ) : ℂ) * brW τ (u ((-W : ℝ) : ℂ))))
      volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.le]
    refine (hk.mono (Icc_subset_Icc (by linarith) le_rfl)).add ?_
    exact (hk.comp continuous_neg.continuousOn fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hF : IntervalIntegrable (fun W ↦ g W * FarL u τ r W) volume 0 r := by
    have h := (htot.sub hA).sub hN
    refine h.congr fun W hW ↦ ?_
    have := hT W (uIoc_subset_uIcc hW)
    rw [this]; simp only [g]; ring
  rw [intervalIntegral.integral_congr hT, intervalIntegral.integral_add (hA.add hN) hF,
    intervalIntegral.integral_add hA hN, hNJ, ← intervalIntegral.integral_add hA hJ, epsL]
  congr 1
  refine intervalIntegral.integral_congr fun W _ ↦ ?_
  simp only [g]; ring

/-! ### The bound for `ε′` -/

lemma norm_epsL_le (hu : HypL u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    ∃ C, ∀ t σ : ℝ, 0 < t →
      ‖epsL u ((t : ℂ) * (1 + σ * I)) r‖ ≤
        C * Real.exp (-(r ^ 2 / 2 * (1 / (t * (1 + σ ^ 2))))) := by
  have hs1 := sg_le_one hu hr hrR
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ mS u p.1 p.2) (Icc 0 r ×ˢ Icc 0 (1 / 2)) := by
    rintro p ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine (continuousAt_mS' hu (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ))
      (g := fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (by fun_prop) (by fun_prop)
      (real_mem_ball hrR (by rw [abs_of_nonneg h1]; exact h2))
      (by rw [Complex.norm_real, Real.norm_of_nonneg h3]; exact h4)).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  set Mm := max M 0
  refine ⟨r * Mm, fun t σ ht ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκre : (1 / τ).re = κ := V210.re_inv_tau ht
  have hb : ∀ W ∈ Ι (0 : ℝ) r, ‖cexp (-(W : ℂ) ^ 2 / (2 * τ)) * FarL u τ r W‖ ≤
      Mm * Real.exp (-(r ^ 2 / 2 * κ)) := by
    intro W hW
    rw [uIoc_of_le hr.le] at hW
    have hW0 := hW.1.le
    have hX0 : 0 ≤ r ^ 2 / 2 - W ^ 2 / 2 := by linarith [W_sq_le' hW0 hW.2]
    have hX1 : r ^ 2 / 2 - W ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg W]
    rw [norm_mul, V210.norm_gauss_W t σ W ht, ← hκ]
    have hF : ‖FarL u τ r W‖ ≤ Mm * Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) * 1 := by
      rw [FarL]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r ^ 2 / 2 - W ^ 2 / 2)
        (b := 1 / 2) (C := Mm * Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)))
        (f := fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * mS u W x) ?_
      · refine h.trans ?_
        gcongr
        rw [abs_of_nonneg (by linarith)]; linarith
      · intro x hx
        rw [uIoc_of_le hX1] at hx
        rw [norm_mul, V210.norm_cexp_neg_div, hκre]
        have hm : ‖mS u W x‖ ≤ Mm :=
          (hM (W, x) ⟨⟨hW0, hW.2⟩, ⟨by linarith [hx.1], hx.2⟩⟩).trans (le_max_left _ _)
        have he : Real.exp (-κ * x) ≤ Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) :=
          Real.exp_le_exp.2 (by nlinarith [hx.1])
        calc Real.exp (-κ * x) * ‖mS u W x‖ ≤ Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) * Mm := by
              gcongr
          _ = _ := by ring
    calc Real.exp (-κ * (W ^ 2 / 2)) * ‖FarL u τ r W‖
        ≤ Real.exp (-κ * (W ^ 2 / 2)) * (Mm * Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) * 1) := by
          gcongr
      _ = Mm * Real.exp (-(r ^ 2 / 2 * κ)) := by
          rw [mul_one, mul_left_comm, ← Real.exp_add]; congr 2; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos hr]; ring

/-! ### Holomorphy of `𝔟` -/

/-- Where `kJ` is holomorphic. -/
def VgL (u : ℂ → ℂ) (R : ℝ) : Set (ℂ × ℂ) :=
  ({p | p.2 * p.1 ∈ ball (0 : ℂ) R ∧ -(p.2 * p.1) ∈ ball (0 : ℂ) R} ∩
    V210.fV u 1 ⁻¹' Omega) ∩ V210.fV u (-1) ⁻¹' Omega

lemma isOpen_VgL (hu : HypL u R) : IsOpen (VgL u R) := by
  set A : Set (ℂ × ℂ) := {p | p.2 * p.1 ∈ ball (0 : ℂ) R ∧ -(p.2 * p.1) ∈ ball (0 : ℂ) R}
  have hA : IsOpen A :=
    (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ p.2 * p.1)).inter
      (isOpen_ball.preimage (by fun_prop : Continuous fun p : ℂ × ℂ ↦ -(p.2 * p.1)))
  have hc : ∀ e : ℂ, (e = 1 ∨ e = -1) → ContinuousOn (V210.fV u e) A := by
    intro e he
    have hm : MapsTo (fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) A (ball (0 : ℂ) R) := by
      intro p hp
      rcases he with rfl | rfl
      · simpa using hp.1
      · simpa using hp.2
    have c1 : ContinuousOn (fun p : ℂ × ℂ ↦ u (e * (p.2 * p.1))) A :=
      ContinuousOn.comp (g := u) (f := fun p : ℂ × ℂ ↦ e * (p.2 * p.1)) (t := ball 0 R)
        hu.diff.continuousOn (by fun_prop) hm
    exact c1.prodMk
      ((by fun_prop : Continuous fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2).continuousOn)
  have h1 := (hc 1 (Or.inl rfl)).isOpen_inter_preimage hA V210.isOpen_Omega
  exact ((hc (-1) (Or.inr rfl)).mono inter_subset_left).isOpen_inter_preimage h1
    V210.isOpen_Omega

lemma differentiableOn_kJ' (hu : HypL u R) : DifferentiableOn ℂ (V210.kJ u) (VgL u R) := by
  rintro p ⟨⟨⟨hs1, hs2⟩, hO1'⟩, hO2'⟩
  have hO1 : ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [V210.fV] using hO1'
  have hO2 : ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ) ∈ Omega := by
    simpa [V210.fV] using hO2'
  refine DifferentiableAt.differentiableWithinAt ?_
  have hE := (V210.lemmaP239_a).1
  have hm : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ p.2 * p.1) p := by fun_prop
  have hn : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p := by fun_prop
  have hx : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ (1 - p.2 ^ 2) * p.1 ^ 2 / 2) p := by fun_prop
  have du1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs1)) hm
  have du2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs2)) hn
  have da1 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (p.2 * p.1)) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ p.2 * p.1) p
      (differentiableAt_aS' hu hs1) hm
  have da2 : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ aS u (-(p.2 * p.1))) p :=
    DifferentiableAt.comp (g := aS u) (f := fun p : ℂ × ℂ ↦ -(p.2 * p.1)) p
      (differentiableAt_aS' hu hs2) hn
  have de1 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (p.2 * p.1), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO1).differentiableAt (V210.isOpen_Omega.mem_nhds hO1)) (du1.prodMk hx)
  have de2 : DifferentiableAt ℂ
      (fun p : ℂ × ℂ ↦ Econv (u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2)) p :=
    DifferentiableAt.comp (g := Econv)
      (f := fun p : ℂ × ℂ ↦ ((u (-(p.2 * p.1)), (1 - p.2 ^ 2) * p.1 ^ 2 / 2) : ℂ × ℂ)) p
      ((hE _ hO2).differentiableAt (V210.isOpen_Omega.mem_nhds hO2)) (du2.prodMk hx)
  exact (da1.mul de1).add (da2.mul de2)

lemma mem_VgL (hu : HypL u R) {w : ℂ} (hw : w ∈ ball (0 : ℂ) R) {y : ℝ}
    (hy : y ∈ Icc (0 : ℝ) 1) : ((w, (y : ℂ)) : ℂ × ℂ) ∈ VgL u R := by
  have hwR := mem_ball_zero_iff.1 hw
  have hny : ‖(y : ℂ) * w‖ = y * ‖w‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hy.1]
  have hs : (y : ℂ) * w ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff, hny]; nlinarith [norm_nonneg w, hy.1, hy.2]
  have hs' := neg_mem_ball hs
  have hR1 := hu.le1
  have hx : ‖(1 - (y : ℂ) ^ 2) * w ^ 2 / 2‖ ≤ 1 / 2 := by
    rw [show (1 - (y : ℂ) ^ 2) = ((1 - y ^ 2 : ℝ) : ℂ) by push_cast; ring, norm_div, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (by nlinarith [hy.1, hy.2]), norm_pow]
    simp only [RCLike.norm_ofNat]
    have h1 : ‖w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg w]
    nlinarith [sq_nonneg y, norm_nonneg w]
  refine ⟨⟨⟨hs, hs'⟩, ?_⟩, ?_⟩
  · simpa [V210.fV] using mem_Omega_of (hu.good hs) hx
  · simpa [V210.fV] using mem_Omega_of (hu.good hs') hx

lemma differentiableOn_Bw' (hu : HypL u R) : DifferentiableOn ℂ (Bw u) (ball 0 R) := by
  have hJ : DifferentiableOn ℂ (Jf u) (ball 0 R) :=
    V210.integral_holo (isOpen_VgL hu) (differentiableOn_kJ' hu) isOpen_ball
      fun w hw y hy ↦ mem_VgL hu hw hy
  have ha : DifferentiableOn ℂ (aS u) (ball 0 R) := fun w hw ↦
    (differentiableAt_aS' hu hw).differentiableWithinAt
  have ha' : DifferentiableOn ℂ (fun w ↦ aS u (-w)) (ball 0 R) := fun w hw ↦
    (DifferentiableAt.comp (g := aS u) (f := fun w : ℂ ↦ -w) w
      (differentiableAt_aS' hu (neg_mem_ball hw)) (by fun_prop)).differentiableWithinAt
  rw [V210.Bw_eq]
  exact ((ha.add ha').add ((differentiableOn_pow 2).mul hJ)).div_const _

/-- **Lemma P246 (a)**, holomorphy: `𝔟 = bB û` is holomorphic on `|σ| < R²/2`. -/
lemma differentiableOn_bB' (hu : HypL u R) : DifferentiableOn ℂ (bB u) (ball 0 (R ^ 2 / 2)) := by
  have hd := differentiableOn_Bw' hu
  have hR := hu.pos
  have hpos : (0 : ℝ) < R ^ 2 / 2 := by positivity
  refine (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
    (ball_mem_nhds 0 hpos)).1 ⟨fun σ hσ ↦ ?_, ?_⟩
  · exact (V210.differentiableAt_bB hR hd hσ.2 (mem_ball_zero_iff.1 hσ.1)).differentiableWithinAt
  · have h0 : (2 * (0 : ℂ)) ^ (1 / 2 : ℂ) = 0 := by
      rw [mul_zero, zero_cpow (by norm_num)]
    have hB : ContinuousAt (Bw u) ((2 * (0 : ℂ)) ^ (1 / 2 : ℂ)) := by
      rw [h0]; exact (hd.differentiableAt (ball_mem_nhds 0 hR)).continuousAt
    have hs : ContinuousAt (fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) 0 := by
      have := Complex.continuousAt_cpow_const_of_re_pos (z := 2 * (0 : ℂ)) (w := 1 / 2)
        (Or.inl (by simp)) (by norm_num)
      exact this.comp (f := fun σ : ℂ ↦ 2 * σ) (by fun_prop)
    exact ContinuousAt.comp (g := Bw u) (f := fun σ : ℂ ↦ (2 * σ) ^ (1 / 2 : ℂ)) hB hs

end MockTheta.V211
