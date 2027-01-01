module

public import MockTheta.MinusLaplaceA
import Mathlib.Tactic

/-!
# The piece `Γ₀` and the function `𝔟` for an abstract amplitude and kernel

The definitions of v210 (`V210.aS`, `mS`, `Bw`, `bB`, `Fz`, `hS`, `Jf`, `kJ`) and the results of
`MinusLaplaceA` (`V211.piece_eqL`, `V211.norm_epsL_le`, `V211.differentiableOn_bB'`) with the
amplitude `V210.Aamp` and the kernel `V210.Econv` replaced by an amplitude `A`, holomorphic on an
open set `G ⊆ GdW`, and a kernel `Ke`, holomorphic on `Ω` (`n75_k_Hyp`). The proofs are those of
v210, v211 (Lemma P242, P246 (a)); only holomorphy and continuity of `A`, `Ke` are used.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real Interval

noncomputable section

namespace MockTheta.N75

open V210 (Omega Sset)

/-- The hypotheses on the amplitude `A` and the kernel `Ke`. -/
structure n75_k_Hyp (A : ℂ → ℂ) (Ke : ℂ × ℂ → ℂ) (G : Set ℂ) : Prop where
  isOpen : IsOpen G
  sub : G ⊆ V211.GdW
  dA : DifferentiableOn ℂ A G
  dK : DifferentiableOn ℂ Ke Omega

/-- The hypotheses on the path map `û`, with values in `G`. -/
structure n75_k_HypL (G : Set ℂ) (u : ℂ → ℂ) (R : ℝ) : Prop where
  pos : 0 < R
  le1 : R ≤ 1
  diff : DifferentiableOn ℂ u (ball 0 R)
  good : MapsTo u (ball 0 R) G

variable (A : ℂ → ℂ) (Ke : ℂ × ℂ → ℂ)

/-- `a(𝗌) = A(u(𝗌))·u′(𝗌)`. -/
def n75_k_aS (u : ℂ → ℂ) (s : ℂ) : ℂ := A (u s) * deriv u s

/-- `a(𝗌)E(u(𝗌), s) + a(−𝗌)E(u(−𝗌), s)`. -/
def n75_k_mS (u : ℂ → ℂ) (w s : ℂ) : ℂ :=
  n75_k_aS A u w * Ke (u w, s) + n75_k_aS A u (-w) * Ke (u (-w), s)

/-- `𝔟(w²/2)`. -/
def n75_k_Bw (u : ℂ → ℂ) (w : ℂ) : ℂ :=
  (n75_k_aS A u w + n75_k_aS A u (-w)) / √2 +
    w ^ 2 * ∫ y in (0 : ℝ)..1, n75_k_mS A Ke u (y * w) ((1 - y ^ 2) * w ^ 2 / 2) / √2

/-- `𝔟(σ) = ã(σ) + σ∫₀¹ϑ^{−1/2}ẽ(ϑσ, (1 − ϑ)σ) dϑ`. -/
def n75_k_bB (u : ℂ → ℂ) (σ : ℂ) : ℂ := n75_k_Bw A Ke u ((2 * σ) ^ (1 / 2 : ℂ))

/-- `e^{−σ/τ}·√2·ẽ(W²/2, σ − W²/2)` at `p = (W, σ)`. -/
def n75_k_Fz (u : ℂ → ℂ) (τ : ℂ) (p : ℝ × ℝ) : ℂ :=
  cexp (-(p.2 : ℂ) / τ) * n75_k_mS A Ke u p.1 ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ)

/-- `h(σ)`. -/
def n75_k_hS (u : ℂ → ℂ) (τ : ℂ) (σ : ℝ) : ℂ :=
  cexp (-(σ : ℂ) / τ) * ((√(2 * σ) : ℂ) *
    ∫ y in (0 : ℝ)..1, n75_k_mS A Ke u ((y : ℂ) * (√(2 * σ) : ℂ)) ((1 - (y : ℂ) ^ 2) * σ))

/-- `J(W)`. -/
def n75_k_Jf (u : ℂ → ℂ) (W : ℂ) : ℂ :=
  ∫ y in (0 : ℝ)..1, n75_k_mS A Ke u ((y : ℂ) * W) ((1 - (y : ℂ) ^ 2) * W ^ 2 / 2)

/-- The integrand of `J` at `p = (w, y)`. -/
def n75_k_kJ (u : ℂ → ℂ) (p : ℂ × ℂ) : ℂ :=
  n75_k_mS A Ke u (p.2 * p.1) ((1 - p.2 ^ 2) * p.1 ^ 2 / 2)

/-- The bracket `1 + ∫₀^{1/2} e^{−s/τ}Ke(û, s) ds`. -/
def n75_k_brW (τ w : ℂ) : ℂ :=
  1 + ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * Ke (w, (x : ℂ))

/-- `N(W)`. -/
def n75_k_NfR (u : ℂ → ℂ) (τ : ℂ) (r W : ℝ) : ℂ :=
  ∫ s in (0 : ℝ)..(r ^ 2 / 2 - W ^ 2 / 2), cexp (-(s : ℂ) / τ) * n75_k_mS A Ke u W s

/-- The part `r + s > σ₁` of the double integral at `W`. -/
def n75_k_FarL (u : ℂ → ℂ) (τ : ℂ) (r W : ℝ) : ℂ :=
  ∫ x in (r ^ 2 / 2 - W ^ 2 / 2)..(1 / 2), cexp (-(x : ℂ) / τ) * n75_k_mS A Ke u W x

/-- `ε′ = ∫₀^r e^{−W²/(2τ)}·(the part r + s > σ₁) dW`. -/
def n75_k_epsL (u : ℂ → ℂ) (τ : ℂ) (r : ℝ) : ℂ :=
  ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_FarL A Ke u τ r W

variable {A Ke} {G : Set ℂ} {u : ℂ → ℂ} {R : ℝ}

lemma n75_k_mem_Omega {w : ℂ} (hw : w ∈ V211.GdW) {x : ℂ} (hx : ‖x‖ ≤ 1 / 2) :
    ((w, x) : ℂ × ℂ) ∈ Omega := V211.mem_Omega_of hw hx

lemma n75_k_contK (hK : n75_k_Hyp A Ke G) {p : ℂ × ℂ} (hp : p ∈ Omega) : ContinuousAt Ke p :=
  (hK.dK.differentiableAt (V210.isOpen_Omega.mem_nhds hp)).continuousAt

lemma n75_k_diffAt_aS (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) R) : DifferentiableAt ℂ (n75_k_aS A u) s := by
  have hdu := hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)
  have hA : DifferentiableAt ℂ A (u s) :=
    hK.dA.differentiableAt (hK.isOpen.mem_nhds (hu.good hs))
  have h1 : DifferentiableAt ℂ (fun s ↦ A (u s)) s :=
    DifferentiableAt.comp (g := A) (f := u) s hA hdu
  exact h1.mul (((hu.diff.deriv isOpen_ball) s hs).differentiableAt (isOpen_ball.mem_nhds hs))

lemma n75_k_neg_mem_ball {s : ℂ} (hs : s ∈ ball (0 : ℂ) R) : -s ∈ ball (0 : ℂ) R := by
  rw [mem_ball_zero_iff, norm_neg]; exact mem_ball_zero_iff.1 hs

lemma n75_k_contAt_mS {X : Type*} [TopologicalSpace X] (hK : n75_k_Hyp A Ke G)
    (hu : n75_k_HypL G u R) {f g : X → ℂ} {x0 : X} (hf : ContinuousAt f x0)
    (hg : ContinuousAt g x0) (hs : f x0 ∈ ball (0 : ℂ) R) (hx : ‖g x0‖ ≤ 1 / 2) :
    ContinuousAt (fun x ↦ n75_k_mS A Ke u (f x) (g x)) x0 := by
  have hb' := n75_k_neg_mem_ball hs
  have hu1 : ContinuousAt u (f x0) :=
    (hu.diff.differentiableAt (isOpen_ball.mem_nhds hs)).continuousAt
  have hu2 : ContinuousAt u (-f x0) :=
    (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb')).continuousAt
  have hO1 := n75_k_mem_Omega (hK.sub (hu.good hs)) hx
  have hO2 := n75_k_mem_Omega (hK.sub (hu.good hb')) hx
  have c1 : ContinuousAt (fun x ↦ n75_k_aS A u (f x)) x0 :=
    ContinuousAt.comp (g := n75_k_aS A u) (f := f) (n75_k_diffAt_aS hK hu hs).continuousAt hf
  have c2 : ContinuousAt (fun x ↦ n75_k_aS A u (-f x)) x0 :=
    ContinuousAt.comp (g := n75_k_aS A u) (f := fun x ↦ -f x)
      (n75_k_diffAt_aS hK hu hb').continuousAt hf.neg
  have c3 : ContinuousAt (fun x ↦ Ke (u (f x), g x)) x0 :=
    ContinuousAt.comp (g := Ke) (f := fun x ↦ ((u (f x), g x) : ℂ × ℂ))
      (n75_k_contK hK hO1) ((ContinuousAt.comp (g := u) (f := f) hu1 hf).prodMk hg)
  have c4 : ContinuousAt (fun x ↦ Ke (u (-f x), g x)) x0 :=
    ContinuousAt.comp (g := Ke) (f := fun x ↦ ((u (-f x), g x) : ℂ × ℂ))
      (n75_k_contK hK hO2) ((ContinuousAt.comp (g := u) (f := fun x ↦ -f x) hu2
        hf.neg).prodMk hg)
  exact (c1.mul c3).add (c2.mul c4)

/-! ### The bracket -/

lemma n75_k_brW_eq (τ w : ℂ) : n75_k_brW Ke τ w =
    1 + (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..1, cexp (-((y : ℂ) / 2) / τ) * Ke (w, (y : ℂ) / 2) := by
  rw [n75_k_brW]
  congr 1
  have h := intervalIntegral.integral_comp_div
    (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * Ke (w, (x : ℂ))) (a := 0) (b := 1) two_ne_zero
  simp only [zero_div, ofReal_div, ofReal_ofNat] at h
  rw [h, Complex.real_smul]
  push_cast
  ring

lemma n75_k_diffOn_brW (hK : n75_k_Hyp A Ke G) (τ : ℂ) :
    DifferentiableOn ℂ (n75_k_brW Ke τ) G := by
  set g : ℂ × ℂ → ℂ × ℂ := fun p ↦ (p.1, p.2 / 2)
  have hg : Continuous g := by fun_prop
  have hV : IsOpen (g ⁻¹' Omega) := V210.isOpen_Omega.preimage hg
  have hk : DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ cexp (-(p.2 / 2) / τ) * Ke (g p))
      (g ⁻¹' Omega) := by
    intro p hp
    refine DifferentiableAt.differentiableWithinAt ?_
    have hE := hK.dK.differentiableAt (V210.isOpen_Omega.mem_nhds hp)
    exact (by fun_prop : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ cexp (-(p.2 / 2) / τ)) p).mul
      (DifferentiableAt.comp (g := Ke) (f := g) p hE (by fun_prop))
  have h := V210.integral_holo hV hk hK.isOpen fun w hw y hy ↦ by
    change ((w, (y : ℂ) / 2) : ℂ × ℂ) ∈ Omega
    refine n75_k_mem_Omega (hK.sub hw) ?_
    rw [show (y : ℂ) / 2 = ((y / 2 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hy.1])]
    linarith [hy.2]
  have e : n75_k_brW Ke τ = fun w ↦
      1 + (1 / 2 : ℂ) * ∫ y in (0 : ℝ)..1, cexp (-((y : ℂ) / 2) / τ) * Ke (w, (y : ℂ) / 2) :=
    funext (n75_k_brW_eq τ)
  rw [e]
  exact (differentiableOn_const 1).add (h.const_mul _)

/-! ### The double integral -/

lemma n75_k_sg_le_one (hu : n75_k_HypL G u R) {r : ℝ} (hr : 0 < r) (hrR : r < R) :
    r ^ 2 / 2 ≤ 1 / 2 := by
  have := hu.le1; nlinarith

lemma n75_k_contOn_Fz (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) (τ : ℂ) : ContinuousOn (n75_k_Fz A Ke u τ) (V211.RsetR r) := by
  rintro p ⟨⟨⟨h1, h2⟩, ⟨-, h4⟩⟩, h5⟩
  refine ContinuousAt.continuousWithinAt ?_
  refine (by fun_prop : Continuous fun p : ℝ × ℝ ↦ cexp (-(p.2 : ℂ) / τ)).continuousAt.mul ?_
  have h5' : p.1 ^ 2 / 2 ≤ p.2 := h5
  have hs1 := n75_k_sg_le_one hu hr hrR
  refine n75_k_contAt_mS hK hu (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ))
    (g := fun p : ℝ × ℝ ↦ ((p.2 - p.1 ^ 2 / 2 : ℝ) : ℂ)) (by fun_prop) (by fun_prop) ?_ ?_
  · rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg h1]; linarith
  · simp only [Complex.norm_real, Real.norm_eq_abs]
    rw [abs_of_nonneg (by linarith)]; linarith [sq_nonneg p.1]

lemma n75_k_integrable_ind (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) (τ : ℂ) :
    Integrable (Sset.indicator (n75_k_Fz A Ke u τ))
      ((volume.restrict (Ioc (0 : ℝ) r)).prod (volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2)))) := by
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
  obtain ⟨M, hM⟩ := (V211.isCompact_RsetR r).exists_bound_of_continuousOn
    (n75_k_contOn_Fz hK hu hr hrR τ)
  have hsub : V211.TboxR r ⊆ Icc 0 r ×ˢ Icc 0 (r ^ 2 / 2) :=
    prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self
  have hT : volume (V211.TboxR r) < ⊤ :=
    (measure_mono hsub).trans_lt (isCompact_Icc.prod isCompact_Icc).measure_lt_top
  have hmS : MeasurableSet Sset := V210.isClosed_Sset.measurableSet
  have hmT : MeasurableSet (V211.TboxR r) := measurableSet_Ioc.prod measurableSet_Ioc
  refine IntegrableOn.of_bound hT ?_ (max M 0) ?_
  · rw [aestronglyMeasurable_indicator_iff hmS, Measure.restrict_restrict hmS]
    have hsub2 : Sset ∩ V211.TboxR r ⊆ V211.RsetR r := fun p hp ↦ ⟨hsub hp.2, hp.1⟩
    exact ((n75_k_contOn_Fz hK hu hr hrR τ).mono hsub2).aestronglyMeasurable (hmS.inter hmT)
  · refine ae_restrict_of_forall_mem hmT fun p hp ↦ ?_
    by_cases hS : p ∈ Sset
    · rw [indicator_of_mem hS]; exact (hM p ⟨hsub hp, hS⟩).trans (le_max_left _ _)
    · rw [indicator_of_notMem hS, norm_zero]; exact le_max_right _ _

lemma n75_k_slice_W {r : ℝ} (τ : ℂ) {W : ℝ} (hW : W ∈ Ioc 0 r) :
    ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (n75_k_Fz A Ke u τ) (W, σ) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_NfR A Ke u τ r W := by
  have hW2 := V211.W_sq_le' hW.1.le hW.2
  have e1 : (fun σ ↦ Sset.indicator (n75_k_Fz A Ke u τ) (W, σ)) =
      (Ici (W ^ 2 / 2)).indicator (fun σ ↦ n75_k_Fz A Ke u τ (W, σ)) := by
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
  rw [e2, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hW2, n75_k_NfR,
    ← intervalIntegral.integral_const_mul]
  have h := intervalIntegral.integral_comp_add_right (fun σ ↦ n75_k_Fz A Ke u τ (W, σ))
    (W ^ 2 / 2) (a := 0) (b := r ^ 2 / 2 - W ^ 2 / 2)
  rw [zero_add, sub_add_cancel] at h
  rw [← h]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [n75_k_Fz]
  rw [show ((x + W ^ 2 / 2 - W ^ 2 / 2 : ℝ) : ℂ) = (x : ℂ) by push_cast; ring,
    ← mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast; ring

lemma n75_k_slice_sigma {r : ℝ} (hr : 0 < r) (τ : ℂ) {σ : ℝ} (hσ : σ ∈ Ioc 0 (r ^ 2 / 2)) :
    ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n75_k_Fz A Ke u τ) (W, σ) = n75_k_hS A Ke u τ σ := by
  set c := √(2 * σ) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 (by linarith [hσ.1])
  have hc2 : c ^ 2 = 2 * σ := Real.sq_sqrt (by linarith [hσ.1])
  have hcs : c ≤ r := by
    rw [hc, ← Real.sqrt_sq hr.le]; exact Real.sqrt_le_sqrt (by linarith [hσ.2])
  have e0 : ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n75_k_Fz A Ke u τ) (W, σ) =
      ∫ W in Ioc (0 : ℝ) r, (Iic c).indicator (fun W ↦ n75_k_Fz A Ke u τ (W, σ)) W := by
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
  have h := intervalIntegral.integral_comp_mul_left (fun W ↦ n75_k_Fz A Ke u τ (W, σ)) hc0.ne'
    (a := 0) (b := 1)
  rw [mul_zero, mul_one] at h
  have h' : ∫ W in (0 : ℝ)..c, n75_k_Fz A Ke u τ (W, σ) =
      c • ∫ y in (0 : ℝ)..1, n75_k_Fz A Ke u τ (c * y, σ) := by
    rw [h, smul_smul, mul_inv_cancel₀ hc0.ne', one_smul]
  rw [h', n75_k_hS, Complex.real_smul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun y _ ↦ ?_
  simp only [n75_k_Fz]
  have e3 : (((σ - (c * y) ^ 2 / 2 : ℝ)) : ℂ) = (1 - (y : ℂ) ^ 2) * σ := by
    rw [mul_pow, hc2]; push_cast; ring
  rw [e3, show ((c * y : ℝ) : ℂ) = (y : ℂ) * (c : ℂ) by push_cast; ring]
  ring

lemma n75_k_near_eq (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_NfR A Ke u τ r W)
      volume 0 r ∧
    IntervalIntegrable (n75_k_hS A Ke u τ) volume 0 (r ^ 2 / 2) ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_NfR A Ke u τ r W =
      ∫ σ in (0 : ℝ)..(r ^ 2 / 2), n75_k_hS A Ke u τ σ := by
  have hI := n75_k_integrable_ind hK hu hr hrR τ
  have hL := hI.integral_prod_left
  have hR := hI.integral_prod_right
  have hA : ∀ᵐ W ∂(volume.restrict (Ioc (0 : ℝ) r)),
      ∫ σ in Ioc (0 : ℝ) (r ^ 2 / 2), Sset.indicator (n75_k_Fz A Ke u τ) (W, σ) =
        cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_NfR A Ke u τ r W :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun W hW ↦ n75_k_slice_W τ hW
  have hB : ∀ᵐ σ ∂(volume.restrict (Ioc (0 : ℝ) (r ^ 2 / 2))),
      ∫ W in Ioc (0 : ℝ) r, Sset.indicator (n75_k_Fz A Ke u τ) (W, σ) =
        n75_k_hS A Ke u τ σ :=
    ae_restrict_of_forall_mem measurableSet_Ioc fun σ hσ ↦ n75_k_slice_sigma hr τ hσ
  have hsg : 0 ≤ r ^ 2 / 2 := by positivity
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le hr.le).2 (hL.congr hA),
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hsg).2 (hR.congr hB), ?_⟩
  rw [intervalIntegral.integral_of_le hr.le, intervalIntegral.integral_of_le hsg,
    ← integral_congr_ae hA, ← integral_congr_ae hB]
  exact integral_integral_swap (f := fun W σ ↦ Sset.indicator (n75_k_Fz A Ke u τ) (W, σ)) hI

lemma n75_k_hS_sq (τ : ℂ) {W : ℝ} (hW : 0 ≤ W) :
    (W : ℝ) • n75_k_hS A Ke u τ (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * n75_k_Jf A Ke u W) := by
  have e : √(2 * (W ^ 2 / 2)) = W := by
    rw [show 2 * (W ^ 2 / 2) = W ^ 2 by ring, Real.sqrt_sq hW]
  rw [n75_k_hS, e, Complex.real_smul, n75_k_Jf]
  have e2 : ∀ y : ℝ, (1 - (y : ℂ) ^ 2) * ((W ^ 2 / 2 : ℝ) : ℂ) =
      (1 - (y : ℂ) ^ 2) * W ^ 2 / 2 := fun y ↦ by push_cast; ring
  simp_rw [e2]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / τ) = cexp (-(W : ℂ) ^ 2 / (2 * τ)) := by
    congr 1; push_cast; ring
  rw [e3]; ring

lemma n75_k_near_eq_J (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) (τ : ℂ) :
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_NfR A Ke u τ r W)
      volume 0 r ∧
    IntervalIntegrable (fun W : ℝ ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ)) *
      ((W : ℂ) ^ 2 * n75_k_Jf A Ke u W)) volume 0 r ∧
    ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_NfR A Ke u τ r W =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * n75_k_Jf A Ke u W) := by
  obtain ⟨h1, h2, h3⟩ := n75_k_near_eq hK hu hr hrR τ
  obtain ⟨h4, h5⟩ := V211.subst_sq' hr (g := n75_k_hS A Ke u τ)
  have hc : ∀ W ∈ [[(0 : ℝ), r]], (W : ℝ) • n75_k_hS A Ke u τ (W ^ 2 / 2) =
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * ((W : ℂ) ^ 2 * n75_k_Jf A Ke u W) := fun W hW ↦ by
    rw [uIcc_of_le hr.le] at hW; exact n75_k_hS_sq τ hW.1
  refine ⟨h1, (h5.2 h2).congr fun W hW ↦ hc W (uIoc_subset_uIcc hW), ?_⟩
  rw [h3, ← h4]; exact intervalIntegral.integral_congr hc

lemma n75_k_sqrt2_Bw (u : ℂ → ℂ) (W : ℂ) :
    (√2 : ℂ) * n75_k_Bw A Ke u W =
      (n75_k_aS A u W + n75_k_aS A u (-W)) + W ^ 2 * n75_k_Jf A Ke u W := by
  have h2 : (√2 : ℂ) ≠ 0 := ofReal_ne_zero.2 (by positivity)
  rw [n75_k_Bw, n75_k_Jf, intervalIntegral.integral_div]
  field_simp

lemma n75_k_main_eq (u : ℂ → ℂ) {r : ℝ} (hr : 0 < r) (τ : ℂ) :
    ∫ σ in (0 : ℝ)..(r ^ 2 / 2), cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) *
        n75_k_bB A Ke u σ =
      ∫ W in (0 : ℝ)..r, cexp (-(W : ℂ) ^ 2 / (2 * τ)) *
        ((n75_k_aS A u W + n75_k_aS A u (-W)) + (W : ℂ) ^ 2 * n75_k_Jf A Ke u W) := by
  rw [← (V211.subst_sq' hr (g := fun σ : ℝ ↦ cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) *
    n75_k_bB A Ke u σ)).1]
  refine intervalIntegral.integral_congr_ae (ae_of_all _ fun W hW ↦ ?_)
  rw [uIoc_of_le hr.le] at hW
  have hW0 := hW.1
  have e1 : √(W ^ 2 / 2) = W / √2 := by
    rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hW0.le]
  have e2 : n75_k_bB A Ke u ((W ^ 2 / 2 : ℝ) : ℂ) = n75_k_Bw A Ke u W := by
    rw [n75_k_bB, show 2 * ((W ^ 2 / 2 : ℝ) : ℂ) = (W : ℂ) ^ 2 by push_cast; ring,
      V210.cpow_sq_half hW0.le]
  have e3 : cexp (-((W ^ 2 / 2 : ℝ) : ℂ) / τ) = cexp (-(W : ℂ) ^ 2 / (2 * τ)) := by
    congr 1; push_cast; ring
  rw [e1, e2, e3, ← n75_k_sqrt2_Bw, Complex.real_smul]
  have h2 : (0 : ℝ) < √2 := by positivity
  have hW' : (W : ℂ) ≠ 0 := ofReal_ne_zero.2 hW0.ne'
  push_cast
  field_simp

/-! ### Assembling `Γ₀` -/

lemma n75_k_contOn_E_line (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {s : ℂ}
    (hs : s ∈ ball (0 : ℂ) R) (τ : ℂ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * Ke (u s, (x : ℂ))) (Icc 0 (1 / 2)) :=
  fun x hx ↦ ((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).continuousAt.mul
    (ContinuousAt.comp (g := Ke) (f := fun x : ℝ ↦ ((u s, (x : ℂ)) : ℂ × ℂ))
      (n75_k_contK hK (n75_k_mem_Omega (hK.sub (hu.good hs))
        (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2))) (by fun_prop)))
    |>.continuousWithinAt

lemma n75_k_contOn_mS_line (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {W : ℝ}
    (hW : (W : ℂ) ∈ ball (0 : ℂ) R) (τ : ℂ) :
    ContinuousOn (fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * n75_k_mS A Ke u W x) (Icc 0 (1 / 2)) :=
  fun x hx ↦
  ((by fun_prop : Continuous fun x : ℝ ↦ cexp (-(x : ℂ) / τ)).continuousAt.mul
    (n75_k_contAt_mS hK hu (f := fun _ : ℝ ↦ (W : ℂ)) (g := fun x : ℝ ↦ (x : ℂ))
      continuousAt_const (by fun_prop) hW
      (by rw [Complex.norm_real, Real.norm_of_nonneg hx.1]; exact hx.2))).continuousWithinAt

lemma n75_k_piece_eqL (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) (τ : ℂ) :
    ∫ s in (-r)..r, cexp (-(s : ℂ) ^ 2 / (2 * τ)) * (n75_k_aS A u s * n75_k_brW Ke τ (u s)) =
      (∫ σ in (0 : ℝ)..(r ^ 2 / 2), cexp (-(σ : ℂ) / τ) * (((√σ)⁻¹ : ℝ) : ℂ) *
        n75_k_bB A Ke u σ) + n75_k_epsL A Ke u τ r := by
  have hs1 := n75_k_sg_le_one hu hr hrR
  set g : ℝ → ℂ := fun W ↦ cexp (-(W : ℂ) ^ 2 / (2 * τ))
  have hgc : Continuous g := by fun_prop
  have hball : ∀ s ∈ Icc (-r) r, (s : ℂ) ∈ ball (0 : ℂ) R := fun s hs ↦
    V211.real_mem_ball hrR (abs_le.2 hs)
  have hk : ContinuousOn (fun s : ℝ ↦ cexp (-(s : ℂ) ^ 2 / (2 * τ)) *
      (n75_k_aS A u s * n75_k_brW Ke τ (u s))) (Icc (-r) r) := fun s hs ↦ by
    have hb := hball s hs
    have h1 : ContinuousAt (fun s : ℝ ↦ n75_k_aS A u s) s :=
      (n75_k_diffAt_aS hK hu hb).continuousAt.comp (f := fun s : ℝ ↦ (s : ℂ)) (by fun_prop)
    have hcu : ContinuousAt u (s : ℂ) :=
      (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
    have hbr : ContinuousAt (n75_k_brW Ke τ) (u s) :=
      ((n75_k_diffOn_brW hK τ).differentiableAt
        (hK.isOpen.mem_nhds (hu.good hb))).continuousAt
    have h2 : ContinuousAt (fun s : ℝ ↦ n75_k_brW Ke τ (u s)) s :=
      hbr.comp (f := fun s : ℝ ↦ u s) (hcu.comp (f := fun s : ℝ ↦ (s : ℂ)) (by fun_prop))
    exact ((hgc.continuousAt).mul (h1.mul h2)).continuousWithinAt
  rw [V210.fold_integral hr.le hk, n75_k_main_eq u hr]
  have hT : ∀ W ∈ [[(0 : ℝ), r]], cexp (-(W : ℂ) ^ 2 / (2 * τ)) *
      (n75_k_aS A u W * n75_k_brW Ke τ (u W)) +
      cexp (-((-W : ℝ) : ℂ) ^ 2 / (2 * τ)) * (n75_k_aS A u ((-W : ℝ) : ℂ) *
        n75_k_brW Ke τ (u ((-W : ℝ) : ℂ))) =
      g W * (n75_k_aS A u W + n75_k_aS A u (-W)) + g W * n75_k_NfR A Ke u τ r W +
        g W * n75_k_FarL A Ke u τ r W := by
    intro W hW
    rw [uIcc_of_le hr.le] at hW
    have hb : (W : ℂ) ∈ ball (0 : ℂ) R :=
      V211.real_mem_ball hrR (by rw [abs_of_nonneg hW.1]; exact hW.2)
    have hb' := n75_k_neg_mem_ball hb
    have hX0 : 0 ≤ r ^ 2 / 2 - W ^ 2 / 2 := by linarith [V211.W_sq_le' hW.1 hW.2]
    have hX1 : r ^ 2 / 2 - W ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg W]
    have h12 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have i1 := (n75_k_contOn_E_line hK hu hb τ).intervalIntegrable_of_Icc (μ := volume) h12
    have i2 := (n75_k_contOn_E_line hK hu hb' τ).intervalIntegrable_of_Icc (μ := volume) h12
    have i3 := (n75_k_contOn_mS_line hK hu hb τ).intervalIntegrable_of_Icc (μ := volume) h12
    have hsplit : ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * n75_k_mS A Ke u W x =
        n75_k_NfR A Ke u τ r W + n75_k_FarL A Ke u τ r W := by
      have hs1 : [[(0 : ℝ), r ^ 2 / 2 - W ^ 2 / 2]] ⊆ [[(0 : ℝ), 1 / 2]] := by
        rw [uIcc_of_le hX0, uIcc_of_le h12]; exact Icc_subset_Icc le_rfl hX1
      have hs2 : [[r ^ 2 / 2 - W ^ 2 / 2, 1 / 2]] ⊆ [[(0 : ℝ), 1 / 2]] := by
        rw [uIcc_of_le hX1, uIcc_of_le h12]; exact Icc_subset_Icc hX0 le_rfl
      rw [n75_k_NfR, n75_k_FarL, intervalIntegral.integral_add_adjacent_intervals
        (i3.mono_set hs1) (i3.mono_set hs2)]
    have hm : ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * n75_k_mS A Ke u W x =
        n75_k_aS A u W * (∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * Ke (u W, (x : ℂ))) +
        n75_k_aS A u (-W) * ∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) *
          Ke (u (-W), (x : ℂ)) := by
      have e : (∫ x in (0 : ℝ)..(1 / 2), cexp (-(x : ℂ) / τ) * n75_k_mS A Ke u W x) =
          ∫ x in (0 : ℝ)..(1 / 2), (n75_k_aS A u W * (cexp (-(x : ℂ) / τ) *
            Ke (u W, (x : ℂ))) + n75_k_aS A u (-W) * (cexp (-(x : ℂ) / τ) *
              Ke (u (-W), (x : ℂ)))) :=
        intervalIntegral.integral_congr fun x _ ↦ by simp only [n75_k_mS]; ring
      rw [e, intervalIntegral.integral_add (i1.const_mul _) (i2.const_mul _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [show ((-W : ℝ) : ℂ) = -(W : ℂ) by push_cast; rfl, neg_sq]
    simp only [g, n75_k_brW]
    linear_combination (cexp (-(W : ℂ) ^ 2 / (2 * τ))) * (hm.symm.trans hsplit)
  obtain ⟨hN, hJ, hNJ⟩ := n75_k_near_eq_J hK hu hr hrR τ
  have haS : ContinuousOn (fun W : ℝ ↦ n75_k_aS A u W + n75_k_aS A u (-W)) [[0, r]] :=
    fun W hW ↦ by
    rw [uIcc_of_le hr.le] at hW
    have hb : (W : ℂ) ∈ ball (0 : ℂ) R :=
      V211.real_mem_ball hrR (by rw [abs_of_nonneg hW.1]; exact hW.2)
    have hb' := n75_k_neg_mem_ball hb
    exact (((n75_k_diffAt_aS hK hu hb).continuousAt.comp (f := fun W : ℝ ↦ (W : ℂ))
      (by fun_prop)).add ((n75_k_diffAt_aS hK hu hb').continuousAt.comp
        (f := fun W : ℝ ↦ -(W : ℂ)) (by fun_prop))).continuousWithinAt
  have hA : IntervalIntegrable (fun W ↦ g W * (n75_k_aS A u W + n75_k_aS A u (-W)))
      volume 0 r :=
    (hgc.continuousOn.mul haS).intervalIntegrable
  have htot : IntervalIntegrable (fun W : ℝ ↦
      cexp (-(W : ℂ) ^ 2 / (2 * τ)) * (n75_k_aS A u W * n75_k_brW Ke τ (u W)) +
      cexp (-((-W : ℝ) : ℂ) ^ 2 / (2 * τ)) * (n75_k_aS A u ((-W : ℝ) : ℂ) *
        n75_k_brW Ke τ (u ((-W : ℝ) : ℂ)))) volume 0 r := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hr.le]
    refine (hk.mono (Icc_subset_Icc (by linarith) le_rfl)).add ?_
    exact (hk.comp continuous_neg.continuousOn fun x hx ↦
      ⟨by linarith [hx.2], by linarith [hx.1]⟩)
  have hF : IntervalIntegrable (fun W ↦ g W * n75_k_FarL A Ke u τ r W) volume 0 r := by
    have h := (htot.sub hA).sub hN
    refine h.congr fun W hW ↦ ?_
    have := hT W (uIoc_subset_uIcc hW)
    rw [this]; simp only [g]; ring
  rw [intervalIntegral.integral_congr hT, intervalIntegral.integral_add (hA.add hN) hF,
    intervalIntegral.integral_add hA hN, hNJ, ← intervalIntegral.integral_add hA hJ,
    n75_k_epsL]
  congr 1
  refine intervalIntegral.integral_congr fun W _ ↦ ?_
  simp only [g]; ring

/-! ### The bound for `ε′` -/

lemma n75_k_norm_epsL_le (hK : n75_k_Hyp A Ke G) (hu : n75_k_HypL G u R) {r : ℝ} (hr : 0 < r)
    (hrR : r < R) :
    ∃ C, ∀ t σ : ℝ, 0 < t →
      ‖n75_k_epsL A Ke u ((t : ℂ) * (1 + σ * I)) r‖ ≤
        C * Real.exp (-(r ^ 2 / 2 * (1 / (t * (1 + σ ^ 2))))) := by
  have hs1 := n75_k_sg_le_one hu hr hrR
  have hc : ContinuousOn (fun p : ℝ × ℝ ↦ n75_k_mS A Ke u p.1 p.2)
      (Icc 0 r ×ˢ Icc 0 (1 / 2)) := by
    rintro p ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    refine (n75_k_contAt_mS hK hu (f := fun p : ℝ × ℝ ↦ (p.1 : ℂ))
      (g := fun p : ℝ × ℝ ↦ (p.2 : ℂ)) (by fun_prop) (by fun_prop)
      (V211.real_mem_ball hrR (by rw [abs_of_nonneg h1]; exact h2))
      (by rw [Complex.norm_real, Real.norm_of_nonneg h3]; exact h4)).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hc
  set Mm := max M 0
  refine ⟨r * Mm, fun t σ ht ↦ ?_⟩
  set τ : ℂ := (t : ℂ) * (1 + σ * I)
  set κ := 1 / (t * (1 + σ ^ 2)) with hκ
  have hκ0 : 0 < κ := by positivity
  have hκre : (1 / τ).re = κ := V210.re_inv_tau ht
  have hb : ∀ W ∈ Ι (0 : ℝ) r, ‖cexp (-(W : ℂ) ^ 2 / (2 * τ)) * n75_k_FarL A Ke u τ r W‖ ≤
      Mm * Real.exp (-(r ^ 2 / 2 * κ)) := by
    intro W hW
    rw [uIoc_of_le hr.le] at hW
    have hW0 := hW.1.le
    have hX0 : 0 ≤ r ^ 2 / 2 - W ^ 2 / 2 := by linarith [V211.W_sq_le' hW0 hW.2]
    have hX1 : r ^ 2 / 2 - W ^ 2 / 2 ≤ 1 / 2 := by nlinarith [sq_nonneg W]
    rw [norm_mul, V210.norm_gauss_W t σ W ht, ← hκ]
    have hF : ‖n75_k_FarL A Ke u τ r W‖ ≤ Mm * Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) * 1 := by
      rw [n75_k_FarL]
      have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := r ^ 2 / 2 - W ^ 2 / 2)
        (b := 1 / 2) (C := Mm * Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)))
        (f := fun x : ℝ ↦ cexp (-(x : ℂ) / τ) * n75_k_mS A Ke u W x) ?_
      · refine h.trans ?_
        gcongr
        rw [abs_of_nonneg (by linarith)]; linarith
      · intro x hx
        rw [uIoc_of_le hX1] at hx
        rw [norm_mul, V210.norm_cexp_neg_div, hκre]
        have hm : ‖n75_k_mS A Ke u W x‖ ≤ Mm :=
          (hM (W, x) ⟨⟨hW0, hW.2⟩, ⟨by linarith [hx.1], hx.2⟩⟩).trans (le_max_left _ _)
        have he : Real.exp (-κ * x) ≤ Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) :=
          Real.exp_le_exp.2 (by nlinarith [hx.1])
        calc Real.exp (-κ * x) * ‖n75_k_mS A Ke u W x‖ ≤
              Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) * Mm := by gcongr
          _ = _ := by ring
    calc Real.exp (-κ * (W ^ 2 / 2)) * ‖n75_k_FarL A Ke u τ r W‖
        ≤ Real.exp (-κ * (W ^ 2 / 2)) * (Mm * Real.exp (-κ * (r ^ 2 / 2 - W ^ 2 / 2)) * 1) := by
          gcongr
      _ = Mm * Real.exp (-(r ^ 2 / 2 * κ)) := by
          rw [mul_one, mul_left_comm, ← Real.exp_add]; congr 2; ring
  refine (intervalIntegral.norm_integral_le_of_norm_le_const hb).trans (le_of_eq ?_)
  rw [sub_zero, abs_of_pos hr]; ring

end MockTheta.N75
