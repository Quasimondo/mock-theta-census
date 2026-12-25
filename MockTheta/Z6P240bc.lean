module

public import MockTheta.Z6P240a
public import MockTheta.LemmaP240Final
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Complex.BranchLogRoot
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Tactic

/-!
# v210, Lemma P240 (b), (c): the clauses not in `lemmaP240`, and the whole lemma

For any `u` with `Hyp240 u` (the inverse of `𝗌` constructed in `LemmaP240Final`):

* (b) an analytic `𝗌` on `G` with `𝗌²/2 = f`, `𝗌(u₀) = 0`, `𝗌′(u₀) > 0`, and `𝗌(u(𝗌)) = 𝗌`:
  `𝗌` maps the subdomain `u(D)`, `D = {|𝗌| < (2ρ_G)^{1/2}}`, one-to-one onto `D`; the symmetry
  `u(−𝗌̄) = −\overline{u(𝗌)}` on all of `D`; and the sign of `Re u(𝗌)` for real `𝗌`;
* (c) the pairs `(u(±(2ϑσ)^{1/2}), (1 − ϑ)σ)`, `|σ| ≤ ρ`, `0 ≤ ϑ ≤ 1`, lie in a compact subset
  of `Ω`.

The square root `𝗌 = (u − u₀)·(2f/(u − u₀)²)^{1/2}` is taken on the convex (so simply connected)
rectangle `G`, where `f/(u − u₀)²` has no zero by Lemma P240 (a) (`z6_ne_zero`). The value of
`f/(u − u₀)²` at `u₀` is read off from `u`: it is `1/(2u′(0)²)`. Then `𝗌 ∘ u = id` follows from
`(𝗌 ∘ u)² = id²` on the connected disc, and the symmetry from the open mapping theorem and the
identity theorem. The argument principle is not used.
-/

@[expose] public section

open Complex Metric Real Set Filter Topology Asymptotics
open scoped ComplexConjugate

namespace MockTheta.Z6

open MockTheta.V210

/-! ### Generic lemmas -/

/-- The derivative of `𝗌 ↦ −\overline{u(−𝗌̄)}`. -/
lemma z6_hasDerivAt_negConj {u : ℂ → ℂ} {a s : ℂ} (h : HasDerivAt u a (-conj s)) :
    HasDerivAt (fun s ↦ -conj (u (-conj s))) (conj a) s := by
  rw [hasDerivAt_iff_isLittleO] at h ⊢
  have ht : Tendsto (fun s' : ℂ ↦ -conj s') (𝓝 s) (𝓝 (-conj s)) :=
    (by fun_prop : Continuous fun s' : ℂ ↦ -conj s').tendsto s
  have h1 := isLittleO_norm_norm.2 (h.comp_tendsto ht)
  rw [← isLittleO_norm_norm]
  refine h1.congr (fun s' ↦ ?_) (fun s' ↦ ?_)
  · simp only [Function.comp_apply]
    have e : -conj (u (-conj s')) - -conj (u (-conj s)) - (s' - s) • conj a =
        -conj (u (-conj s') - u (-conj s) - (-conj s' - -conj s) • a) := by
      simp only [smul_eq_mul, map_sub, map_mul, map_neg, Complex.conj_conj]; ring
    rw [e, norm_neg, Complex.norm_conj]
  · simp only [Function.comp_apply]
    rw [show -conj s' - -conj s = -conj (s' - s) by simp [map_sub]; ring, norm_neg,
      Complex.norm_conj]

/-- A continuous square root of a differentiable function is differentiable where it is not 0. -/
lemma z6_sqrt_hasDerivAt {g h : ℂ → ℂ} {x g' : ℂ} (hg : HasDerivAt g g' x)
    (hh : ContinuousAt h x) (hsq : ∀ᶠ y in 𝓝 x, h y ^ 2 = g y) (h0 : h x ≠ 0) :
    HasDerivAt h (g' / (2 * h x)) x := by
  rw [hasDerivAt_iff_tendsto_slope] at hg ⊢
  have h2 : Tendsto (fun y ↦ h y + h x) (𝓝[≠] x) (𝓝 (2 * h x)) := by
    have h1 : Tendsto (fun y ↦ h y + h x) (𝓝 x) (𝓝 (h x + h x)) := hh.add continuousAt_const
    rw [← two_mul] at h1
    exact h1.mono_left nhdsWithin_le_nhds
  have h20 : 2 * h x ≠ 0 := mul_ne_zero two_ne_zero h0
  refine (hg.div h2 h20).congr' ?_
  have hx2 : h x ^ 2 = g x := hsq.self_of_nhds
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hsq, h2.eventually_ne h20] with
    y hy hy2 hy3
  simp only [Pi.div_apply]
  rw [slope_def_field, slope_def_field, ← hy2, ← hx2]
  have : y - x ≠ 0 := sub_ne_zero.2 hy
  field_simp
  ring

/-! ### The rectangle `G` -/

lemma z6_RG_pos : 0 < RG := Real.sqrt_pos.2 (by norm_num)

lemma z6_G_sub {w : ℂ} (hw : w ∈ Gset) : w ∈ z6_Gbar := by
  obtain ⟨h1, h2, h3⟩ := hw
  obtain ⟨a1, a2⟩ := abs_lt.1 h1
  exact ⟨a1.le, a2.le, h2.le, h3.le⟩

lemma z6_G_im {w : ℂ} (hw : w ∈ Gset) : 0 < w.im := by linarith [hw.2.1]

lemma z6_convexG : Convex ℝ Gset := by
  intro x hx y hy a b ha hb hab
  obtain ⟨h1, h2, h3⟩ := hx
  obtain ⟨k1, k2, k3⟩ := hy
  obtain ⟨h1a, h1b⟩ := abs_lt.1 h1
  obtain ⟨k1a, k1b⟩ := abs_lt.1 k1
  simp only [Gset, mem_ofPred_eq, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  have hb' : b = 1 - a := by linarith
  subst hb'
  refine ⟨abs_lt.2 ⟨?_, ?_⟩, ?_, ?_⟩
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.re + 0.8),
      mul_nonneg hb (by linarith : 0 ≤ y.re + 0.8)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 0.8 - x.re),
      mul_nonneg hb (by linarith : 0 ≤ 0.8 - y.re)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ x.im - 0.005),
      mul_nonneg hb (by linarith : 0 ≤ y.im - 0.005)]
  · nlinarith [mul_nonneg ha (by linarith : 0 ≤ 1.3 - x.im),
      mul_nonneg hb (by linarith : 0 ≤ 1.3 - y.im)]

lemma z6_simplyG : IsSimplyConnected Gset := by
  have := z6_convexG.contractibleSpace ⟨u0, z6_u0_mem⟩
  change SimplyConnectedSpace Gset
  infer_instance

lemma z6_negConj_G {w : ℂ} (hw : w ∈ Gset) : -conj w ∈ Gset := by
  obtain ⟨h1, h2, h3⟩ := hw
  simp only [Gset, mem_ofPred_eq, neg_re, conj_re, neg_im, conj_im, neg_neg, abs_neg]
  exact ⟨h1, h2, h3⟩

lemma z6_negConj_ball {s : ℂ} (hs : s ∈ ball (0 : ℂ) RG) : -conj s ∈ ball (0 : ℂ) RG := by
  simpa [mem_ball_zero_iff] using hs

/-! ### `f/(u − u₀)²` -/

/-- `2f(w)/(w − u₀)²`, extended to `w = u₀`. -/
noncomputable def z6_gG (w : ℂ) : ℂ := 2 * Q2 (w - u0)

lemma z6_sub_mem_Dh {w : ℂ} (hw : 0 < w.im) : w - u0 ∈ Dh := by
  simpa [Dh] using hw

lemma z6_gG_hasDerivAt {w : ℂ} (hw : 0 < w.im) :
    HasDerivAt z6_gG (2 * deriv Q2 (w - u0)) w := by
  have hq := (differentiableOn_Q2.differentiableAt
    (isOpen_Dh.mem_nhds (z6_sub_mem_Dh hw))).hasDerivAt
  exact (HasDerivAt.comp_sub_const w u0 hq).const_mul 2

lemma z6_fF_gG (w : ℂ) : 2 * fF w = (w - u0) ^ 2 * z6_gG w := by
  have := fF_eq (w - u0)
  rw [add_sub_cancel] at this
  rw [this, z6_gG]; ring

/-- `u′(0)²·Q₂(0) = 1/2`: the value of `f/(u − u₀)²` at `u₀`, read off from `u`. -/
lemma z6_Q2_zero {u : ℂ → ℂ} (hu : Hyp240 u) {c : ℂ} (hc : HasDerivAt u c 0) :
    c ^ 2 * Q2 0 = 1 / 2 := by
  have hb : ball (0 : ℂ) RG ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 z6_RG_pos
  set U1 := dslope u 0
  have hU1 : ContinuousAt U1 0 :=
    (((differentiableOn_dslope hb).2 hu.diff).differentiableAt hb).continuousAt
  have hU10 : U1 0 = c := by simp [U1, dslope_same, hc.deriv]
  have hQ : ContinuousAt Q2 0 :=
    (differentiableOn_Q2.differentiableAt (isOpen_Dh.mem_nhds zero_mem_Dh)).continuousAt
  have hφ : ContinuousAt (fun s ↦ U1 s ^ 2 * Q2 (s * U1 s)) 0 :=
    (hU1.pow 2).mul (ContinuousAt.comp_of_eq hQ (continuousAt_id.mul hU1) (by simp))
  have hev : (fun _ ↦ (1 / 2 : ℂ)) =ᶠ[𝓝[≠] (0 : ℂ)] fun s ↦ U1 s ^ 2 * Q2 (s * U1 s) := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hb] with s hs hsb
    have e1 := sub_smul_dslope u 0 s
    have hu0 : u 0 = u0 := hu.zero
    rw [sub_zero, smul_eq_mul, hu0] at e1
    have hus : u s = u0 + s * U1 s := by linear_combination -e1
    have hf : fF (u s) = s ^ 2 / 2 := by rw [fF, hu.phi s hsb]; ring
    rw [hus, fF_eq] at hf
    have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
    refine (mul_left_cancel₀ h0 ?_).symm
    linear_combination hf
  have := tendsto_nhds_unique (hφ.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' hev)
  simpa [hU10] using this

lemma z6_gG_ne {u : ℂ → ℂ} (hu : Hyp240 u) {c : ℂ} (hc : HasDerivAt u c 0) {w : ℂ}
    (hw : w ∈ Gset) : z6_gG w ≠ 0 := by
  rcases eq_or_ne w u0 with rfl | hne
  · intro h
    have h2 := z6_Q2_zero hu hc
    rw [z6_gG, sub_self] at h
    have : Q2 0 = 0 := by linear_combination h / 2
    rw [this, mul_zero] at h2
    norm_num at h2
  · intro h
    have := z6_fF_gG w
    rw [h, mul_zero] at this
    exact z6_ne_zero (z6_G_sub hw) hne (by linear_combination this / 2)

/-! ### The function `𝗌` -/

/-- An analytic `𝗌` on `G` with `𝗌² = 2f`, `𝗌(u₀) = 0` and `𝗌′(u₀) = 1/u′(0)`. -/
lemma z6_sigma {u : ℂ → ℂ} (hu : Hyp240 u) {c : ℝ} (hc0 : 0 < c)
    (hc : HasDerivAt u (c : ℂ) 0) :
    ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ Gset ∧ (∀ w, σ w ^ 2 = 2 * fF w) ∧ σ u0 = 0 ∧
      HasDerivAt σ ((1 / c : ℝ) : ℂ) u0 := by
  have hgc : ContinuousOn z6_gG Gset := fun w hw ↦
    (z6_gG_hasDerivAt (z6_G_im hw)).continuousAt.continuousWithinAt
  obtain ⟨h, hhc, hsq⟩ := Complex.exists_continuousOn_pow_eq z6_simplyG z6_isOpen hgc
    (fun ⟨w, hw, h0⟩ ↦ z6_gG_ne hu hc hw h0) two_ne_zero
  have hh0 : ∀ w ∈ Gset, h w ≠ 0 := fun w hw h0 ↦
    z6_gG_ne hu hc hw (by rw [← hsq, h0]; ring)
  have hhd : ∀ w ∈ Gset, HasDerivAt h (2 * deriv Q2 (w - u0) / (2 * h w)) w := fun w hw ↦
    z6_sqrt_hasDerivAt (z6_gG_hasDerivAt (z6_G_im hw)) (hhc.continuousAt (z6_isOpen.mem_nhds hw))
      (Eventually.of_forall hsq) (hh0 w hw)
  set k := h u0
  set ε := k * (c : ℂ)
  have hQ := z6_Q2_zero hu hc
  have hk2 : k ^ 2 = 2 * Q2 0 := by rw [hsq, z6_gG, sub_self]
  have hcne : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc0.ne'
  have hε2 : ε ^ 2 = 1 := by
    simp only [ε]; rw [mul_pow, hk2]; linear_combination 2 * hQ
  refine ⟨fun w ↦ ε * ((w - u0) * h w), fun w hw ↦ ?_, fun w ↦ ?_, by simp, ?_⟩
  · exact (((hasDerivAt_id w).sub_const u0).mul (hhd w hw)).differentiableAt.const_mul ε
      |>.differentiableWithinAt
  · have e : (ε * ((w - u0) * h w)) ^ 2 = ε ^ 2 * ((w - u0) ^ 2 * h w ^ 2) := by ring
    rw [e, hε2, hsq, z6_fF_gG]; ring
  · have := (((hasDerivAt_id u0).sub_const u0).mul (hhd u0 z6_u0_mem)).const_mul ε
    refine this.congr_deriv ?_
    simp only [id, sub_self, zero_mul, add_zero, one_mul]
    have e : ε * h u0 = c * (2 * Q2 0) := by rw [← hk2]; simp only [ε, k]; ring
    have e2 : (c : ℂ) * (c * (2 * Q2 0)) = 1 := by linear_combination 2 * hQ
    rw [e, (eq_one_div_of_mul_eq_one_right e2)]
    simp

/-- If `w` maps the disc `D` into `G` with `f(w(𝗌)) = 𝗌²/2`, `w(0) = u₀`, `w′(0) = c`, and `σ`
is as in `z6_sigma`, then `σ(w(𝗌)) = 𝗌` on `D`. -/
lemma z6_sigma_comp {σ : ℂ → ℂ} (hσd : DifferentiableOn ℂ σ Gset)
    (hσsq : ∀ w, σ w ^ 2 = 2 * fF w) (hσ0 : σ u0 = 0) {c : ℝ} (hc0 : 0 < c)
    (hσk : HasDerivAt σ ((1 / c : ℝ) : ℂ) u0) {w : ℂ → ℂ}
    (hwd : DifferentiableOn ℂ w (ball 0 RG)) (hwm : MapsTo w (ball 0 RG) Gset)
    (hwf : ∀ s ∈ ball (0 : ℂ) RG, 2 * fF (w s) = s ^ 2) (hw0 : w 0 = u0)
    (hwc : HasDerivAt w (c : ℂ) 0) : ∀ s ∈ ball (0 : ℂ) RG, σ (w s) = s := by
  have hb : ball (0 : ℂ) RG ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 z6_RG_pos
  set F := fun s ↦ σ (w s) with hFdef
  have hFd : DifferentiableOn ℂ F (ball 0 RG) := hσd.comp hwd hwm
  have hF0 : F 0 = 0 := by simp [F, hw0, hσ0]
  have hFsq : ∀ s ∈ ball (0 : ℂ) RG, F s ^ 2 = s ^ 2 := fun s hs ↦ by
    simp only [F]; rw [hσsq, hwf s hs]
  have hk' : HasDerivAt σ ((1 / c : ℝ) : ℂ) (w 0) := by rwa [hw0]
  have hFd0 : HasDerivAt F 1 0 := by
    have := hk'.comp 0 hwc
    refine this.congr_deriv ?_
    push_cast
    rw [one_div, inv_mul_cancel₀ (ofReal_ne_zero.2 hc0.ne')]
  set F1 := dslope F 0
  have hF1c : ContinuousOn F1 (ball 0 RG) := ((differentiableOn_dslope hb).2 hFd).continuousOn
  have hF10 : F1 0 = 1 := by simp [F1, dslope_same, hFd0.deriv]
  have hFe : ∀ s, F s = s * F1 s := fun s ↦ by
    have := sub_smul_dslope F 0 s
    rw [sub_zero, smul_eq_mul, hF0, sub_zero] at this
    exact this.symm
  have hall : ∀ s ∈ ball (0 : ℂ) RG, F1 s ^ 2 = 1 := fun s hs ↦ by
    rcases eq_or_ne s 0 with rfl | h0
    · rw [hF10, one_pow]
    · have := hFsq s hs
      rw [hFe, mul_pow] at this
      exact mul_left_cancel₀ (pow_ne_zero 2 h0) (by rw [this, mul_one])
  have hconst : EqOn F1 (fun _ ↦ 1) (ball 0 RG) :=
    (convex_ball (0 : ℂ) RG).isPreconnected.eq_of_sq_eq hF1c continuousOn_const
      (fun s hs ↦ by simp [hall s hs]) (fun _ ↦ one_ne_zero) (mem_ball_self z6_RG_pos) hF10
  intro s hs
  change F s = s
  rw [hFe, hconst hs, mul_one]

/-! ### Lemma P240 (b) -/

/-- The clauses of Lemma P240 (b) for `u` with `Hyp240 u`. -/
theorem z6_P240b {u : ℂ → ℂ} (hu : Hyp240 u) :
    ∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ Gset ∧ (∀ w ∈ Gset, σ w ^ 2 / 2 = fF w) ∧ σ u0 = 0 ∧
      (∃ k : ℝ, 0 < k ∧ HasDerivAt σ k u0) ∧
      IsOpen (u '' ball 0 RG) ∧ IsConnected (u '' ball 0 RG) ∧ u '' ball 0 RG ⊆ Gset ∧
      BijOn σ (u '' ball 0 RG) (ball 0 RG) ∧ (∀ s ∈ ball (0 : ℂ) RG, σ (u s) = s) ∧
      (∀ w ∈ u '' ball 0 RG, u (σ w) = w) ∧ InjOn u (ball 0 RG) ∧
      (∀ s ∈ ball (0 : ℂ) RG, u (-conj s) = -conj (u s)) ∧
      ∀ x : ℝ, |x| < RG → (0 < x → 0 < (u x).re) ∧ (x < 0 → (u x).re < 0) := by
  have hb : ball (0 : ℂ) RG ∈ 𝓝 (0 : ℂ) := ball_mem_nhds 0 z6_RG_pos
  obtain ⟨c, hc0, hcd⟩ := hu.deriv0
  have hcu : HasDerivAt u (c : ℂ) 0 := by
    have := (hu.diff.differentiableAt hb).hasDerivAt; rwa [hcd] at this
  obtain ⟨σ, hσd, hσsq, hσ0, hσk⟩ := z6_sigma hu hc0 hcu
  have hu0 : u 0 = u0 := hu.zero
  have hfu : ∀ s ∈ ball (0 : ℂ) RG, 2 * fF (u s) = s ^ 2 := fun s hs ↦ by
    rw [fF, hu.phi s hs]; ring
  have hσu := z6_sigma_comp hσd hσsq hσ0 hc0 hσk hu.diff (fun s hs ↦ hu.mapsTo s hs) hfu hu0 hcu
  have hinj : InjOn u (ball 0 RG) := fun s hs t ht hst ↦ by
    rw [← hσu s hs, ← hσu t ht, hst]
  -- the open mapping theorem
  have hDo : IsOpen (u '' ball 0 RG) := by
    rcases (hu.diff.analyticOnNhd isOpen_ball).is_constant_or_isOpen
      (convex_ball (0 : ℂ) RG).isPreconnected with ⟨w, hw⟩ | ho
    · exfalso
      have hx : ((RG / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) RG := by
        rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [z6_RG_pos])]
        linarith [z6_RG_pos]
      have h1 := hσu _ hx
      rw [hw _ hx, ← hw 0 (mem_ball_self z6_RG_pos), hσu 0 (mem_ball_self z6_RG_pos)] at h1
      have : (RG / 2 : ℝ) = 0 := by exact_mod_cast h1.symm
      linarith [z6_RG_pos]
    · exact ho _ subset_rfl isOpen_ball
  -- the symmetry
  set v : ℂ → ℂ := fun s ↦ -conj (u (-conj s)) with hvdef
  have hvd : ∀ s ∈ ball (0 : ℂ) RG, HasDerivAt v (conj (deriv u (-conj s))) s := fun s hs ↦
    z6_hasDerivAt_negConj ((hu.diff.differentiableAt
      (isOpen_ball.mem_nhds (z6_negConj_ball hs))).hasDerivAt)
  have hvD : DifferentiableOn ℂ v (ball 0 RG) := fun s hs ↦
    (hvd s hs).differentiableAt.differentiableWithinAt
  have hv0 : v 0 = u0 := by simp [v, hu0, z6_neg_conj_u0]
  have hvc : HasDerivAt v (c : ℂ) 0 := by
    have h1 : HasDerivAt u (c : ℂ) (-conj 0) := by simpa using hcu
    simpa using z6_hasDerivAt_negConj h1
  have hvf : ∀ s ∈ ball (0 : ℂ) RG, 2 * fF (v s) = s ^ 2 := fun s hs ↦ by
    simp only [v]
    rw [fF_neg_conj, ← map_ofNat (starRingEnd ℂ) 2, ← map_mul,
      hfu _ (z6_negConj_ball hs)]
    simp
  have hσv := z6_sigma_comp hσd hσsq hσ0 hc0 hσk hvD
    (fun s hs ↦ z6_negConj_G (hu.mapsTo _ (z6_negConj_ball hs))) hvf hv0 hvc
  have hev : v =ᶠ[𝓝 0] u := by
    have hmem : u '' ball 0 RG ∈ 𝓝 (v 0) := by
      rw [hv0, ← hu0]; exact hDo.mem_nhds ⟨0, mem_ball_self z6_RG_pos, rfl⟩
    filter_upwards [hvc.continuousAt.preimage_mem_nhds hmem, hb] with s hs hsb
    obtain ⟨t, ht, hts⟩ := hs
    have : t = s := by rw [← hσu t ht, hts, hσv s hsb]
    rw [this] at hts
    exact hts.symm
  have hvu : EqOn v u (ball 0 RG) :=
    (hvD.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_eventuallyEq
      (hu.diff.analyticOnNhd isOpen_ball) (convex_ball (0 : ℂ) RG).isPreconnected
      (mem_ball_self z6_RG_pos) hev
  have hsym : ∀ s ∈ ball (0 : ℂ) RG, u (-conj s) = -conj (u s) := fun s hs ↦ by
    have := hvu hs
    simp only [v] at this
    rw [← this]; simp
  -- the sign of `Re u(x)` for real `x`
  have hxb : ∀ x : ℝ, |x| < RG → (x : ℂ) ∈ ball (0 : ℂ) RG := fun x hx ↦ by
    rwa [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
  have hodd : ∀ x : ℝ, |x| < RG → (u (-x : ℝ)).re = -(u x).re := fun x hx ↦ by
    have := hsym _ (hxb x hx)
    rw [Complex.conj_ofReal] at this
    push_cast; rw [this]; simp
  have hne : ∀ x : ℝ, |x| < RG → x ≠ 0 → (u x).re ≠ 0 := fun x hx h0 hre ↦ by
    have h1 := hsym _ (hxb x hx)
    rw [Complex.conj_ofReal] at h1
    have h2 : -conj (u x) = u x := Complex.ext (by simp [hre]) (by simp)
    rw [h2] at h1
    have h3 : (-x : ℂ) ∈ ball (0 : ℂ) RG := by
      have := hxb (-x) (by rwa [abs_neg]); push_cast at this; exact this
    have := hinj h3 (hxb x hx) h1
    have : (x : ℂ) = 0 := by linear_combination -this / 2
    exact h0 (by exact_mod_cast this)
  have hR : HasDerivAt (fun x : ℝ ↦ (u x).re) c 0 := by
    have := HasDerivAt.real_of_complex (z := 0) (by simpa using hcu)
    simpa using this
  have hcontR : ContinuousOn (fun x : ℝ ↦ (u x).re) (Ioo 0 RG) := fun x hx ↦ by
    have hx' : |x| < RG := by rw [abs_of_pos hx.1]; exact hx.2
    have := (hu.diff.differentiableAt (isOpen_ball.mem_nhds (hxb x hx'))).continuousAt
    exact (Complex.continuous_re.continuousAt.comp
      (this.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨x1, hx1, hx1R⟩ : ∃ x1 ∈ Ioo 0 RG, 0 < (u x1).re := by
    have ht := (hasDerivAt_iff_tendsto_slope.1 hR).mono_left
      (nhdsWithin_mono _ (fun x (hx : x ∈ Ioi (0 : ℝ)) ↦ ((mem_Ioi.1 hx).ne' : x ≠ 0)))
    have hev2 := ht.eventually (lt_mem_nhds hc0)
    obtain ⟨x, hx, hxs⟩ := ((hev2.and (Ioo_mem_nhdsGT z6_RG_pos)).and
      self_mem_nhdsWithin).exists
    refine ⟨x, hx.2, ?_⟩
    rw [slope_def_field] at hx
    have h0 : (u ((0 : ℝ) : ℂ)).re = 0 := by simp [hu0, u0]
    rw [h0, sub_zero, sub_zero] at hx
    exact (div_pos_iff_of_pos_right hxs).1 hx.1
  have hpos : ∀ x ∈ Ioo 0 RG, 0 < (u x).re := by
    intro y hy
    rcases lt_or_gt_of_ne (hne y (by rw [abs_of_pos hy.1]; exact hy.2) hy.1.ne') with h | h
    · exfalso
      obtain ⟨z, hz, hz0⟩ := isPreconnected_Ioo.intermediate_value hy hx1 hcontR
        ⟨h.le, hx1R.le⟩
      exact hne z (by rw [abs_of_pos hz.1]; exact hz.2) hz.1.ne' hz0
    · exact h
  have hDc : IsConnected (u '' ball 0 RG) :=
    ((convex_ball (0 : ℂ) RG).isConnected (nonempty_ball.2 z6_RG_pos)).image u
      hu.diff.continuousOn
  refine ⟨σ, hσd, fun w _ ↦ by rw [hσsq]; ring, hσ0, ⟨1 / c, by positivity, hσk⟩, hDo, hDc,
    ?_, ⟨?_, ?_, ?_⟩, hσu, ?_, hinj, hsym, ?_⟩
  · rintro _ ⟨s, hs, rfl⟩; exact hu.mapsTo s hs
  · rintro _ ⟨s, hs, rfl⟩; rw [hσu s hs]; exact hs
  · rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
    rw [hσu s hs, hσu t ht] at h; rw [h]
  · intro s hs; exact ⟨u s, ⟨s, hs, rfl⟩, hσu s hs⟩
  · rintro _ ⟨s, hs, rfl⟩; rw [hσu s hs]
  · intro x hx
    refine ⟨fun h ↦ hpos x ⟨h, by rwa [abs_of_pos h] at hx⟩, fun h ↦ ?_⟩
    have h1 := hpos (-x) ⟨by linarith, by rwa [abs_of_neg h] at hx⟩
    have h2 := hodd (-x) (by rwa [abs_neg])
    rw [neg_neg] at h2
    linarith

/-! ### Lemma P240 (c) -/

/-- The second sentence of Lemma P240 (c): the pairs `(u(𝗌), (1 − ϑ)σ)` with `𝗌² = 2ϑσ`,
`|σ| ≤ ρ`, `0 ≤ ϑ ≤ 1` lie in a compact subset of `Ω`. -/
theorem z6_P240c {u : ℂ → ℂ} (hu : Hyp240 u) :
    ∃ K : Set (ℂ × ℂ), IsCompact K ∧ K ⊆ Omega ∧ ∀ σ : ℂ, ‖σ‖ ≤ rhoB → ∀ ϑ ∈ Icc (0 : ℝ) 1,
      ∀ s : ℂ, s ^ 2 = 2 * ϑ * σ → ((u s, (1 - ϑ) * σ) : ℂ × ℂ) ∈ K := by
  set T : Set (ℂ × ℂ) := {p | ‖p.1‖ ^ 2 / 2 ≤ rhoB ∧ ‖p.2‖ ≤ rhoB - ‖p.1‖ ^ 2 / 2}
  have hTc : IsClosed T :=
    (isClosed_le (by fun_prop : Continuous fun p : ℂ × ℂ ↦ ‖p.1‖ ^ 2 / 2) continuous_const).inter
      (isClosed_le (by fun_prop : Continuous fun p : ℂ × ℂ ↦ ‖p.2‖)
        (by fun_prop : Continuous fun p : ℂ × ℂ ↦ rhoB - ‖p.1‖ ^ 2 / 2))
  have hTb : Bornology.IsBounded T := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1)).subset fun p hp ↦ ?_
    obtain ⟨h1, h2⟩ := hp
    have hr : rhoB = 0.26 := rfl
    rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor
    · nlinarith [norm_nonneg p.1]
    · nlinarith [norm_nonneg p.1]
  have hTK : IsCompact T := Metric.isCompact_of_isClosed_isBounded hTc hTb
  refine ⟨(fun p : ℂ × ℂ ↦ ((u p.1, p.2) : ℂ × ℂ)) '' T, hTK.image_of_continuousOn ?_, ?_, ?_⟩
  · intro p hp
    have hb := mem_ball_of_disc hp.1
    have hc := (hu.diff.differentiableAt (isOpen_ball.mem_nhds hb)).continuousAt
    exact ((hc.comp continuous_fst.continuousAt).prodMk
      continuous_snd.continuousAt).continuousWithinAt
  · rintro _ ⟨p, hp, rfl⟩
    exact mem_Omega_u hu hp.1 hp.2
  · intro σ hσ ϑ hϑ s hs
    refine ⟨(s, (1 - ϑ) * σ), ⟨?_, ?_⟩, rfl⟩
    · have : ‖s‖ ^ 2 = 2 * ϑ * ‖σ‖ := by
        rw [← norm_pow, hs, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hϑ.1]
      change ‖s‖ ^ 2 / 2 ≤ rhoB
      nlinarith [hϑ.2, norm_nonneg σ]
    · have : ‖s‖ ^ 2 = 2 * ϑ * ‖σ‖ := by
        rw [← norm_pow, hs, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg hϑ.1]
      change ‖(1 - ϑ : ℂ) * σ‖ ≤ rhoB - ‖s‖ ^ 2 / 2
      rw [norm_mul, show (1 - ϑ : ℂ) = ((1 - ϑ : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hϑ.2]), this]
      nlinarith [hϑ.2, norm_nonneg σ]

/-! ### The whole lemma -/

/-- **v210, Lemma P240 (b), (c)**, all clauses. `u` is the inverse of `𝗌` of `lemmaP240`
(`Hyp240`: analytic on the disc `D = {|𝗌| < (2ρ_G)^{1/2}}`, `ρ_G = 0.27`, into `G`,
`Φ(u(𝗌)) = A₀ − 𝗌²/2`, `u(0) = u₀`, `u′(0) > 0`, and `|𝗌|²/2 + π|u(𝗌)| > ρ` for
`|𝗌|²/2 ≤ ρ = 0.26`). (b): an analytic `𝗌` on `G` with `𝗌²/2 = f`, `𝗌(u₀) = 0`, `𝗌′(u₀) > 0`;
it maps the subdomain `u(D)` of `G` (open, connected) one-to-one onto `D`, with inverse `u`;
`u(−𝗌̄) = −\overline{u(𝗌)}` on `D`; for real `𝗌 ≠ 0` the sign of `Re u(𝗌)` is that of `𝗌`.
(c): the pairs `(u(𝗌), (1 − ϑ)σ)` with `𝗌² = 2ϑσ` (both square roots), `|σ| ≤ ρ`,
`0 ≤ ϑ ≤ 1`, lie in a compact subset of `Ω`.

Scope: as stated in v210, with "a subdomain of `G`" made explicit as `u(D)`; `𝗌` is constructed
as a square root of `2f` on the convex rectangle `G` (a continuous branch on a simply connected
domain, Mathlib), and one-to-one-ness, the symmetry and the sign come from `𝗌 ∘ u = id` (no
argument principle); `Ω` is `Omega` of Lemma P238.

[formalises: v210 Lemma P240 (b and c)] -/
theorem lemmaP240bc : ∃ u : ℂ → ℂ, Hyp240 u ∧
    (∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ Gset ∧ (∀ w ∈ Gset, σ w ^ 2 / 2 = fF w) ∧
        σ u0 = 0 ∧ (∃ k : ℝ, 0 < k ∧ HasDerivAt σ k u0) ∧
        IsOpen (u '' ball 0 RG) ∧ IsConnected (u '' ball 0 RG) ∧ u '' ball 0 RG ⊆ Gset ∧
        BijOn σ (u '' ball 0 RG) (ball 0 RG) ∧ (∀ s ∈ ball (0 : ℂ) RG, σ (u s) = s) ∧
        (∀ w ∈ u '' ball 0 RG, u (σ w) = w) ∧ InjOn u (ball 0 RG) ∧
        (∀ s ∈ ball (0 : ℂ) RG, u (-conj s) = -conj (u s)) ∧
        ∀ x : ℝ, |x| < RG → (0 < x → 0 < (u x).re) ∧ (x < 0 → (u x).re < 0)) ∧
      ∃ K : Set (ℂ × ℂ), IsCompact K ∧ K ⊆ Omega ∧ ∀ σ : ℂ, ‖σ‖ ≤ rhoB →
        ∀ ϑ ∈ Icc (0 : ℝ) 1, ∀ s : ℂ, s ^ 2 = 2 * ϑ * σ → ((u s, (1 - ϑ) * σ) : ℂ × ℂ) ∈ K := by
  obtain ⟨u, hu⟩ := lemmaP240
  exact ⟨u, hu, z6_P240b hu, z6_P240c hu⟩

/-- **v210, Lemma P240**, whole: (a) of `lemmaP240a` and (b), (c) of `lemmaP240bc`.

Scope: as in `lemmaP240a` and `lemmaP240bc`: `Ḡ = closure G` is the closed rectangle
`[−0.8, 0.8] × [0.005, 1.3]`; zeros are excluded by a certified quadtree and a Taylor bound in
place of the argument principle; the subdomain of (b) is `u(D)`; `Ω` is `Omega` of Lemma P238.

[formalises: v210 Lemma P240] -/
theorem lemmaP240_whole :
    (IsOpen {u : ℂ | 0 < u.im} ∧ closure Gset ⊆ {u : ℂ | 0 < u.im} ∧
      AnalyticOnNhd ℂ fF {u : ℂ | 0 < u.im} ∧
      (∀ u, 0 < u.im → HasDerivAt fF (Ball.fD u) u) ∧
      (∀ u ∈ closure Gset, ‖Ball.fD u‖ ≤ 6) ∧
      frontier Gset = closure Gset \ Gset ∧ (∀ u ∈ frontier Gset, 0.27 < ‖fF u‖) ∧
      u0 ∈ Gset ∧ (∀ u ∈ closure Gset, fF u = 0 ↔ u = u0) ∧
      fF u0 = 0 ∧ Ball.fD u0 = 0 ∧
      HasDerivAt Ball.fD (1 + goldenRatio⁻¹ / (2 * (1 - goldenRatio⁻¹)) : ℝ) u0 ∧
      (1 + goldenRatio⁻¹ / (2 * (1 - goldenRatio⁻¹)) : ℝ) ≠ 0) ∧
    ∃ u : ℂ → ℂ, Hyp240 u ∧
    (∃ σ : ℂ → ℂ, DifferentiableOn ℂ σ Gset ∧ (∀ w ∈ Gset, σ w ^ 2 / 2 = fF w) ∧
        σ u0 = 0 ∧ (∃ k : ℝ, 0 < k ∧ HasDerivAt σ k u0) ∧
        IsOpen (u '' ball 0 RG) ∧ IsConnected (u '' ball 0 RG) ∧ u '' ball 0 RG ⊆ Gset ∧
        BijOn σ (u '' ball 0 RG) (ball 0 RG) ∧ (∀ s ∈ ball (0 : ℂ) RG, σ (u s) = s) ∧
        (∀ w ∈ u '' ball 0 RG, u (σ w) = w) ∧ InjOn u (ball 0 RG) ∧
        (∀ s ∈ ball (0 : ℂ) RG, u (-conj s) = -conj (u s)) ∧
        ∀ x : ℝ, |x| < RG → (0 < x → 0 < (u x).re) ∧ (x < 0 → (u x).re < 0)) ∧
      ∃ K : Set (ℂ × ℂ), IsCompact K ∧ K ⊆ Omega ∧ ∀ σ : ℂ, ‖σ‖ ≤ rhoB →
        ∀ ϑ ∈ Icc (0 : ℝ) 1, ∀ s : ℂ, s ^ 2 = 2 * ϑ * σ → ((u s, (1 - ϑ) * σ) : ℂ × ℂ) ∈ K :=
  ⟨lemmaP240a, lemmaP240bc⟩

end MockTheta.Z6
