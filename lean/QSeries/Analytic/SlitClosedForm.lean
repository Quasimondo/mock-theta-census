module

public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
public import Mathlib.MeasureTheory.Integral.DivergenceTheorem
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic

/-!
# Closed 1-forms on a slit half-plane: primitives and path independence

`slitDom a b = {(x, y) : y > 0} ∖ ({a} × (0, b])` is the upper half-plane slit along a vertical
segment from the real axis up to `z₀ = (a, b)`. For a 1-form `P dx + Q dy` on it which is closed
(`∂_yP = ∂ₓQ = Qx`, all three continuous), `Q = O(|y − b|^{−1/2})` near `z₀`, `Q(a, ·)` integrable
on `(b, ∞)` and `P → 0` as `y → ∞` uniformly on vertical strips:

* `slitPrim_hasFDerivAt`, `slitPrim_tendsto_tip`, `slitPrim_tendsto_top`: the explicit
  primitive `slitPrim a b P Q` satisfies `dΦ = P dx + Q dy` on `slitDom a b`,
  `Φ → −∫_b^∞ Q(a, s) ds` at `z₀` and `Φ → 0` as `y → ∞`, uniformly on vertical strips;
* `slitDom_path_integral`: for every path `γ : (t₀, t₁) → slitDom a b`, continuous and
  differentiable off a countable set (e.g. piecewise `C¹`), with `γ(t) → z₀` as `t → t₀` and
  `Im γ(t) → ∞` with bounded `Re γ` as `t → t₁`, whose integrand is integrable,
  `∫_γ (P dx + Q dy) = ∫_b^∞ Q(a, s) ds`: the integral equals the one along the vertical ray;
* `greenForm_closed`: the Lewis–Zagier Green's form `[f, g] = f_τ g dτ + f g_τ̄ dτ̄` of two
  functions with `Δ₀f = k f`, `Δ₀g = k g` (`Δ₀ = ∂ₓ² + ∂_y²`) is closed;
* `greenForm_slit_path_integral`: the two combined, for the Green's form of two such functions.
-/

@[expose] public section

noncomputable section

namespace QSeries.Analytic

open MeasureTheory Set Filter Topology Complex

/-- The upper half-plane slit along `{a} × (0, b]`, in coordinates `(x, y)`. -/
def slitDom (a b : ℝ) : Set (ℝ × ℝ) := {p | 0 < p.2 ∧ (p.1 = a → b < p.2)}

lemma isOpen_slitDom (a b : ℝ) : IsOpen (slitDom a b) := by
  have : slitDom a b = {p : ℝ × ℝ | 0 < p.2} ∩ ({p | p.1 ≠ a} ∪ {p | b < p.2}) := by
    ext p; simp only [slitDom, mem_ofPred_eq, mem_inter_iff, mem_union]; tauto
  rw [this]
  exact (isOpen_lt continuous_const continuous_snd).inter
    ((isOpen_ne_fun continuous_fst continuous_const).union
      (isOpen_lt continuous_const continuous_snd))

lemma slitDom_vert {a b x y Y s : ℝ} (hp : (x, y) ∈ slitDom a b) (hY : b < Y) (hY0 : 0 < Y)
    (hs : s ∈ uIcc y Y) : (x, s) ∈ slitDom a b := by
  obtain ⟨h1, h2⟩ := hp
  rcases mem_uIcc.1 hs with ⟨h3, h4⟩ | ⟨h3, h4⟩
  · exact ⟨h1.trans_le h3, fun hx ↦ (h2 hx).trans_le h3⟩
  · exact ⟨hY0.trans_le h3, fun _ ↦ hY.trans_le h3⟩

lemma slitDom_horiz {a b Y : ℝ} (hY : b < Y) (hY0 : 0 < Y) (t : ℝ) : (t, Y) ∈ slitDom a b :=
  ⟨hY0, fun _ ↦ hY⟩

lemma slitDom_continuousOn_snd {a b : ℝ} {F : ℝ → ℝ → ℂ}
    (hF : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (slitDom a b)) (x : ℝ) :
    ContinuousOn (F x) {s | (x, s) ∈ slitDom a b} :=
  hF.comp (continuous_const.prodMk continuous_id).continuousOn fun _ hs ↦ hs

lemma slitDom_isOpen_snd (a b x : ℝ) : IsOpen {s | (x, s) ∈ slitDom a b} :=
  (isOpen_slitDom a b).preimage (continuous_const.prodMk continuous_id)

/-- A neighbourhood `[x − δ, x + δ] × [[y, Y]]` of a vertical segment inside `slitDom a b`. -/
lemma slitDom_box {a b x y Y : ℝ} (hp : (x, y) ∈ slitDom a b) (hY : b < Y) (hY0 : 0 < Y) :
    ∃ δ > 0, ∀ x' ∈ Metric.closedBall x δ, ∀ s ∈ uIcc y Y, (x', s) ∈ slitDom a b := by
  by_cases hx : x = a
  · refine ⟨1, one_pos, fun x' _ s hs ↦ ?_⟩
    have := slitDom_vert hp hY hY0 hs
    exact ⟨this.1, fun _ ↦ this.2 hx⟩
  · refine ⟨|x - a| / 2, by have := abs_pos.2 (sub_ne_zero.2 hx); positivity,
      fun x' hx' s hs ↦ ⟨(slitDom_vert hp hY hY0 hs).1, fun hxa ↦ ?_⟩⟩
    simp only at hxa
    rw [Metric.mem_closedBall, Real.dist_eq, hxa, abs_sub_comm] at hx'
    have := abs_pos.2 (sub_ne_zero.2 hx)
    linarith

/-- `|x|^r` is interval integrable for `r > −1`. -/
lemma intervalIntegrable_abs_rpow {r : ℝ} (hr : -1 < r) (c d : ℝ) :
    IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume c d := by
  have hpos : ∀ c : ℝ, 0 ≤ c → IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume 0 c := by
    intro c hc
    refine (intervalIntegral.intervalIntegrable_rpow' hr (a := 0) (b := c)).congr ?_
    rw [uIoc_of_le hc]
    intro x hx
    simp only
    rw [abs_of_pos hx.1]
  have h0 : ∀ c : ℝ, IntervalIntegrable (fun x : ℝ ↦ |x| ^ r) volume 0 c := by
    intro c
    rcases le_total 0 c with hc | hc
    · exact hpos c hc
    · have := (IntervalIntegrable.iff_comp_neg (f := fun x : ℝ ↦ |x| ^ r)).1
        (hpos (-c) (by linarith))
      simpa only [abs_neg, neg_neg, neg_zero] using this
  exact (h0 c).symm.trans (h0 d)

section Primitive

variable {a b : ℝ} {P Q Qx : ℝ → ℝ → ℂ}

/-- The primitive: `Φ(x, y) = −∫_Y^∞ Q(a, s) ds + ∫_a^x P(t, Y) dt − ∫_y^Y Q(x, s) ds`. -/
def slitPrim (a b : ℝ) (P Q : ℝ → ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  -(∫ s in Ioi (b + 1), Q a s) + (∫ t in a..p.1, P t (b + 1)) - ∫ s in p.2..(b + 1), Q p.1 s

variable (hb : 0 < b)
  (hP : ContinuousOn (fun p : ℝ × ℝ ↦ P p.1 p.2) (slitDom a b))
  (hQ : ContinuousOn (fun p : ℝ × ℝ ↦ Q p.1 p.2) (slitDom a b))
  (hQx : ContinuousOn (fun p : ℝ × ℝ ↦ Qx p.1 p.2) (slitDom a b))
  (hdP : ∀ p ∈ slitDom a b, HasDerivAt (P p.1) (Qx p.1 p.2) p.2)
  (hdQ : ∀ p ∈ slitDom a b, HasDerivAt (fun x ↦ Q x p.2) (Qx p.1 p.2) p.1)

include hb hQ in
lemma slitPrim_deriv_y {p : ℝ × ℝ} (hp : p ∈ slitDom a b) :
    HasDerivAt (fun y ↦ slitPrim a b P Q (p.1, y)) (Q p.1 p.2) p.2 := by
  have hY : b < b + 1 := by linarith
  have hY0 : 0 < b + 1 := by linarith
  have hc := slitDom_continuousOn_snd hQ p.1
  have hop := slitDom_isOpen_snd a b p.1
  have hmem : p.2 ∈ {s | (p.1, s) ∈ slitDom a b} := hp
  have hint : IntervalIntegrable (Q p.1) volume p.2 (b + 1) :=
    (hc.mono fun s hs ↦ slitDom_vert hp hY hY0 hs).intervalIntegrable
  have h := intervalIntegral.integral_hasDerivAt_left hint
    (hc.stronglyMeasurableAtFilter hop _ hmem) (hc.continuousAt (hop.mem_nhds hmem))
  have h2 := (hasDerivAt_const p.2 (-(∫ s in Ioi (b + 1), Q a s) +
    ∫ t in a..p.1, P t (b + 1))).sub h
  simp only [sub_neg_eq_add, zero_add] at h2
  exact h2

include hb hP hQ hQx hdP hdQ in
lemma slitPrim_deriv_x {p : ℝ × ℝ} (hp : p ∈ slitDom a b) :
    HasDerivAt (fun x ↦ slitPrim a b P Q (x, p.2)) (P p.1 p.2) p.1 := by
  have hY : b < b + 1 := by linarith
  have hY0 : 0 < b + 1 := by linarith
  obtain ⟨δ, hδ, hbox⟩ := slitDom_box (x := p.1) (y := p.2) hp hY hY0
  set K := Metric.closedBall p.1 δ ×ˢ uIcc p.2 (b + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_uIcc
  have hKD : K ⊆ slitDom a b := fun q hq ↦ hbox q.1 hq.1 q.2 hq.2
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hQx.mono hKD)
  have hseg : ∀ x ∈ Metric.closedBall p.1 δ, ∀ s ∈ uIcc p.2 (b + 1), (x, s) ∈ slitDom a b :=
    hbox
  have hcQ : ∀ x ∈ Metric.closedBall p.1 δ, ContinuousOn (Q x) (uIcc p.2 (b + 1)) :=
    fun x hx ↦ (slitDom_continuousOn_snd hQ x).mono fun s hs ↦ hseg x hx s hs
  have hcQx : ContinuousOn (Qx p.1) (uIcc p.2 (b + 1)) :=
    (slitDom_continuousOn_snd hQx p.1).mono fun s hs ↦ hseg p.1 (Metric.mem_closedBall_self
      hδ.le) s hs
  have hball : Metric.ball p.1 δ ∈ 𝓝 p.1 := Metric.ball_mem_nhds _ hδ
  have hV := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x s ↦ Q x s) (F' := fun x s ↦ Qx x s) (bound := fun _ ↦ M) (a := p.2)
    (b := b + 1) (μ := volume) hball
    (Filter.eventually_of_mem hball fun x hx ↦
      ((hcQ x (Metric.ball_subset_closedBall hx)).mono uIoc_subset_uIcc).aestronglyMeasurable
        measurableSet_uIoc)
    (hcQ p.1 (Metric.mem_closedBall_self hδ.le)).intervalIntegrable
    ((hcQx.mono uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun s hs x hx ↦ hM (x, s)
      ⟨Metric.ball_subset_closedBall hx, uIoc_subset_uIcc hs⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun s hs x hx ↦ hdQ (x, s)
      (hseg x (Metric.ball_subset_closedBall hx) s (uIoc_subset_uIcc hs)))
  have hFTC : ∫ s in p.2..(b + 1), Qx p.1 s = P p.1 (b + 1) - P p.1 p.2 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hdP (p.1, s) (hseg p.1 (Metric.mem_closedBall_self hδ.le) s hs))
      hcQx.intervalIntegrable
  have hPc : Continuous fun t ↦ P t (b + 1) :=
    hP.comp_continuous (continuous_id.prodMk continuous_const) fun t ↦ slitDom_horiz hY hY0 t
  have hH := (hPc.integral_hasStrictDerivAt a p.1).hasDerivAt
  have h := ((hasDerivAt_const p.1 (-(∫ s in Ioi (b + 1), Q a s))).add hH).sub hV.2
  rw [hFTC, show (0 : ℂ) + P p.1 (b + 1) - (P p.1 (b + 1) - P p.1 p.2) = P p.1 p.2 by ring] at h
  exact h

include hb hP hQ hQx hdP hdQ in
/-- `Φ` is differentiable on `slitDom a b` with `dΦ = P dx + Q dy`. -/
theorem slitPrim_hasFDerivAt {p : ℝ × ℝ} (hp : p ∈ slitDom a b) :
    HasFDerivAt (slitPrim a b P Q)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (P p.1 p.2)).coprod
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Q p.1 p.2))) p := by
  have hD : ∀ᶠ v in 𝓝 p, v ∈ slitDom a b := (isOpen_slitDom a b).mem_nhds hp
  have hsr : Continuous fun c : ℂ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) c :=
    (ContinuousLinearMap.smulRightL ℝ ℝ ℂ (1 : ℝ →L[ℝ] ℝ)).continuous
  have h := hasStrictFDerivAt_uncurry_coprod (u := p)
    (f := fun x y ↦ slitPrim a b P Q (x, y))
    (f₁ := fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (P x y))
    (f₂ := fun x y ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Q x y))
    (hD.mono fun v hv ↦ (slitPrim_deriv_x hb hP hQ hQx hdP hdQ hv).hasFDerivAt)
    (hD.mono fun v hv ↦ (slitPrim_deriv_y hb hQ hv).hasFDerivAt)
    (hsr.continuousAt.comp (hP.continuousAt ((isOpen_slitDom a b).mem_nhds hp)))
    (hsr.continuousAt.comp (hQ.continuousAt ((isOpen_slitDom a b).mem_nhds hp)))
  exact h.hasFDerivAt

include hb hP hQ in
/-- `Φ → −∫_b^∞ Q(a, s) ds` at the tip `(a, b)` of the slit. -/
theorem slitPrim_tendsto_tip
    (hsing : ∃ C ρ, 0 < ρ ∧ ∀ x y, (x, y) ∈ slitDom a b → |x - a| < ρ → |y - b| < ρ → y ≠ b →
      ‖Q x y‖ ≤ C * |y - b| ^ (-(1 / 2) : ℝ))
    (hint : IntegrableOn (Q a) (Ioi b)) :
    Tendsto (slitPrim a b P Q) (𝓝[slitDom a b] (a, b)) (𝓝 (-∫ s in Ioi b, Q a s)) := by
  obtain ⟨C, ρ, hρ, hC⟩ := hsing
  set l := 𝓝[slitDom a b] (a, b)
  set ρ₁ := min (ρ / 2) (1 / 2)
  have hρ₁ : 0 < ρ₁ := lt_min (half_pos hρ) one_half_pos
  have hρ₁ρ : ρ₁ < ρ := (min_le_left _ _).trans_lt (half_lt_self hρ)
  have hρ₁1 : ρ₁ < 1 := (min_le_right _ _).trans_lt one_half_lt_one
  set L := b - ρ₁
  -- eventual properties along `l`
  have hfst : Tendsto (fun p : ℝ × ℝ ↦ p.1) l (𝓝 a) :=
    (continuous_fst.tendsto (a, b)).mono_left nhdsWithin_le_nhds
  have hsnd : Tendsto (fun p : ℝ × ℝ ↦ p.2) l (𝓝 b) :=
    (continuous_snd.tendsto (a, b)).mono_left nhdsWithin_le_nhds
  have hD : ∀ᶠ p in l, p ∈ slitDom a b := self_mem_nhdsWithin
  have h1 : ∀ᶠ p in l, |p.1 - a| < ρ₁ := (hfst.eventually (Metric.ball_mem_nhds a hρ₁)).mono
    fun p hp ↦ by rwa [Real.dist_eq] at hp
  have h2 : ∀ᶠ p in l, |p.2 - b| < ρ₁ := (hsnd.eventually (Metric.ball_mem_nhds b hρ₁)).mono
    fun p hp ↦ by rwa [Real.dist_eq] at hp
  -- the horizontal part
  have hY : b < b + 1 := by linarith
  have hY0 : 0 < b + 1 := by linarith
  have hPc : Continuous fun t ↦ P t (b + 1) :=
    hP.comp_continuous (continuous_id.prodMk continuous_const) fun t ↦ slitDom_horiz hY hY0 t
  have hH : Tendsto (fun p : ℝ × ℝ ↦ ∫ t in a..p.1, P t (b + 1)) l (𝓝 0) := by
    have h0 := (hPc.integral_hasStrictDerivAt a a).hasDerivAt.continuousAt.tendsto
    rw [intervalIntegral.integral_same] at h0
    exact h0.comp hfst
  -- the bound on the compact part
  set K := Metric.closedBall a ρ₁ ×ˢ Icc (b + ρ₁) (b + 1)
  have hK : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hKD : K ⊆ slitDom a b := fun q hq ↦ ⟨by linarith [hq.2.1], fun _ ↦ by linarith [hq.2.1]⟩
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hQ.mono hKD)
  -- the vertical part as an integral over a fixed interval
  set F : ℝ × ℝ → ℝ → ℂ := fun p ↦ (Ioi p.2).indicator (Q p.1)
  have hV : ∀ᶠ p in l, ∫ s in p.2..(b + 1), Q p.1 s = ∫ s in Ioc L (b + 1), F p s := by
    filter_upwards [h2] with p hp
    obtain ⟨hp1, hp2⟩ := abs_lt.1 hp
    have hset : Ioc L (b + 1) ∩ Ioi p.2 = Ioc p.2 (b + 1) := by
      ext s
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h4⟩, h3⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨by linarith, h4⟩, h3⟩
    rw [intervalIntegral.integral_of_le (by linarith), setIntegral_indicator measurableSet_Ioi,
      hset]
  have hF0 : ∫ s in Ioc L (b + 1), (Ioi b).indicator (Q a) s = ∫ s in b..(b + 1), Q a s := by
    have hset : Ioc L (b + 1) ∩ Ioi b = Ioc b (b + 1) := by
      ext s
      simp only [mem_Ioc, mem_inter_iff, mem_Ioi]
      constructor
      · rintro ⟨⟨_, h4⟩, h3⟩; exact ⟨h3, h4⟩
      · rintro ⟨h3, h4⟩; exact ⟨⟨by linarith, h4⟩, h3⟩
    rw [setIntegral_indicator measurableSet_Ioi, intervalIntegral.integral_of_le hY.le, hset]
  have hmemD : ∀ p : ℝ × ℝ, p ∈ slitDom a b → ∀ s, p.2 < s → (p.1, s) ∈ slitDom a b :=
    fun p hp s hs ↦ ⟨hp.1.trans hs, fun h ↦ (hp.2 h).trans hs⟩
  have hbdd : ∀ᵐ s ∂volume, s ≠ b := by
    rw [ae_iff]; simp
  set bound : ℝ → ℝ := fun s ↦ |C| * |s - b| ^ (-(1 / 2) : ℝ) + |M|
  have hbound_nn : ∀ s, 0 ≤ bound s := fun s ↦ by positivity
  have hlim := tendsto_integral_filter_of_dominated_convergence
    (μ := volume.restrict (Ioc L (b + 1))) (l := l) (F := F) (f := (Ioi b).indicator (Q a))
    bound ?meas ?bdd ?bint ?lim
  rotate_left
  · filter_upwards [hD] with p hp
    refine AEStronglyMeasurable.restrict ?_
    rw [aestronglyMeasurable_indicator_iff measurableSet_Ioi]
    exact ContinuousOn.aestronglyMeasurable ((slitDom_continuousOn_snd hQ p.1).mono
      fun s hs ↦ hmemD p hp s hs) measurableSet_Ioi
  · filter_upwards [hD, h1, h2] with p hp hp1 hp2
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae hbdd] with s hs hsb
    simp only [F]
    by_cases hps : p.2 < s
    · rw [indicator_of_mem (mem_Ioi.2 hps)]
      have hD' := hmemD p hp s hps
      by_cases hsρ : |s - b| < ρ
      · exact (hC p.1 s hD' (hp1.trans hρ₁ρ) hsρ hsb).trans
          (by have := Real.rpow_nonneg (abs_nonneg (s - b)) (-(1 / 2) : ℝ)
              nlinarith [le_abs_self C, abs_nonneg M])
      · have hs1 : b + ρ₁ ≤ s := by
          rw [not_lt] at hsρ
          rcases le_abs'.1 hsρ with h | h
          · linarith [hs.1]
          · linarith
        have := hM (p.1, s) ⟨by rw [Metric.mem_closedBall, Real.dist_eq]; exact hp1.le,
          hs1, hs.2⟩
        have h0 : 0 ≤ |C| * |s - b| ^ (-(1 / 2) : ℝ) := by positivity
        exact this.trans ((le_abs_self M).trans (by linarith))
    · rw [indicator_of_notMem (by simpa using hps), norm_zero]; exact hbound_nn s
  · refine Integrable.add (Integrable.const_mul ?_ _) (integrable_const _)
    have h := (intervalIntegrable_abs_rpow (r := (-(1 / 2) : ℝ))
      (by norm_num) (L - b) 1).comp_sub_right b
    rw [show L - b + b = L by ring, show (1 : ℝ) + b = b + 1 by ring,
      intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)] at h
    exact h
  · filter_upwards [ae_restrict_of_ae hbdd] with s hsb
    rcases lt_or_gt_of_ne hsb with hs | hs
    · rw [indicator_of_notMem (by simpa using hs.le)]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hsnd.eventually (lt_mem_nhds hs)] with p hp
      simp only [F]
      rw [indicator_of_notMem (by simpa using hp.le)]
    · rw [indicator_of_mem (mem_Ioi.2 hs)]
      have hcont : ContinuousAt (fun p : ℝ × ℝ ↦ Q p.1 p.2) (a, s) :=
        hQ.continuousAt ((isOpen_slitDom a b).mem_nhds ⟨hb.trans hs, fun _ ↦ hs⟩)
      have hc2 : Tendsto (fun p : ℝ × ℝ ↦ (p.1, s)) l (𝓝 (a, s)) :=
        hfst.prodMk_nhds tendsto_const_nhds
      refine (hcont.tendsto.comp hc2).congr' ?_
      filter_upwards [hsnd.eventually (gt_mem_nhds hs)] with p hp
      simp only [F, Function.comp]
      rw [indicator_of_mem (mem_Ioi.2 hp)]
  rw [hF0] at hlim
  have hlim2 := (tendsto_const_nhds (x := -(∫ s in Ioi (b + 1), Q a s))).add hH |>.sub
    (hlim.congr' (hV.mono fun p hp ↦ hp.symm))
  have hval : -(∫ s in Ioi (b + 1), Q a s) + 0 - ∫ s in b..(b + 1), Q a s =
      -∫ s in Ioi b, Q a s := by
    rw [← intervalIntegral.integral_Ioi_sub_Ioi hint hY.le]; ring
  rw [hval] at hlim2
  exact hlim2

include hb hP hQ hQx hdP hdQ in
/-- `Φ → 0` as `y → ∞`, uniformly on vertical strips `|x − a| ≤ R`. -/
theorem slitPrim_tendsto_top
    (hdecay : ∀ R ε : ℝ, 0 < ε → ∃ Y, ∀ x y, Y ≤ y → |x - a| ≤ R → ‖P x y‖ ≤ ε)
    (hint : IntegrableOn (Q a) (Ioi b)) (R ε : ℝ) (hε : 0 < ε) :
    ∃ Y, ∀ x y, Y ≤ y → |x - a| ≤ R → ‖slitPrim a b P Q (x, y)‖ ≤ ε := by
  have hY : b < b + 1 := by linarith
  -- the tail of the vertical integral
  have htail : Tendsto (fun y ↦ (∫ s in Ioi b, Q a s) - ∫ s in b..y, Q a s) atTop (𝓝 0) := by
    have := (intervalIntegral_tendsto_integral_Ioi b hint tendsto_id).const_sub
      (∫ s in Ioi b, Q a s)
    simpa using this
  obtain ⟨Y₁, hY₁⟩ := (Metric.tendsto_atTop.1 htail) (ε / 2) (half_pos hε)
  set ε' := ε / (2 * (|R| + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨Y₂, hY₂⟩ := hdecay R ε' hε'
  refine ⟨max (max Y₁ Y₂) (b + 1), fun x y hy hx ↦ ?_⟩
  have hy1 : Y₁ ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hy2 : Y₂ ≤ y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hy
  have hyb : b + 1 ≤ y := le_trans (le_max_right _ _) hy
  have hyb' : b < y := by linarith
  have hy0 : 0 < y := by linarith
  -- `Φ(x, y) = Φ(a, y) + ∫_a^x P(t, y) dt`
  have hPc : Continuous fun t ↦ P t y :=
    hP.comp_continuous (continuous_id.prodMk continuous_const) fun t ↦ slitDom_horiz hyb' hy0 t
  have hFTC : ∫ t in a..x, P t y = slitPrim a b P Q (x, y) - slitPrim a b P Q (a, y) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun x' ↦ slitPrim a b P Q (x', y))
      (f' := fun t ↦ P t y)
      (fun t _ ↦ slitPrim_deriv_x (p := (t, y)) hb hP hQ hQx hdP hdQ (slitDom_horiz hyb' hy0 t))
      (hPc.intervalIntegrable _ _)
  have hII : ∀ c d : ℝ, b ≤ c → b ≤ d → IntervalIntegrable (Q a) volume c d := by
    intro c d hc hd
    refine intervalIntegrable_iff.2 (hint.mono_set fun s hs ↦ ?_)
    rcases mem_uIoc.1 hs with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact mem_Ioi.2 (lt_of_le_of_lt hc h1)
    · exact mem_Ioi.2 (lt_of_le_of_lt hd h1)
  have hΦa : slitPrim a b P Q (a, y) = -((∫ s in Ioi b, Q a s) - ∫ s in b..y, Q a s) := by
    have e1 := intervalIntegral.integral_Ioi_sub_Ioi hint hY.le
    have e3 := intervalIntegral.integral_add_adjacent_intervals (hII b y le_rfl hyb'.le)
      (hII y (b + 1) hyb'.le hY.le)
    rw [slitPrim, intervalIntegral.integral_same]
    linear_combination e1 - e3
  have hH : ‖∫ t in a..x, P t y‖ ≤ ε / 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := x)
      (C := ε') (f := fun t ↦ P t y) fun t ht ↦ by
        refine hY₂ t y hy2 ?_
        rcases mem_uIoc.1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [abs_of_pos (by linarith)]
          have := le_abs_self (x - a); linarith
        · rw [abs_of_nonpos (by linarith)]
          have := neg_abs_le (x - a); linarith
    refine h.trans ?_
    have hR : |x - a| ≤ |R| := hx.trans (le_abs_self R)
    calc ε' * |x - a| ≤ ε' * |R| := by gcongr
      _ ≤ ε / 2 := by
        simp only [ε']
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg R]
  have hT : ‖(∫ s in Ioi b, Q a s) - ∫ s in b..y, Q a s‖ ≤ ε / 2 := by
    have := hY₁ y hy1
    rw [dist_zero_right] at this
    exact this.le
  have e : slitPrim a b P Q (x, y) =
      -((∫ s in Ioi b, Q a s) - ∫ s in b..y, Q a s) + ∫ t in a..x, P t y := by
    rw [hFTC, hΦa]; ring
  rw [e]
  calc _ ≤ ‖-((∫ s in Ioi b, Q a s) - ∫ s in b..y, Q a s)‖ + ‖∫ t in a..x, P t y‖ := norm_add_le _ _
    _ ≤ ε / 2 + ε / 2 := by rw [norm_neg]; exact add_le_add hT hH
    _ = ε := by ring

include hb hP hQ hQx hdP hdQ in
/-- **Path independence on the slit half-plane.** For a path `γ : (t₀, t₁) → slitDom a b`
(continuous, differentiable off a countable set) from the tip `a + bi` (`γ(t) → a + bi` as
`t → t₀`) to `i∞` (`Im γ(t) → ∞`, `Re γ` bounded, as `t → t₁`) with integrable integrand,
`∫_γ (P dx + Q dy) = ∫_b^∞ Q(a, s) ds`, the integral along the vertical ray. -/
theorem slitDom_path_integral
    (hsing : ∃ C ρ, 0 < ρ ∧ ∀ x y, (x, y) ∈ slitDom a b → |x - a| < ρ → |y - b| < ρ → y ≠ b →
      ‖Q x y‖ ≤ C * |y - b| ^ (-(1 / 2) : ℝ))
    (hint : IntegrableOn (Q a) (Ioi b))
    (hdecay : ∀ R ε : ℝ, 0 < ε → ∃ Y, ∀ x y, Y ≤ y → |x - a| ≤ R → ‖P x y‖ ≤ ε)
    {γ : ℝ → ℂ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hγc : ContinuousOn γ (Ioo t₀ t₁))
    (hγD : ∀ t ∈ Ioo t₀ t₁, ((γ t).re, (γ t).im) ∈ slitDom a b)
    {S : Set ℝ} (hS : S.Countable) (hγd : ∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t)
    (h₀ : Tendsto γ (𝓝[>] t₀) (𝓝 (a + b * I)))
    (h₁ : Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop)
    (hR : ∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re - a| ≤ R)
    (hi : IntegrableOn (fun t ↦ ((deriv γ t).re : ℂ) * P (γ t).re (γ t).im +
      ((deriv γ t).im : ℂ) * Q (γ t).re (γ t).im) (Ioo t₀ t₁)) :
    ∫ t in Ioo t₀ t₁, (((deriv γ t).re : ℂ) * P (γ t).re (γ t).im +
      ((deriv γ t).im : ℂ) * Q (γ t).re (γ t).im) = ∫ s in Ioi b, Q a s := by
  set Φ := slitPrim a b P Q
  set L₀ := -∫ s in Ioi b, Q a s
  set c : ℝ → ℝ × ℝ := fun t ↦ ((γ t).re, (γ t).im)
  set G : ℝ → ℂ := fun t ↦ if t ≤ t₀ then L₀ else if t₁ ≤ t then 0 else Φ (c t)
  set f' : ℝ → ℂ := fun t ↦ ((deriv γ t).re : ℂ) * P (γ t).re (γ t).im +
    ((deriv γ t).im : ℂ) * Q (γ t).re (γ t).im
  have hGeq : ∀ t ∈ Ioo t₀ t₁, G t = Φ (c t) := fun t ht ↦ by
    simp [G, not_le.2 ht.1, not_le.2 ht.2]
  have hGev : ∀ t ∈ Ioo t₀ t₁, G =ᶠ[𝓝 t] fun t ↦ Φ (c t) := fun t ht ↦
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) hGeq
  have hcc : ∀ t ∈ Ioo t₀ t₁, ContinuousAt c t := fun t ht ↦ by
    have := hγc.continuousAt (isOpen_Ioo.mem_nhds ht)
    exact (Complex.continuous_re.continuousAt.comp this).prodMk
      (Complex.continuous_im.continuousAt.comp this)
  have hΦd : ∀ t ∈ Ioo t₀ t₁, HasFDerivAt Φ _ (c t) := fun t ht ↦
    slitPrim_hasFDerivAt hb hP hQ hQx hdP hdQ (hγD t ht)
  -- the derivative
  have hd : ∀ t ∈ Ioo t₀ t₁ \ S, HasDerivAt G (f' t) t := by
    intro t ht
    have hγ := (hγd t ht).hasDerivAt
    have hc : HasDerivAt c ((deriv γ t).re, (deriv γ t).im) t :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hγ).prodMk
        (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hγ)
    have h := (hΦd t ht.1).comp_hasDerivAt t hc
    refine (h.congr_deriv ?_).congr_of_eventuallyEq (hGev t ht.1)
    simp [f', ContinuousLinearMap.coprod_apply, Complex.real_smul]
    rfl
  -- continuity on `[t₀, t₁]`
  have hc0 : Tendsto (fun t ↦ Φ (c t)) (𝓝[>] t₀) (𝓝 L₀) := by
    have hev : ∀ᶠ t in 𝓝[>] t₀, t ∈ Ioo t₀ t₁ := Ioo_mem_nhdsGT ht
    have hct : Tendsto c (𝓝[>] t₀) (𝓝[slitDom a b] (a, b)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun t ht ↦ hγD t ht⟩
      have h1 := (Complex.continuous_re.tendsto _).comp h₀
      have h2 := (Complex.continuous_im.tendsto _).comp h₀
      simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
        add_zero, add_im, mul_im, zero_add] at h1 h2
      exact h1.prodMk_nhds h2
    exact (slitPrim_tendsto_tip hb hP hQ hsing hint).comp hct
  have hc1 : Tendsto (fun t ↦ Φ (c t)) (𝓝[<] t₁) (𝓝 0) := by
    obtain ⟨R, hR⟩ := hR
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨Y, hY⟩ := slitPrim_tendsto_top hb hP hQ hQx hdP hdQ hdecay hint R (ε / 2)
      (half_pos hε)
    filter_upwards [Ioo_mem_nhdsLT ht, h₁.eventually_ge_atTop Y] with t ht hYt
    rw [dist_zero_right]
    exact (hY _ _ hYt (hR t ht)).trans_lt (half_lt_self hε)
  have hcont : ContinuousOn G (Icc t₀ t₁) := by
    intro t hti
    rcases eq_or_lt_of_le hti.1 with h0 | h0
    · rw [← h0, continuousWithinAt_Icc_iff_Ici ht, ← continuousWithinAt_Ioi_iff_Ici]
      have hG0 : G t₀ = L₀ := by simp [G]
      rw [ContinuousWithinAt, hG0]
      refine hc0.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT ht] with s hs using (hGeq s hs).symm
    rcases eq_or_lt_of_le hti.2 with h1 | h1
    · rw [h1, continuousWithinAt_Icc_iff_Iic ht, ← continuousWithinAt_Iio_iff_Iic]
      have hG1 : G t₁ = 0 := by simp [G, not_le.2 ht]
      rw [ContinuousWithinAt, hG1]
      refine hc1.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT ht] with s hs using (hGeq s hs).symm
    · have hmem : t ∈ Ioo t₀ t₁ := ⟨h0, h1⟩
      refine ContinuousAt.continuousWithinAt ?_
      refine ContinuousAt.congr ?_ (hGev t hmem).symm
      exact (hΦd t hmem).continuousAt.comp (hcc t hmem)
  have hII : IntervalIntegrable f' volume t₀ t₁ := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht.le,
      integrableOn_Ioc_iff_integrableOn_Ioo]
    exact hi
  have key := integral_eq_of_hasDerivAt_off_countable_of_le G f' ht.le hS hcont hd hII
  rw [intervalIntegral.integral_of_le ht.le, integral_Ioc_eq_integral_Ioo] at key
  have hG1 : G t₁ = 0 := by simp [G, not_le.2 ht]
  have hG0 : G t₀ = L₀ := by simp [G]
  rw [hG1, hG0, zero_sub, neg_neg] at key
  exact key

end Primitive

/-! ### The Lewis–Zagier Green's form -/

section Green

/-- The `dx`-coefficient `f_τ g + f g_τ̄` of `[f, g] = f_τ g dτ + f g_τ̄ dτ̄`, from the values and
first partial derivatives (`f_τ = (fₓ − i f_y)/2`, `g_τ̄ = (gₓ + i g_y)/2`). -/
def greenP (f fx fy g gx gy : ℂ) : ℂ := (fx - I * fy) / 2 * g + f * ((gx + I * gy) / 2)

/-- The `dy`-coefficient `i(f_τ g − f g_τ̄)` of `[f, g]`. -/
def greenQ (f fx fy g gx gy : ℂ) : ℂ := I * ((fx - I * fy) / 2 * g - f * ((gx + I * gy) / 2))

/-- `∂ₓ` of the `dy`-coefficient (`= ∂_y` of the `dx`-coefficient when `[f, g]` is closed). -/
def greenQx (f fx fy fxx fxy g gx gy gxx gxy : ℂ) : ℂ :=
  I * ((fxx - I * fxy) / 2 * g + (fx - I * fy) / 2 * gx - fx * ((gx + I * gy) / 2) -
    f * ((gxx + I * gxy) / 2))

/-- `[f, g](v) = Re v·P + Im v·Q`. -/
lemma greenP_greenQ_apply (f fx fy g gx gy v : ℂ) :
    (fx - I * fy) / 2 * g * v + f * ((gx + I * gy) / 2) * (starRingEnd ℂ) v =
      (v.re : ℂ) * greenP f fx fy g gx gy + (v.im : ℂ) * greenQ f fx fy g gx gy := by
  obtain ⟨r, t, rfl⟩ : ∃ r t : ℝ, v = r + t * I := ⟨v.re, v.im, (re_add_im v).symm⟩
  simp only [greenP, greenQ, map_add, map_mul, conj_ofReal, conj_I, add_re, add_im, ofReal_re,
    ofReal_im, mul_re, mul_im, I_re, I_im]
  push_cast
  have hI : I * I = -1 := I_mul_I
  ring

/-- `∂ₓ` of the `dy`-coefficient along a horizontal line. -/
lemma greenQ_hasDerivAt {f fx fy g gx gy : ℝ → ℂ} {fxx fyx gxx gyx : ℂ} {x : ℝ}
    (hf : HasDerivAt f (fx x) x) (hfx : HasDerivAt fx fxx x) (hfy : HasDerivAt fy fyx x)
    (hg : HasDerivAt g (gx x) x) (hgx : HasDerivAt gx gxx x) (hgy : HasDerivAt gy gyx x) :
    HasDerivAt (fun x ↦ greenQ (f x) (fx x) (fy x) (g x) (gx x) (gy x))
      (greenQx (f x) (fx x) (fy x) fxx fyx (g x) (gx x) (gy x) gxx gyx) x := by
  have h := ((((hfx.sub (hfy.const_mul I)).div_const 2).mul hg).sub
    (hf.mul ((hgx.add (hgy.const_mul I)).div_const 2))).const_mul I
  refine h.congr_deriv ?_
  simp only [greenQx, Pi.sub_apply, Pi.add_apply]
  ring

/-- `∂_y` of the `dx`-coefficient along a vertical line. -/
lemma greenP_hasDerivAt {f fx fy g gx gy : ℝ → ℂ} {fxy fyy gxy gyy : ℂ} {y : ℝ}
    (hf : HasDerivAt f (fy y) y) (hfx : HasDerivAt fx fxy y) (hfy : HasDerivAt fy fyy y)
    (hg : HasDerivAt g (gy y) y) (hgx : HasDerivAt gx gxy y) (hgy : HasDerivAt gy gyy y) :
    HasDerivAt (fun y ↦ greenP (f y) (fx y) (fy y) (g y) (gx y) (gy y))
      ((fxy - I * fyy) / 2 * g y + (fx y - I * fy y) / 2 * gy y +
        fy y * ((gx y + I * gy y) / 2) + f y * ((gxy + I * gyy) / 2)) y := by
  have h := (((hfx.sub (hfy.const_mul I)).div_const 2).mul hg).add
    (hf.mul ((hgx.add (hgy.const_mul I)).div_const 2))
  refine h.congr_deriv ?_
  simp only [Pi.sub_apply, Pi.add_apply]
  ring

/-- **Closedness of the Green's form**: if `Δ₀f = kf` and `Δ₀g = kg` (`Δ₀ = ∂ₓ² + ∂_y²`) then
`∂_y` of the `dx`-coefficient equals `∂ₓ` of the `dy`-coefficient. -/
lemma greenForm_closed (f fx fy fxx fxy fyy g gx gy gxx gxy gyy k : ℂ)
    (hf : fxx + fyy = k * f) (hg : gxx + gyy = k * g) :
    (fxy - I * fyy) / 2 * g + (fx - I * fy) / 2 * gy + fy * ((gx + I * gy) / 2) +
      f * ((gxy + I * gyy) / 2) = greenQx f fx fy fxx fxy g gx gy gxx gxy := by
  simp only [greenQx]
  have hI : I * I = -1 := I_mul_I
  linear_combination (-(I / 2) * g) * hf + (I / 2 * f) * hg +
    ((fxy * g + fx * gy + fy * gx + f * gxy) / 2) * hI

/-- **Path independence for the Green's form `[f, g]`** of two functions with
`Δ₀f = kf`, `Δ₀g = kg` on the slit half-plane (`C²` in the sense of the listed continuous partial
derivatives): for every path as in `slitDom_path_integral`, `∫_γ [f, g]` is the integral along the
vertical ray from `a + bi`. -/
theorem greenForm_slit_path_integral {a b : ℝ} (hb : 0 < b)
    {f fx fy fxx fxy fyy g gx gy gxx gxy gyy k : ℝ → ℝ → ℂ}
    (hcont : ∀ F ∈ [f, fx, fy, fxx, fxy, g, gx, gy, gxx, gxy],
      ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2) (slitDom a b))
    (hdf : ∀ p ∈ slitDom a b, HasDerivAt (fun x ↦ f x p.2) (fx p.1 p.2) p.1 ∧
      HasDerivAt (f p.1) (fy p.1 p.2) p.2 ∧ HasDerivAt (fun x ↦ fx x p.2) (fxx p.1 p.2) p.1 ∧
      HasDerivAt (fx p.1) (fxy p.1 p.2) p.2 ∧ HasDerivAt (fun x ↦ fy x p.2) (fxy p.1 p.2) p.1 ∧
      HasDerivAt (fy p.1) (fyy p.1 p.2) p.2)
    (hdg : ∀ p ∈ slitDom a b, HasDerivAt (fun x ↦ g x p.2) (gx p.1 p.2) p.1 ∧
      HasDerivAt (g p.1) (gy p.1 p.2) p.2 ∧ HasDerivAt (fun x ↦ gx x p.2) (gxx p.1 p.2) p.1 ∧
      HasDerivAt (gx p.1) (gxy p.1 p.2) p.2 ∧ HasDerivAt (fun x ↦ gy x p.2) (gxy p.1 p.2) p.1 ∧
      HasDerivAt (gy p.1) (gyy p.1 p.2) p.2)
    (hlap : ∀ p ∈ slitDom a b, fxx p.1 p.2 + fyy p.1 p.2 = k p.1 p.2 * f p.1 p.2 ∧
      gxx p.1 p.2 + gyy p.1 p.2 = k p.1 p.2 * g p.1 p.2)
    (hsing : ∃ C ρ, 0 < ρ ∧ ∀ x y, (x, y) ∈ slitDom a b → |x - a| < ρ → |y - b| < ρ → y ≠ b →
      ‖greenQ (f x y) (fx x y) (fy x y) (g x y) (gx x y) (gy x y)‖ ≤
        C * |y - b| ^ (-(1 / 2) : ℝ))
    (hint : IntegrableOn (fun s ↦ greenQ (f a s) (fx a s) (fy a s) (g a s) (gx a s) (gy a s))
      (Ioi b))
    (hdecay : ∀ R ε : ℝ, 0 < ε → ∃ Y, ∀ x y, Y ≤ y → |x - a| ≤ R →
      ‖greenP (f x y) (fx x y) (fy x y) (g x y) (gx x y) (gy x y)‖ ≤ ε)
    {γ : ℝ → ℂ} {t₀ t₁ : ℝ} (ht : t₀ < t₁) (hγc : ContinuousOn γ (Ioo t₀ t₁))
    (hγD : ∀ t ∈ Ioo t₀ t₁, ((γ t).re, (γ t).im) ∈ slitDom a b)
    {S : Set ℝ} (hS : S.Countable) (hγd : ∀ t ∈ Ioo t₀ t₁ \ S, DifferentiableAt ℝ γ t)
    (h₀ : Tendsto γ (𝓝[>] t₀) (𝓝 (a + b * I)))
    (h₁ : Tendsto (fun t ↦ (γ t).im) (𝓝[<] t₁) atTop)
    (hR : ∃ R, ∀ t ∈ Ioo t₀ t₁, |(γ t).re - a| ≤ R)
    (hi : IntegrableOn (fun t ↦ ((deriv γ t).re : ℂ) *
      greenP (f (γ t).re (γ t).im) (fx (γ t).re (γ t).im) (fy (γ t).re (γ t).im)
        (g (γ t).re (γ t).im) (gx (γ t).re (γ t).im) (gy (γ t).re (γ t).im) +
      ((deriv γ t).im : ℂ) *
      greenQ (f (γ t).re (γ t).im) (fx (γ t).re (γ t).im) (fy (γ t).re (γ t).im)
        (g (γ t).re (γ t).im) (gx (γ t).re (γ t).im) (gy (γ t).re (γ t).im)) (Ioo t₀ t₁)) :
    ∫ t in Ioo t₀ t₁, (((deriv γ t).re : ℂ) *
      greenP (f (γ t).re (γ t).im) (fx (γ t).re (γ t).im) (fy (γ t).re (γ t).im)
        (g (γ t).re (γ t).im) (gx (γ t).re (γ t).im) (gy (γ t).re (γ t).im) +
      ((deriv γ t).im : ℂ) *
      greenQ (f (γ t).re (γ t).im) (fx (γ t).re (γ t).im) (fy (γ t).re (γ t).im)
        (g (γ t).re (γ t).im) (gx (γ t).re (γ t).im) (gy (γ t).re (γ t).im)) =
      ∫ s in Ioi b, greenQ (f a s) (fx a s) (fy a s) (g a s) (gx a s) (gy a s) := by
  have c := fun F hF ↦ hcont F hF
  have cf := c f (by simp)
  have cfx := c fx (by simp)
  have cfy := c fy (by simp)
  have cfxx := c fxx (by simp)
  have cfxy := c fxy (by simp)
  have cg := c g (by simp)
  have cgx := c gx (by simp)
  have cgy := c gy (by simp)
  have cgxx := c gxx (by simp)
  have cgxy := c gxy (by simp)
  refine slitDom_path_integral (Qx := fun x y ↦ greenQx (f x y) (fx x y) (fy x y) (fxx x y)
    (fxy x y) (g x y) (gx x y) (gy x y) (gxx x y) (gxy x y)) hb ?_ ?_ ?_ ?_ ?_ hsing hint hdecay
    ht hγc hγD hS hγd h₀ h₁ hR hi
  · simp only [greenP]; fun_prop
  · simp only [greenQ]; fun_prop
  · simp only [greenQx]; fun_prop
  · intro p hp
    obtain ⟨_, h2, _, h4, _, h6⟩ := hdf p hp
    obtain ⟨_, k2, _, k4, _, k6⟩ := hdg p hp
    have h := greenP_hasDerivAt (f := f p.1) (fx := fx p.1) (fy := fy p.1) (g := g p.1)
      (gx := gx p.1) (gy := gy p.1) h2 h4 h6 k2 k4 k6
    rw [greenForm_closed _ _ _ (fxx p.1 p.2) _ _ _ _ _ (gxx p.1 p.2) _ _ (k p.1 p.2)
      (hlap p hp).1 (hlap p hp).2] at h
    exact h
  · intro p hp
    obtain ⟨h1, _, h3, _, h5, _⟩ := hdf p hp
    obtain ⟨k1, _, k3, _, k5, _⟩ := hdg p hp
    exact greenQ_hasDerivAt (f := fun x ↦ f x p.2) (fx := fun x ↦ fx x p.2)
      (fy := fun x ↦ fy x p.2) (g := fun x ↦ g x p.2) (gx := fun x ↦ gx x p.2)
      (gy := fun x ↦ gy x p.2) h1 h3 h5 k1 k3 k5

end Green

end QSeries.Analytic
