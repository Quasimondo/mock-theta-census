module

public import MockTheta.N65DP199
public import QSeries.Analytic.LeftLimitPrimitive
import Mathlib.Tactic

/-!
# v192 Lemma P199 (a) for every Hankel contour, and Lemma P199 whole

`(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)` for every contour `H` from `−∞` to `−∞` once
around `0` in the positive sense, in the slit plane, with absolutely convergent integral
(`n69_e_p199_a_hankel`): `H` is a path `z : ℝ → ℂ`, continuous, differentiable off a countable
set, in `ℂ ∖ (−∞, 0]`, with `Re z(s) → −∞` as `s → ±∞`, below the axis near `s = −∞` and above
it near `s = +∞`; no condition on `Im z(s)` at the ends (it may tend to `0` or to `±∞`).

Proof: `F` a primitive of the integrand on the slit plane (`MockTheta.N65.n65d_g_prim`). On
`S± = {±Im τ > 0, Re τ ≤ −1}` the integrand is `e^{n·Re τ}‖τ‖^{j−1/2}` up to factors `e^{±‖A‖}`,
so `F` has limits `L±` at the left ends with `‖F(τ) − L±‖ ≤ K·e^{n·Re τ}‖τ‖^{j−1/2} ≤
K′‖g(τ)‖` there (`QSeries.Analytic.exists_left_limit_of_deriv_bound`). Along the path,
`F(z(s))` converges (absolute convergence); if the limit were not `L±`, then `‖g(z(s))‖` would be
bounded below at the end, so `z′` would be integrable there and `z(s)` would converge,
contradicting `Re z(s) → −∞`. So the integral is `L₊ − L₋`, which is the integral over the
three-piece contour of `MockTheta.N60.n60d_p199_a`.
-/

@[expose] public section

open Complex Real Set Filter Topology MeasureTheory QSeries.Analytic MockTheta.N60
open MockTheta.V210 MockTheta.N65
open scoped Interval

noncomputable section

namespace MockTheta.N69

/-- The integrand is continuous on the slit plane. -/
lemma n69_e_g_contOn (A : ℂ) (n : ℝ) (j : ℕ) : ContinuousOn (n60d_g A n j) slitPlane := by
  intro τ hτ
  have h0 := slitPlane_ne_zero hτ
  refine ContinuousAt.continuousWithinAt ?_
  unfold n60d_g
  refine ContinuousAt.mul ?_ (continuousAt_cpow_const hτ)
  exact Complex.continuous_exp.continuousAt.comp
    ((continuousAt_const.div continuousAt_id h0).add (by fun_prop))

lemma n69_e_re_div_le (A : ℂ) {τ : ℂ} (hτ : τ.re ≤ -1) : |(A / τ).re| ≤ ‖A‖ := by
  have h1 : 1 ≤ ‖τ‖ := by
    have := Complex.abs_re_le_norm τ
    rw [abs_of_neg (by linarith)] at this; linarith
  calc |(A / τ).re| ≤ ‖A / τ‖ := Complex.abs_re_le_norm _
    _ = ‖A‖ / ‖τ‖ := norm_div _ _
    _ ≤ ‖A‖ := div_le_self (norm_nonneg _) h1

lemma n69_e_ne_zero {τ : ℂ} (hτ : τ.re ≤ -1) : τ ≠ 0 := fun h ↦ by
  rw [h, zero_re] at hτ; linarith

/-- `‖g(τ)‖ ≤ e^{‖A‖}e^{n·Re τ}‖τ‖^{j−1/2}` for `Re τ ≤ −1`. -/
lemma n69_e_g_le (A : ℂ) (n : ℝ) (j : ℕ) {τ : ℂ} (hτ : τ.re ≤ -1) :
    ‖n60d_g A n j τ‖ ≤ Real.exp ‖A‖ * Real.exp (n * τ.re) * ‖τ‖ ^ ((j : ℝ) - 1 / 2) := by
  rw [n60d_norm_g A n j (n69_e_ne_zero hτ), Real.exp_add]
  gcongr
  exact (le_abs_self _).trans (n69_e_re_div_le A hτ)

/-- `e^{n·Re τ}‖τ‖^{j−1/2} ≤ e^{‖A‖}‖g(τ)‖` for `Re τ ≤ −1`. -/
lemma n69_e_le_g (A : ℂ) (n : ℝ) (j : ℕ) {τ : ℂ} (hτ : τ.re ≤ -1) :
    Real.exp (n * τ.re) * ‖τ‖ ^ ((j : ℝ) - 1 / 2) ≤ Real.exp ‖A‖ * ‖n60d_g A n j τ‖ := by
  rw [n60d_norm_g A n j (n69_e_ne_zero hτ), Real.exp_add, ← mul_assoc, ← mul_assoc,
    ← Real.exp_add]
  have : 0 ≤ ‖A‖ + (A / τ).re := by
    have := n69_e_re_div_le A hτ; rw [abs_le] at this; linarith
  have h1 : 1 ≤ Real.exp (‖A‖ + (A / τ).re) := Real.one_le_exp this
  have h2 : 0 ≤ Real.exp (n * τ.re) * ‖τ‖ ^ ((j : ℝ) - 1 / 2) := by positivity
  nlinarith

/-- The quarter planes `S₊ = {Im τ > 0, Re τ ≤ −1}`, `S₋ = {Im τ < 0, Re τ ≤ −1}`. -/
def n69_e_S (up : Bool) : Set ℂ :=
  (if up then {c : ℂ | 0 < c.im} else {c : ℂ | c.im < 0}) ∩ {c : ℂ | c.re ≤ -1}

lemma n69_e_S_convex (up : Bool) : Convex ℝ (n69_e_S up) := by
  cases up
  · exact (convex_halfSpace_im_lt (r := 0)).inter (convex_halfSpace_re_le (r := -1))
  · exact (convex_halfSpace_im_gt (r := 0)).inter (convex_halfSpace_re_le (r := -1))

lemma n69_e_S_re {up : Bool} {w : ℂ} (hw : w ∈ n69_e_S up) : w.re ≤ -1 := hw.2

lemma n69_e_S_im {up : Bool} {w : ℂ} (hw : w ∈ n69_e_S up) : w.im ≠ 0 := by
  cases up
  · exact (hw.1 : w.im < 0).ne
  · exact (hw.1 : 0 < w.im).ne'

lemma n69_e_S_slit {up : Bool} {w : ℂ} (hw : w ∈ n69_e_S up) : w ∈ slitPlane :=
  mem_slitPlane_iff.2 (Or.inr (n69_e_S_im hw))

lemma n69_e_S_shift {up : Bool} {w : ℂ} (hw : w ∈ n69_e_S up) {u : ℝ} (hu : 0 ≤ u) :
    w - u ∈ n69_e_S up := by
  refine ⟨?_, ?_⟩
  · have h := hw.1
    cases up <;> simpa using h
  · have h : w.re ≤ -1 := hw.2
    change (w - u).re ≤ -1
    simp only [sub_re, ofReal_re]; linarith

/-- The limits of a primitive at the left ends of `S±`. -/
lemma n69_e_left_limit (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ slitPlane, HasDerivAt F (n60d_g A n j z) z) (up : Bool) :
    ∃ L : ℂ, ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      (∀ w ∈ n69_e_S up, Tendsto (fun X : ℝ ↦ F (w - X)) atTop (𝓝 L)) ∧
      ∀ w ∈ n69_e_S up, ‖F w - L‖ ≤ K₁ * Real.exp (n * w.re) * ‖w‖ ^ ((j : ℝ) - 1 / 2) :=
  exists_left_limit_of_deriv_bound (n69_e_S_convex up) (fun _ hw _ hu ↦ n69_e_S_shift hw hu)
    (fun _ hw ↦ n69_e_S_re hw) (fun _ hw ↦ hF _ (n69_e_S_slit hw))
    ((n69_e_g_contOn A n j).mono fun _ hw ↦ n69_e_S_slit hw) hn (Real.exp_pos _).le
    (fun _ hw ↦ n69_e_g_le A n j (n69_e_S_re hw))

/-- At an end of the path inside `S`, `F(z(s))` tends to the limit `L` of `F` at the left end
of `S`. -/
lemma n69_e_end (A : ℂ) (n : ℝ) (j : ℕ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ slitPlane, HasDerivAt F (n60d_g A n j z) z) {z z' : ℝ → ℂ} (hzc : Continuous z)
    {C : Set ℝ} (hC : C.Countable) (hz : ∀ s ∉ C, HasDerivAt z (z' s) s)
    (hzs : ∀ s, z s ∈ slitPlane) (htop : Tendsto (fun s ↦ (z s).re) atTop atBot) {a : ℝ}
    (hi : IntegrableOn (fun s ↦ n60d_g A n j (z s) * z' s) (Ioi a)) {S : Set ℂ}
    (hS1 : ∀ w ∈ S, w.re ≤ -1) (hev : ∀ᶠ s in atTop, z s ∈ S) {L : ℂ} {K₁ : ℝ}
    (hb : ∀ w ∈ S, ‖F w - L‖ ≤ K₁ * Real.exp (n * w.re) * ‖w‖ ^ ((j : ℝ) - 1 / 2)) :
    Tendsto (fun s ↦ F (z s)) atTop (𝓝 L) := by
  set M : ℂ := F (z a) + ∫ s in Ioi a, n60d_g A n j (z s) * z' s
  have hM : Tendsto (fun s ↦ F (z s)) atTop (𝓝 M) := by
    refine (tendsto_const_nhds.add (intervalIntegral_tendsto_integral_Ioi a hi tendsto_id)).congr'
      ?_
    filter_upwards [eventually_ge_atTop a] with s hs
    rw [id, integral_slit_eq_prim_sub_of_countable hF hzc.continuousOn hC
      (fun x hx ↦ hz x hx.2) (fun x _ ↦ hzs x)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hs).2 (hi.mono_set Ioc_subset_Ioi_self))]
    ring
  by_contra hML
  have hne : M ≠ L := fun h ↦ hML (h ▸ hM)
  set δ : ℝ := ‖M - L‖
  have hδ : 0 < δ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  set c : ℝ := 2 * K₁ * Real.exp ‖A‖ / δ
  have hev2 : ∀ᶠ s in atTop, ‖z' s‖ ≤ c * ‖n60d_g A n j (z s) * z' s‖ := by
    filter_upwards [hev, hM.eventually (Metric.ball_mem_nhds M (half_pos hδ))] with s hs hs2
    rw [dist_eq_norm] at hs2
    have h1 : δ / 2 ≤ ‖F (z s) - L‖ := by
      have := norm_sub_le_norm_sub_add_norm_sub M (F (z s)) L
      have h' : ‖M - F (z s)‖ = ‖F (z s) - M‖ := norm_sub_rev _ _
      simp only [δ]; linarith
    have hX : 0 ≤ Real.exp (n * (z s).re) * ‖z s‖ ^ ((j : ℝ) - 1 / 2) := by positivity
    have h2 : ‖F (z s) - L‖ ≤ K₁ * (Real.exp (n * (z s).re) * ‖z s‖ ^ ((j : ℝ) - 1 / 2)) := by
      rw [← mul_assoc]; exact hb _ hs
    have hK : 0 < K₁ := by
      by_contra hK; rw [not_lt] at hK
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hK hX]
    have h4 : δ / 2 ≤ K₁ * (Real.exp ‖A‖ * ‖n60d_g A n j (z s)‖) :=
      (h1.trans h2).trans (mul_le_mul_of_nonneg_left (n69_e_le_g A n j (hS1 _ hs)) hK.le)
    rw [norm_mul]
    simp only [c]
    rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
    nlinarith [norm_nonneg (z' s)]
  obtain ⟨b, hb2⟩ := eventually_atTop.1 hev2
  set b' := max a b
  have hmeas : AEStronglyMeasurable z' (volume.restrict (Ioi b')) := by
    refine ((measurable_deriv z).aestronglyMeasurable.congr ?_).restrict
    filter_upwards [hC.ae_notMem volume] with s hs
    exact (hz s hs).deriv
  have hint : IntegrableOn z' (Ioi b') := by
    refine Integrable.mono' ((hi.mono_set (Ioi_subset_Ioi (le_max_left a b))).norm.const_mul c)
      hmeas ?_
    exact (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun s hs ↦
      hb2 s ((le_max_right a b).trans (le_of_lt hs)))
  have hconv := exists_tendsto_of_integrableOn_deriv hzc hC hz hint
  exact not_tendsto_nhds_of_tendsto_atBot htop _ ((Complex.continuous_re.tendsto _).comp hconv)

/-- `F(x ± i) → L±` as `x → −∞`. -/
lemma n69_e_ray_lim {F : ℂ → ℂ} {up : Bool} {L : ℂ}
    (hlim : ∀ w ∈ n69_e_S up, Tendsto (fun X : ℝ ↦ F (w - X)) atTop (𝓝 L)) (y : ℝ)
    (hy : (-1 + y * I) ∈ n69_e_S up) :
    Tendsto (fun x : ℝ ↦ F (x + y * I)) atBot (𝓝 L) := by
  have ht : Tendsto (fun x : ℝ ↦ -1 - x) atBot atTop := by
    exact (tendsto_atTop_add_const_left atBot (-1 : ℝ) tendsto_neg_atBot_atTop).congr
      fun x ↦ by ring
  have h := (hlim _ hy).comp ht
  refine h.congr fun x ↦ ?_
  simp only [Function.comp_apply]
  congr 1; push_cast; ring

/-- `∫_{−∞}^{1} g(x + w) dx = F(1 + w) − L` on the rays `w = ±i`. -/
lemma n69_e_ray_int (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {F : ℂ → ℂ}
    (hF : ∀ z ∈ slitPlane, HasDerivAt F (n60d_g A n j z) z) {up : Bool} {L : ℂ}
    (hlim : ∀ w ∈ n69_e_S up, Tendsto (fun X : ℝ ↦ F (w - X)) atTop (𝓝 L)) (y : ℝ)
    (hy : (-1 + y * I) ∈ n69_e_S up) :
    ∫ x in Iic (1 : ℝ), n60d_g A n j (x + y * I) = F (1 + y * I) - L := by
  have hy0 : y ≠ 0 := by
    have := n69_e_S_im hy; simpa using this
  have hwi : ((y : ℂ) * I).im ≠ 0 := by simpa using hy0
  have h := integral_Iic_of_hasDerivAt_of_tendsto' (f := fun x : ℝ ↦ F (x + y * I))
    (a := 1) (fun x _ ↦ ?_) (n65d_ray_int A hn j hwi 1) (n69_e_ray_lim hlim y hy)
  · simpa using h
  · have hd : HasDerivAt (fun x : ℝ ↦ (x : ℂ) + y * I) 1 x := by
      simpa using (hasDerivAt_id (x : ℂ)).comp_ofReal.add_const ((y : ℂ) * I)
    have h2 := (hF ((x : ℂ) + y * I) (mem_slitPlane_iff.2 (Or.inr (by simpa using hy0)))).comp x hd
    rwa [mul_one] at h2

/-- **Lemma P199 (a) for every Hankel contour.** Let `z : ℝ → ℂ` be continuous, differentiable
off a countable set with derivative `z′`, in the slit plane `ℂ ∖ (−∞, 0]`, with `Re z(s) → −∞`
as `s → ±∞`, `Im z(s) < 0` near `s = −∞` and `Im z(s) > 0` near `s = +∞`, and with
`e^{A/z+nz}z^{j−1/2}z′` integrable on `ℝ`. Then
`(1/2πi)∫_ℝ e^{A/z(s)+nz(s)}z(s)^{j−1/2}z′(s)ds = 𝔅^{½}_j(A, n)`. -/
theorem n69_e_p199_a_hankel (A : ℂ) {n : ℝ} (hn : 0 < n) (j : ℕ) {z z' : ℝ → ℂ}
    (hzc : Continuous z) {C : Set ℝ} (hC : C.Countable) (hz : ∀ s ∉ C, HasDerivAt z (z' s) s)
    (hzs : ∀ s, z s ∈ slitPlane) (hbot : Tendsto (fun s ↦ (z s).re) atBot atBot)
    (htop : Tendsto (fun s ↦ (z s).re) atTop atBot) (hlo : ∀ᶠ s in atBot, (z s).im < 0)
    (hhi : ∀ᶠ s in atTop, 0 < (z s).im)
    (hi : Integrable (fun s ↦ n60d_g A n j (z s) * z' s)) :
    (2 * π * I)⁻¹ * ∫ s, n60d_g A n j (z s) * z' s = n60d_B A n j := by
  obtain ⟨F, hF⟩ := n65d_g_prim A n j
  obtain ⟨Lp, Kp, -, hlimp, hbp⟩ := n69_e_left_limit A hn j hF true
  obtain ⟨Lm, Km, -, hlimm, hbm⟩ := n69_e_left_limit A hn j hF false
  -- the three-piece contour
  have hup : (-1 + ((1 : ℝ) : ℂ) * I) ∈ n69_e_S true := ⟨by simp, by simp⟩
  have hlow : (-1 + ((-1 : ℝ) : ℂ) * I) ∈ n69_e_S false := ⟨by simp, by simp⟩
  have hru := n69_e_ray_int A hn j hF hlimp 1 hup
  have hrl := n69_e_ray_int A hn j hF hlimm (-1) hlow
  have hvert : ∫ y in (-1 : ℝ)..1, n60d_g A n j ((1 : ℝ) + y * I) * I =
      F (1 + ((1 : ℝ) : ℂ) * I) - F (1 + ((-1 : ℝ) : ℂ) * I) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun y : ℝ ↦ F (1 + y * I)) (fun y _ ↦ ?_)
      (((n60d_continuous_g_vert A n j one_pos).mul continuous_const).intervalIntegrable _ _)
    have hd : HasDerivAt (fun y : ℝ ↦ (1 : ℂ) + y * I) I y := by
      simpa using ((hasDerivAt_id (y : ℂ)).mul_const I).comp_ofReal.const_add (1 : ℂ)
    exact (hF ((1 : ℂ) + y * I) (Or.inl (by simp))).comp y hd
  have hH : n60d_H A n j 1 1 1 = Lp - Lm := by
    rw [n60d_H]
    have e1 : ∫ x in Iic (1 : ℝ), n60d_g A n j (x - ((1 : ℝ) : ℂ) * I) =
        ∫ x in Iic (1 : ℝ), n60d_g A n j (x + ((-1 : ℝ) : ℂ) * I) := by
      congr 1; funext x; congr 1; push_cast; ring
    rw [e1, hru, hrl, hvert]
    ring
  -- the path
  have hseg : ∀ a b : ℝ, ∫ s in a..b, n60d_g A n j (z s) * z' s = F (z b) - F (z a) :=
    fun a b ↦ integral_slit_eq_prim_sub_of_countable hF hzc.continuousOn hC
      (fun x hx ↦ hz x hx.2) (fun x _ ↦ hzs x) (hi.intervalIntegrable)
  have hevp : ∀ᶠ s in atTop, z s ∈ n69_e_S true := by
    filter_upwards [hhi, htop.eventually (eventually_le_atBot (-1))] with s h1 h2
    exact ⟨h1, h2⟩
  have hT := n69_e_end A n j hF hzc hC hz hzs htop (a := 0) hi.integrableOn
    (fun _ hw ↦ n69_e_S_re hw) hevp hbp
  -- the lower end, by `s ↦ −s`
  have hzc' : Continuous fun s ↦ z (-s) := hzc.comp continuous_neg
  have hC' : (Neg.neg '' C).Countable := hC.image _
  have hz' : ∀ s ∉ Neg.neg '' C, HasDerivAt (fun s ↦ z (-s)) (-z' (-s)) s := by
    intro s hs
    have hs' : -s ∉ C := fun h ↦ hs ⟨-s, h, neg_neg s⟩
    have := HasDerivAt.scomp (g₁ := z) (h := fun x : ℝ ↦ -x) s (hz (-s) hs') (hasDerivAt_neg s)
    simpa [Function.comp_def] using this
  have hevm : ∀ᶠ s in atTop, z (-s) ∈ n69_e_S false := by
    have h1 := tendsto_neg_atTop_atBot.eventually hlo
    have h2 := tendsto_neg_atTop_atBot.eventually (hbot.eventually (eventually_le_atBot (-1)))
    filter_upwards [h1, h2] with s h1 h2
    exact ⟨h1, h2⟩
  have hi' : IntegrableOn (fun s ↦ n60d_g A n j (z (-s)) * -z' (-s)) (Ioi 0) := by
    have := (hi.comp_neg).neg
    refine Integrable.integrableOn ?_
    simpa using this
  have hB := n69_e_end A n j hF hzc' hC' hz' (fun s ↦ hzs (-s))
    (hbot.comp tendsto_neg_atTop_atBot) hi' (fun _ hw ↦ n69_e_S_re hw) hevm hbm
  have hB' : Tendsto (fun s ↦ F (z s)) atBot (𝓝 Lm) := by
    have := hB.comp tendsto_neg_atBot_atTop
    simpa [Function.comp_def] using this
  have hI := intervalIntegral_tendsto_integral hi tendsto_neg_atTop_atBot tendsto_id
  have hI2 : Tendsto (fun s : ℝ ↦ ∫ x in -s..id s, n60d_g A n j (z x) * z' x) atTop
      (𝓝 (Lp - Lm)) := by
    refine (hT.sub (hB'.comp tendsto_neg_atTop_atBot)).congr fun s ↦ ?_
    simp [hseg]
  rw [tendsto_nhds_unique hI hI2, ← hH]
  exact n60d_p199_a A hn one_pos one_pos one_pos j

/-- **Lemma P199** of v192. (a) For `A ∈ ℂ`, `n > 0`, `j ≥ 0` and every contour `H` from `−∞` to
`−∞` once around `0` in the positive sense, in the slit plane, with absolutely convergent
integral: `(1/2πi)∫_H e^{A/τ+nτ}τ^{j−1/2}dτ = 𝔅^{½}_j(A, n)`. (b) `t_n/(2π)·∫_0^λ
e^{A₁/τ+nτ}τ^{j−1/2}dσ` at `τ = t_n(1 + iσ)` is `𝔅^{½}_j(A₁, n) + O(e^{0.7422√(Vn)})`.
(c) `𝔅^{½}_0(A, n) = cosh(2√(An))/√(πn)`; for `A ≠ 0`, `𝔅^{½}_j − (A/n)^{(2j+1)/4}I_{j+1/2}(2√(An))
= (2/π)(−1)^j(A/n)^{(2j+1)/4}K_{j+1/2}(2√(An))`, and this is `O(e^{−√(Vn)})` at `A = A₁`.

Scope: in (a) the contour is a path `z : ℝ → ℂ`, continuous, differentiable off a countable set,
in `ℂ ∖ (−∞, 0]`, with `Re z → −∞` at both ends, below the axis near `−∞` and above it near
`+∞` (the positive sense), and the integral over `ℝ` absolutely convergent; `n > 0` real (the
text has `n ≥ 1`). (b), (c) are as in `N65.n65d_lemmaP199`: `I_ν` is the series of DLMF 10.25.2,
`K_ν = (π/2)(I_{−ν} − I_ν)/sin(νπ)`, the relation needs `A ≠ 0`, the bound is uniform in real
`n ≥ 1`, and in (b) `n ∈ ℕ` with the segment parametrised by `σ ∈ [0, λ]`.
[formalises: v192 Lemma P199] -/
theorem n69_e_lemmaP199 :
    (∀ (A : ℂ) {n : ℝ}, 0 < n → ∀ (j : ℕ) {z z' : ℝ → ℂ}, Continuous z → ∀ {C : Set ℝ},
      C.Countable → (∀ s ∉ C, HasDerivAt z (z' s) s) → (∀ s, z s ∈ slitPlane) →
      Tendsto (fun s ↦ (z s).re) atBot atBot → Tendsto (fun s ↦ (z s).re) atTop atBot →
      (∀ᶠ s in atBot, (z s).im < 0) → (∀ᶠ s in atTop, 0 < (z s).im) →
      Integrable (fun s ↦ n60d_g A n j (z s) * z' s) →
      (2 * π * I)⁻¹ * ∫ s, n60d_g A n j (z s) * z' s = n60d_B A n j) ∧
    (∀ j : ℕ, ∃ C N : ℝ, ∀ n : ℕ, N ≤ n →
      ‖((tn Vcl n / (2 * π) : ℝ) : ℂ) *
          (∫ σ in (0 : ℝ)..lamB, n60d_g AV n j ((tn Vcl n : ℂ) * (1 + σ * I))) -
        n60d_B AV n j‖ ≤ C * Real.exp (0.7422 * √(Vcl * n))) ∧
    (∀ (A : ℂ) {n : ℝ}, 0 < n →
      n60d_B A n 0 = Complex.cosh (2 * (A * n) ^ (1 / 2 : ℂ)) / ((√(π * n) : ℝ) : ℂ)) ∧
    (∀ {A : ℂ}, A ≠ 0 → ∀ {n : ℝ}, 0 < n → ∀ j : ℕ,
      n60d_B A n j - (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
          n65d_besselI ((j : ℂ) + 1 / 2) (2 * (A * n) ^ (1 / 2 : ℂ)) =
        2 / π * (-1) ^ j * (A / n) ^ ((2 * j + 1) / 4 : ℂ) *
          n65d_besselK ((j : ℂ) + 1 / 2) (2 * (A * n) ^ (1 / 2 : ℂ))) ∧
    (∀ j : ℕ, ∃ C : ℝ, ∀ n : ℝ, 1 ≤ n →
      ‖2 / π * (-1) ^ j * (AV / n) ^ ((2 * j + 1) / 4 : ℂ) *
          n65d_besselK ((j : ℂ) + 1 / 2) (2 * (AV * n) ^ (1 / 2 : ℂ))‖ ≤
        C * Real.exp (-√(Vcl * n))) :=
  ⟨fun A _ hn j _ _ hzc _ hC hz hzs hbot htop hlo hhi hi ↦
      n69_e_p199_a_hankel A hn j hzc hC hz hzs hbot htop hlo hhi hi,
    n65d_lemmaP199.2.1, n65d_lemmaP199.2.2.1, n65d_lemmaP199.2.2.2.1, n65d_lemmaP199.2.2.2.2⟩

end MockTheta.N69
