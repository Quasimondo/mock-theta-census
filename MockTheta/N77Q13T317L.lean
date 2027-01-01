module

public import MockTheta.N77Q13T317C
import Mathlib.Tactic

/-!
# v280 Theorem 317 (2) with the literal state integral off the real axis

On the overlap `C_R(θ₋) ∩ C_R(θ₊)` (`−180° < θ_± < 0°`) the point `x = it/2π` lies in the cut
plane, where `I(u)` is `n33_FI x u` (Proposition E of v30: `n21_I` above the axis, its
continuation elsewhere). The function `D` of `n77_q13_JumpC` agrees there with
`iPe^{−πia}I(a/b)` (identity theorem on the convex overlap).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat

noncomputable section

namespace MockTheta.N77

open MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N62

/-- `iPe^{−πia}I(a/b)` at `x = it/2π`, with the cut-plane `I(u)`. -/
def n77_q13_tgtI (a : ℝ) (t : ℂ) : ℂ :=
  I * n33_P (I * t / (2 * π)) * cexp (-(π * I * a)) *
    n33_FI (I * t / (2 * π)) ((a : ℂ) / z9_b (I * t / (2 * π)))

lemma n77_q13_disc_ball {R : ℝ} (hR : 0 < R) :
    borelDisc R = ball ((R / 2 : ℝ) : ℂ) (R / 2) := by
  ext z
  rw [mem_borelDisc_iff, mem_ball, dist_eq_norm]
  rcases eq_or_ne z 0 with rfl | hz
  · simp only [inv_zero, zero_re, zero_sub, norm_neg, Complex.norm_real]
    rw [Real.norm_of_nonneg (by linarith)]
    constructor <;> intro h
    · have : 0 < 1 / R := by positivity
      linarith
    · linarith
  have hn : 0 < normSq z := normSq_pos.2 hz
  rw [inv_re, lt_div_iff₀ hn, ← sq_lt_sq₀ (norm_nonneg _) (by linarith), ← normSq_eq_norm_sq,
    normSq_apply, normSq_apply] at *
  simp only [sub_re, sub_im, ofReal_re, ofReal_im, sub_zero]
  have e : R * (1 / R) = 1 := by field_simp
  constructor <;> intro h
  · have := mul_lt_mul_of_pos_left h hR
    nlinarith
  · have h2 : z.re * z.re + z.im * z.im < R * z.re := by nlinarith
    have := mul_lt_mul_of_pos_left h2 (one_div_pos.2 hR)
    nlinarith

lemma n77_q13_ovl_open {R θm θp : ℝ} (hR : 0 < R) : IsOpen (n77_q13_ovl R θm θp) :=
  ((isOpen_borelDisc hR).preimage (continuous_const.mul continuous_id)).inter
    ((isOpen_borelDisc hR).preimage (continuous_const.mul continuous_id))

lemma n77_q13_ovl_convex {R θm θp : ℝ} (hR : 0 < R) : Convex ℝ (n77_q13_ovl R θm θp) := by
  have h : ∀ θ : ℝ, Convex ℝ {t : ℂ | cexp (-(θ * I)) * t ∈ borelDisc R} := fun θ ↦ by
    rw [n77_q13_disc_ball hR]
    exact (convex_ball _ _).linear_preimage (LinearMap.mulLeft ℝ (cexp (-(θ * I))))
  exact (h θm).inter (h θp)

lemma n77_q13_slit {R θ : ℝ} (hR : 0 < R) (hs : Real.sin θ ≤ 0) {t : ℂ}
    (ht : cexp (-(θ * I)) * t ∈ borelDisc R) : I * t / (2 * π) ∈ slitPlane := by
  have hpi := Real.pi_pos
  rw [n77_q13_disc_ball hR, mem_ball, dist_eq_norm] at ht
  have hre : 0 < (cexp (-(θ * I)) * t).re := by
    have := (abs_re_le_norm _).trans_lt ht
    rw [sub_re, ofReal_re] at this
    have := (abs_lt.1 this).1
    linarith
  set x := I * t / (2 * π)
  have htx : t = n62_s_t x := by
    have hp : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
    simp only [x, n62_s_t]; field_simp; rw [I_sq]; ring
  rw [mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have hx : x = (x.re : ℂ) := Complex.ext (by simp) (by simp [h2])
  rw [htx, n62_s_t, hx, show -(θ * I) = ((-θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin] at hre
  simp only [mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re, I_im, neg_re,
    neg_im, re_ofNat, im_ofNat] at hre
  rw [Real.sin_neg] at hre
  nlinarith [mul_nonneg (neg_nonneg.2 h1) (neg_nonneg.2 hs)]

lemma n77_q13_real_mem {R θ x : ℝ} (hR : 0 < R) (hs : Real.sin θ < 0) (hx : 0 < x)
    (hxs : x < -R * Real.sin θ / (2 * π)) : cexp (-(θ * I)) * n62_s_t x ∈ borelDisc R := by
  have hpi := Real.pi_pos
  rw [mem_borelDisc_iff, mul_inv, ← Complex.exp_neg, neg_neg, ← div_eq_mul_inv,
    n77_m9_re_ray hx, lt_div_iff₀ (by positivity)]
  rw [lt_div_iff₀ (by positivity)] at hxs
  have e : 1 / R * R = 1 := by field_simp
  have := mul_lt_mul_of_pos_left hxs (one_div_pos.2 hR)
  nlinarith

lemma n77_q13_tgtI_diff {a R θm θp : ℝ} (hR : 0 < R) (hs : Real.sin θm ≤ 0) :
    DifferentiableOn ℂ (n77_q13_tgtI a) (n77_q13_ovl R θm θp) := by
  intro t ht
  have hx : I * t / (2 * π) ∈ slitPlane := by exact n77_q13_slit hR hs ht.1
  have hL : DifferentiableAt ℂ (fun t : ℂ ↦ I * t / (2 * π)) t := by fun_prop
  have hb : DifferentiableAt ℂ (fun t : ℂ ↦ z9_b (I * t / (2 * π))) t :=
    (n33_differentiableAt_b hx).comp t hL
  have hb0 : z9_b (I * t / (2 * π)) ≠ 0 := by exact MockTheta.Z7.z7_sqrt_ne (slitPlane_ne_zero hx)
  have hu : DifferentiableAt ℂ (fun t : ℂ ↦ ((a : ℂ) / z9_b (I * t / (2 * π)))) t :=
    (differentiableAt_const _).div hb hb0
  have hF : DifferentiableAt ℂ (fun p : ℂ × ℂ ↦ n33_FI p.1 p.2)
      (I * t / (2 * π), (a : ℂ) / z9_b (I * t / (2 * π))) :=
    n33_holo.1.differentiableAt
      ((isOpen_slitPlane.prod isOpen_univ).mem_nhds ⟨hx, mem_univ _⟩)
  have hFc : DifferentiableAt ℂ ((fun p : ℂ × ℂ ↦ n33_FI p.1 p.2) ∘
      fun s : ℂ ↦ (I * s / (2 * π), (a : ℂ) / z9_b (I * s / (2 * π)))) t :=
    hF.comp t (hL.prodMk hu)
  have hP : DifferentiableAt ℂ (n33_P ∘ fun s : ℂ ↦ I * s / (2 * π)) t :=
    (n33_differentiableAt_P hx).comp t hL
  refine ((((hP.const_mul I).mul_const (cexp (-(π * I * a)))).mul hFc).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_)).differentiableWithinAt
  simp only [n77_q13_tgtI, Function.comp, Pi.mul_apply]

/-- **`D = iPe^{−πia}I(a/b)` on the overlap** (identity theorem). -/
theorem n77_q13_D_eq {a R θm θp : ℝ} (hR : 0 < R) (hm : Real.sin θm < 0)
    (hp : Real.sin θp < 0) {D : ℂ → ℂ} (hD : DifferentiableOn ℂ D (n77_q13_ovl R θm θp))
    (hr : ∀ x : ℝ, 0 < x → n62_s_t x ∈ n77_q13_ovl R θm θp →
      D (n62_s_t x) = I * n33_P x * cexp (-(π * I * a)) * n29_FI (π / 18) x ((a : ℂ) / z9_b x)) :
    EqOn D (n77_q13_tgtI a) (n77_q13_ovl R θm θp) := by
  have hpi := Real.pi_pos
  have hU := n77_q13_ovl_open (θm := θm) (θp := θp) hR
  set X := min (-R * Real.sin θm / (2 * π)) (-R * Real.sin θp / (2 * π))
  have hX : 0 < X := lt_min (by
    have : 0 < -R * Real.sin θm := by nlinarith
    positivity) (by
    have : 0 < -R * Real.sin θp := by nlinarith
    positivity)
  have mem : ∀ x : ℝ, 0 < x → x < X → n62_s_t x ∈ n77_q13_ovl R θm θp := fun x h1 h2 ↦
    ⟨n77_q13_real_mem hR hm h1 (h2.trans_le (min_le_left _ _)),
      n77_q13_real_mem hR hp h1 (h2.trans_le (min_le_right _ _))⟩
  have agree : ∀ x : ℝ, 0 < x → x < X → D (n62_s_t x) = n77_q13_tgtI a (n62_s_t x) := by
    intro x h1 h2
    rw [hr x h1 (mem x h1 h2), n77_q13_tgtI, n77_q10_it_t]
    have hx : (x : ℂ) ∈ slitPlane := by rw [mem_slitPlane_iff]; left; simpa using h1
    have harg := n33_arg_b_real (x := (x : ℂ)) (by simpa using h1) (by simp)
    rw [(n33_eq hx (δ := π / 18) (by positivity) (by rw [harg, abs_zero]; linarith) _).1]
  have h0 := mem (X / 2) (by positivity) (by linarith)
  refine (hD.analyticOnNhd hU).eqOn_of_preconnected_of_frequently_eq
    ((n77_q13_tgtI_diff hR hm.le).analyticOnNhd hU) (n77_q13_ovl_convex hR).isPreconnected h0 ?_
  rw [Filter.frequently_iff]
  intro V hV
  obtain ⟨ε, hε, hεV⟩ := Metric.mem_nhdsWithin_iff.1 hV
  set δ := min (ε / (4 * π)) (X / 4)
  have hδ0 : 0 < δ := lt_min (by positivity) (by positivity)
  have hδ1 : δ ≤ ε / (4 * π) := min_le_left _ _
  have hδ2 : δ ≤ X / 4 := min_le_right _ _
  obtain ⟨y, hy⟩ : ∃ y : ℝ, y = X / 2 + δ := ⟨_, rfl⟩
  refine ⟨n62_s_t y, hεV ⟨?_, ?_⟩, agree y (by rw [hy]; linarith) (by rw [hy]; linarith)⟩
  · rw [mem_ball, dist_eq_norm, n62_s_t, n62_s_t, show -2 * (π : ℂ) * I * (y : ℂ) -
      -2 * π * I * ((X / 2 : ℝ) : ℂ) = ((-2 * π * δ : ℝ) : ℂ) * I by rw [hy]; push_cast; ring,
      norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by nlinarith)]
    rw [le_div_iff₀ (by positivity)] at hδ1
    nlinarith
  · simp only [mem_compl_iff, mem_singleton_iff]
    intro h
    unfold n62_s_t at h
    have hc : (-2 * π * I : ℂ) ≠ 0 := by
      simp [hpi.ne', I_ne_zero]
    have := Complex.ofReal_injective (mul_left_cancel₀ hc h)
    linarith

/-- The jump on the overlap with the literal `iPe^{−πia}I(a/b)` (`I` on the cut plane). -/
def n77_q13_JumpL (a θm θp : ℝ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ∀ Bm Bp : ℂ → ℂ,
    DifferentiableOn ℂ Bm {ξ : ℂ | cexp (-(θm * I)) * ξ ∈ borelStrip ρ} →
    DifferentiableOn ℂ Bp {ξ : ℂ | cexp (-(θp * I)) * ξ ∈ borelStrip ρ} →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (Bm ξ)) →
    (∀ ξ ∈ ball (0 : ℂ) ρ, HasSum (fun k ↦ n77_m9_c k (cexp (2 * π * I * a)) * ξ ^ k /
      (k ! : ℂ)) (Bp ξ)) →
    ∀ t ∈ n77_q13_ovl R θm θp, borelSum θm Bm t - borelSum θp Bp t = n77_q13_tgtI a t

lemma n77_q13_JumpL_of {a θm θp : ℝ} (hm : Real.sin θm < 0) (hp : Real.sin θp < 0)
    (h : n77_q13_JumpC a θm θp) : n77_q13_JumpL a θm θp := by
  obtain ⟨R, hR, D, hD, hr, hj⟩ := h
  refine ⟨R, hR, fun ρ hρ Bm Bp h1 h2 h3 h4 t ht ↦ ?_⟩
  rw [hj ρ hρ Bm Bp h1 h2 h3 h4 t ht, n77_q13_D_eq hR hm hp hD hr ht]

lemma n77_q13_sin_neg {k : ℤ} (h1 : -360 < k) (h2 : k < 0) : Real.sin (n77_q10_hd k) < 0 := by
  have a := n77_q10_hd_lt h1
  have b := n77_q10_hd_lt h2
  rw [n77_q10_hd_neg, n77_q10_hd_360] at a
  rw [n77_q10_hd_zero] at b
  exact Real.sin_neg_of_neg_of_neg_pi_lt b a

/-- **v280 Theorem 317 (2)** with the literal state integral: as `n77_q13_thm317_twoC`, where
the jump `𝒮_{θ₋}[B₋](t) − 𝒮_{θ₊}[B₊](t)` equals `iPe^{−πia}I(a/b)` at `x = it/2π` for every `t`
in the overlap `C_R(θ₋) ∩ C_R(θ₊)`, with `I(u)` the cut-plane state integral `n33_FI x u`
(v30 Proposition E: `n21_I` for `Im x > 0`); `I(a/b) ≠ 0` at small real `x > 0`; no
continuation of exponential type to a neighbourhood of the closed sector `[θ₋, θ₊]`.
Scope: the corrected pair `(−45°, −13°)` is used; "at least one singularity in the open sector"
is the non-existence of a continuation of exponential type to a neighbourhood of the closed
sector; strengthens `n77_q13_thm317_twoC`.
[formalises: v280 Theorem 317 (2)] -/
theorem n77_q13_thm317_twoL :
    (∀ a : ℝ, 1 / 20 ≤ a → a ≤ 3 / 25 → n77_q13_JumpL a (n77_m9_deg (-150)) (n77_m9_deg (-25)) ∧
      n77_q13_T317C a (n77_m9_deg (-150)) (n77_m9_deg (-25))) ∧
    (∀ a : ℝ, 3 / 25 ≤ a → a ≤ 11 / 50 →
      n77_q13_JumpL a (n77_m9_deg (-110)) (n77_m9_deg (-20)) ∧
      n77_q13_T317C a (n77_m9_deg (-110)) (n77_m9_deg (-20))) ∧
    (∀ a : ℝ, 1 / 5 ≤ a → a ≤ 2 / 5 → n77_q13_JumpL a (n77_m9_deg (-70)) (n77_m9_deg (-15)) ∧
      n77_q13_T317C a (n77_m9_deg (-70)) (n77_m9_deg (-15))) ∧
    (∀ a : ℝ, 7 / 20 ≤ a → a ≤ 11 / 20 →
      n77_q13_JumpL a (n77_m9_deg (-45)) (n77_m9_deg (-13)) ∧
      n77_q13_T317C a (n77_m9_deg (-45)) (n77_m9_deg (-13))) := by
  obtain ⟨h1, h2, h3, h4⟩ := n77_q13_thm317_twoC
  simp only [← n77_q10_hd_deg] at h1 h2 h3 h4 ⊢
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · exact ⟨n77_q13_JumpL_of (n77_q13_sin_neg (by norm_num) (by norm_num))
      (n77_q13_sin_neg (by norm_num) (by norm_num)) (h1 a b c).1, h1 a b c⟩
  · exact ⟨n77_q13_JumpL_of (n77_q13_sin_neg (by norm_num) (by norm_num))
      (n77_q13_sin_neg (by norm_num) (by norm_num)) (h2 a b c).1, h2 a b c⟩
  · exact ⟨n77_q13_JumpL_of (n77_q13_sin_neg (by norm_num) (by norm_num))
      (n77_q13_sin_neg (by norm_num) (by norm_num)) (h3 a b c).1, h3 a b c⟩
  · exact ⟨n77_q13_JumpL_of (n77_q13_sin_neg (by norm_num) (by norm_num))
      (n77_q13_sin_neg (by norm_num) (by norm_num)) (h4 a b c).1, h4 a b c⟩

end MockTheta.N77
