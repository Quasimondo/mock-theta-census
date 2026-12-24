module

public import QSeries.Analytic.FaddeevB
public import MockTheta.N33Phi
public import MockTheta.N33EBase
import Mathlib.Tactic

/-!
# v16 Lemma Φ (i) for every `b` with `Re b > 0`

Faddeev's integral of v16 §1 in the variable `z`, on the line `Im ξ = ε`
(`0 < ε < π·min(Re b, Re(1/b))`, the line `ℝ + i0`):
`n34_fad b z ε = ∫ e^{−2izξ}/(4·sinh(bξ)·sinh(ξ/b)) dξ/ξ`, `|Im z| < Re(b + 1/b)/2`. It is
`fadB b (2πz) (ε/π)` (`n34_fad_eq`, substitution `ξ = πσ`).

The product formula for `Im b² > 0` (`n34_fadB_product_upper`) is obtained by the identity
theorem from the known case `Re b² > 0` (`fad_product_upper`):

* near a real `β > 0`, `fadB b u (βc′) = fadInt b² (bu) c′` (`n34_stepA`): both sides are
  holomorphic in `b`, and they agree for real `b` (`fadB_real`, `fadB_height`);
* for real `u`, `e^{F_b(u)}·D − N` is holomorphic in `b` on the convex set
  `Im b > 0, c < Re b, c < Re(1/b)` and vanishes near `b = 1 + iη` (`n34_stepB`);
* in `u` on the strip `|Im u| < π(Re b + Re(1/b))` (`n34_fadB_product_upper`).

For `Im b² < 0` the integral is symmetric under `b → 1/b` (`fadB_inv`). `n34_lemmaPhi_i` is the
statement in the notation of v12 (`z9_N`, `z9_D`, `z9_Phi` at the modulus `x = b²`).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open QSeries.Analytic MockTheta.Z9

/-- **Faddeev's integral** of v16 §1 on the line `Im ξ = ε`:
`∫ e^{−2izξ}/(4·sinh(bξ)·sinh(ξ/b)·ξ) dξ`; `Φ_b(z) = e^{n34_fad b z ε}`. -/
def n34_fad (b z : ℂ) (ε : ℝ) : ℂ :=
  ∫ t : ℝ, cexp (-(2 * I * z * (t + ε * I))) /
    (4 * Complex.sinh (b * (t + ε * I)) * Complex.sinh ((t + ε * I) / b) * (t + ε * I))

/-- `n34_fad b z ε = fadB b (2πz) (ε/π)` (substitution `ξ = πσ`). -/
theorem n34_fad_eq (b z : ℂ) (ε : ℝ) : n34_fad b z ε = fadB b (2 * π * z) (ε / π) := by
  have hpi := Real.pi_pos
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  set g : ℝ → ℂ := fun t ↦ cexp (-(2 * I * z * (t + ε * I))) /
    (4 * Complex.sinh (b * (t + ε * I)) * Complex.sinh ((t + ε * I) / b) * (t + ε * I))
  have h := Measure.integral_comp_mul_left g π
  rw [abs_of_pos (inv_pos.2 hpi)] at h
  have h2 : ∫ t : ℝ, g t = π • ∫ s : ℝ, g (π * s) := by
    rw [h, smul_smul, mul_inv_cancel₀ hpi.ne', one_smul]
  rw [n34_fad, fadB, show (fun t : ℝ ↦ cexp (-(2 * I * z * (t + ε * I))) /
    (4 * Complex.sinh (b * (t + ε * I)) * Complex.sinh ((t + ε * I) / b) * (t + ε * I))) = g
    from rfl, h2, ← integral_smul]
  refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
  simp only [g, real_smul]
  have e : ((π * s : ℝ) : ℂ) + ε * I = π * ((s : ℂ) + ((ε / π : ℝ) : ℂ) * I) := by
    push_cast; field_simp
  rw [e, fadBF, fadBD]
  set σ : ℂ := (s : ℂ) + ((ε / π : ℝ) : ℂ) * I
  rw [show b * (π * σ) = π * b * σ by ring, show π * σ / b = π * b⁻¹ * σ by ring,
    show -(2 * I * z * (π * σ)) = -(I * (2 * π * z) * σ) by ring]
  rcases eq_or_ne σ 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (Complex.sinh (π * b * σ)) 0 with h1 | h1
  · simp [h1]
  rcases eq_or_ne (Complex.sinh (π * b⁻¹ * σ)) 0 with h3 | h3
  · simp [h3]
  field_simp

/-! ### Elementary facts -/

lemma n34_lt_one {b : ℂ} {c : ℝ} (hc : 0 < c) (hcb : c < b.re) (hcb' : c < (b⁻¹).re) :
    c < 1 := by
  have hb : b ≠ 0 := by rintro rfl; simp at hcb; linarith
  have hn : 0 < normSq b := normSq_pos.2 hb
  rw [inv_re, lt_div_iff₀ hn] at hcb'
  have h1 : b.re * b.re ≤ normSq b := by rw [normSq_apply]; nlinarith [sq_nonneg b.im]
  by_contra h; push_neg at h
  nlinarith

lemma n34_b_slit {b : ℂ} (hb : 0 < b.re) : b ^ 2 ∈ slitPlane := by
  rcases eq_or_ne b.im 0 with h | h
  · left; rw [sq, mul_re, h]; nlinarith
  · right; rw [sq, mul_im]; exact fun e ↦ h (by nlinarith [mul_pos hb hb])

/-- `√(b²) = b` for `Re b > 0`. -/
lemma n34_b_sq {b : ℂ} (hb : 0 < b.re) : z9_b (b ^ 2) = b := by
  have hs := MockTheta.N33.n33_b_sq (n34_b_slit hb)
  have hr := MockTheta.N33.n33_b_re_pos (n34_b_slit hb)
  have : (z9_b (b ^ 2) - b) * (z9_b (b ^ 2) + b) = 0 := by linear_combination hs
  rcases mul_eq_zero.1 this with h | h
  · exact sub_eq_zero.1 h
  · have : (z9_b (b ^ 2) + b).re = 0 := by rw [h]; simp
    rw [add_re] at this; linarith

lemma n34_inv_re_pos {b : ℂ} (hb : 0 < b.re) : 0 < (b⁻¹).re := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  rw [inv_re]; exact div_pos hb (normSq_pos.2 hb0)

lemma n34_im_sq_pos {b : ℂ} (hb : 0 < b.re) (hi : 0 < b.im) : 0 < (b ^ 2).im := by
  rw [sq, mul_im]; nlinarith

lemma n34_im_inv_pos {b : ℂ} (hi : b.im < 0) : 0 < (b⁻¹).im := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hi
  rw [inv_im]; exact div_pos (by linarith) (normSq_pos.2 hb0)

/-- The real points of a neighbourhood of a real point: frequent along `ℝ`. -/
lemma n34_frequently_real {β a₁ a₂ : ℝ} (hβ : β ∈ Ioo a₁ a₂) {P : ℂ → Prop}
    (h : ∀ t ∈ Ioo a₁ a₂, P t) : ∃ᶠ z in 𝓝[≠] (β : ℂ), P z := by
  have hf : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[≠] β) (𝓝[≠] (β : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (continuous_ofReal.tendsto β).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact fun e ↦ ht (ofReal_injective e)
  refine hf.frequently (Eventually.frequently ?_)
  filter_upwards [nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds hβ)] with t ht using h t ht

/-! ### The identity theorem in `b` -/

/-- **Step A**: near a real `β > 0`, `fadB b u (βc′) = fadInt b² (bu) c′` for a fixed
`0 < c′ < min(1, 1/β²)`, together with the validity of all the heights. -/
theorem n34_stepA {β c' : ℝ} (hβ : 0 < β) (hc' : 0 < c') (hc'1 : c' < 1)
    (hc'β : c' < ((β : ℂ) ^ 2)⁻¹.re) {u : ℂ} (hu : |u.im| < π * (β + β⁻¹)) :
    ∃ r > 0, ∀ b ∈ ball (β : ℂ) r, (b, u) ∈ fadBDom (β * c') ∧
      (b ^ 2, b * u) ∈ fadDom c' ∧ fadB b u (β * c') = fadInt (b ^ 2) (b * u) c' := by
  have hpi := Real.pi_pos
  have hβ0 : (β : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  have hβc : β * c' < β := by nlinarith
  have hβ2 : ((β : ℂ) ^ 2)⁻¹.re = 1 / β ^ 2 := by
    rw [show ((β : ℂ) ^ 2)⁻¹ = ((1 / β ^ 2 : ℝ) : ℂ) by push_cast; field_simp, ofReal_re]
  rw [hβ2] at hc'β
  have hβc' : β * c' < β⁻¹ := by
    rw [lt_div_iff₀ (by positivity)] at hc'β
    rw [← one_div, lt_div_iff₀ hβ]; nlinarith
  -- the conditions hold at `β`, hence near `β`
  have hdomB : IsOpen (fadBDom (β * c')) := isOpen_fadBDom (by positivity)
  have hdomI : IsOpen (fadDom c') := isOpen_fadDom c'
  have hcB : Continuous fun b : ℂ ↦ (b, u) := by fun_prop
  have hcI : Continuous fun b : ℂ ↦ (b ^ 2, b * u) := by fun_prop
  have hB0 : ((β : ℂ), u) ∈ fadBDom (β * c') := by
    refine ⟨by simpa using hβc, ?_, ?_⟩
    · rw [show ((β : ℂ))⁻¹ = ((β⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re]; exact hβc'
    · rw [show ((β : ℂ))⁻¹ = ((β⁻¹ : ℝ) : ℂ) by push_cast; rfl, ofReal_re, ofReal_re]; exact hu
  have hI0 : ((β : ℂ) ^ 2, (β : ℂ) * u) ∈ fadDom c' := by
    refine ⟨by rw [← ofReal_pow, ofReal_re]; positivity, by rw [hβ2]; exact hc'β, ?_⟩
    rw [← ofReal_pow, ofReal_re, im_ofReal_mul, abs_mul, abs_of_pos hβ]
    have e : π * (1 + β ^ 2) = β * (π * (β + β⁻¹)) := by field_simp; ring
    rw [e]; exact mul_lt_mul_of_pos_left hu hβ
  have ev : ∀ᶠ b in 𝓝 (β : ℂ), (b, u) ∈ fadBDom (β * c') ∧ (b ^ 2, b * u) ∈ fadDom c' :=
    Filter.inter_mem (hcB.continuousAt.preimage_mem_nhds (hdomB.mem_nhds hB0))
      (hcI.continuousAt.preimage_mem_nhds (hdomI.mem_nhds hI0))
  obtain ⟨r₀, hr₀, hball⟩ := Metric.eventually_nhds_iff.1 ev
  set r := min r₀ β
  have hr : 0 < r := lt_min hr₀ hβ
  have hball' : ∀ b ∈ ball (β : ℂ) r, (b, u) ∈ fadBDom (β * c') ∧
      (b ^ 2, b * u) ∈ fadDom c' := fun b hb ↦
    hball ((mem_ball.1 hb).trans_le (min_le_left _ _))
  refine ⟨r, hr, fun b hb ↦ ⟨(hball' b hb).1, (hball' b hb).2, ?_⟩⟩
  -- the identity theorem on the ball
  have hf : DifferentiableOn ℂ (fun b : ℂ ↦ fadB b u (β * c')) (ball (β : ℂ) r) :=
    (differentiableOn_fadB (by positivity)).comp
      (by fun_prop : Differentiable ℂ fun b : ℂ ↦ (b, u)).differentiableOn
      fun b hb ↦ (hball' b hb).1
  have hg : DifferentiableOn ℂ (fun b : ℂ ↦ fadInt (b ^ 2) (b * u) c') (ball (β : ℂ) r) :=
    (differentiableOn_fadInt hc' hc'1).comp (by fun_prop) fun b hb ↦ (hball' b hb).2
  refine (hf.analyticOnNhd isOpen_ball).eqOn_of_preconnected_of_frequently_eq
    (hg.analyticOnNhd isOpen_ball) (convex_ball _ _).isPreconnected (mem_ball_self hr) ?_ hb
  refine n34_frequently_real (a₁ := β - r) (a₂ := β + r) ⟨by linarith, by linarith⟩
    fun t ht ↦ ?_
  have htb : (t : ℂ) ∈ ball (β : ℂ) r := by
    rw [mem_ball, dist_eq_norm, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  have ht0 : 0 < t := by linarith [ht.1, min_le_right r₀ β]
  obtain ⟨⟨h1, h2, h3⟩, ⟨-, h5, -⟩⟩ := hball' t htb
  have hti : ((t : ℂ))⁻¹ = ((t⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  have ht2 : ((t : ℂ) ^ 2)⁻¹.re = 1 / t ^ 2 := by
    rw [show ((t : ℂ) ^ 2)⁻¹ = ((1 / t ^ 2 : ℝ) : ℂ) by push_cast; field_simp, ofReal_re]
  rw [ht2] at h5
  simp only [ofReal_re, hti] at h1 h2 h3
  have htc : t * c' < t := by nlinarith
  have htc' : t * c' < t⁻¹ := by
    rw [lt_div_iff₀ (by positivity)] at h5
    rw [← one_div, lt_div_iff₀ ht0]; nlinarith
  rw [fadB_height (c₂ := t * c') (by positivity) (by positivity) (by simpa using h1)
    (by rw [hti, ofReal_re]; exact h2) (by simpa using htc) (by rw [hti, ofReal_re]; exact htc')
    (by rw [hti, ofReal_re, ofReal_re]; exact h3), fadB_real ht0, mul_div_cancel_left₀ _ ht0.ne']

/-- The two products as functions of `b` (`x = b²`, `w = bu`) are holomorphic where
`Im b² > 0`. -/
lemma n34_differentiableOn_products (u : ℂ) {U : Set ℂ} (hU : IsOpen U)
    (hU1 : ∀ b ∈ U, 0 < (b ^ 2).im) :
    DifferentiableOn ℂ (fun b : ℂ ↦ fadN (b ^ 2) (b * u)) U ∧
      DifferentiableOn ℂ (fun b : ℂ ↦ fadD (b ^ 2) (b * u)) U := by
  have hU0 : ∀ b ∈ U, b ^ 2 ≠ 0 := fun b hb h ↦ by have := hU1 b hb; rw [h] at this; simp at this
  have hinv : DifferentiableOn ℂ (fun b : ℂ ↦ (b ^ 2)⁻¹) U := fun b hb ↦
    ((by fun_prop : DifferentiableAt ℂ (fun b : ℂ ↦ b ^ 2) b).inv (hU0 b hb)).differentiableWithinAt
  refine ⟨differentiableOn_qPochhammerInf_comp hU (by fun_prop) (by fun_prop)
    fun b hb ↦ fad_qU (hU1 b hb), ?_⟩
  refine differentiableOn_qPochhammerInf_comp hU ?_ ?_ fun b hb ↦ fad_qtU (hU1 b hb)
  · simp only [div_eq_mul_inv]
    fun_prop (disch := assumption)
  · simp only [div_eq_mul_inv]
    fun_prop (disch := assumption)

/-- **Step B**: for real `u`, the product formula holds on `Im b > 0`, `c < Re b`,
`c < Re(1/b)`. -/
theorem n34_stepB {c : ℝ} (hc : 0 < c) (u : ℝ) {b₀ : ℂ} (hb₀ : 0 < b₀.im) (hcb : c < b₀.re)
    (hcb' : c < (b₀⁻¹).re) :
    cexp (fadB b₀ u c) * fadD (b₀ ^ 2) (b₀ * u) = fadN (b₀ ^ 2) (b₀ * u) := by
  have hpi := Real.pi_pos
  have hc1 := n34_lt_one hc hcb hcb'
  set Ω : Set ℂ := {b | 0 < b.im} ∩ {b | c < b.re} ∩
    ball ((1 / (2 * c) : ℝ) : ℂ) (1 / (2 * c)) with hΩ
  have hmem : ∀ b, b ∈ Ω ↔ 0 < b.im ∧ c < b.re ∧ c < (b⁻¹).re := fun b ↦ by
    rw [hΩ, mem_inter_iff, mem_inter_iff, ← lt_inv_re_iff_mem_ball hc]; simp [and_assoc]
  have hΩo : IsOpen Ω :=
    ((isOpen_lt continuous_const continuous_im).inter (isOpen_lt continuous_const
      continuous_re)).inter isOpen_ball
  have hΩc : IsPreconnected Ω :=
    (((convex_halfSpace_im_gt 0).inter (convex_halfSpace_re_gt c)).inter
      (convex_ball _ _)).isPreconnected
  have hsq : ∀ b ∈ Ω, 0 < (b ^ 2).im := fun b hb ↦
    n34_im_sq_pos (hc.trans ((hmem b).1 hb).2.1) ((hmem b).1 hb).1
  obtain ⟨hN, hD⟩ := n34_differentiableOn_products (u : ℂ) hΩo hsq
  have hu0 : ∀ b ∈ Ω, (b, (u : ℂ)) ∈ fadBDom c := fun b hb ↦ by
    obtain ⟨-, h2, h3⟩ := (hmem b).1 hb
    refine ⟨h2, h3, ?_⟩
    simp only [ofReal_im, abs_zero]
    have := n34_inv_re_pos (hc.trans h2); exact mul_pos hpi (by linarith)
  have hF : DifferentiableOn ℂ (fun b : ℂ ↦ fadB b u c) Ω :=
    (differentiableOn_fadB hc).comp (f := fun b : ℂ ↦ (b, (u : ℂ))) (by fun_prop) hu0
  have hG : DifferentiableOn ℂ
      (fun b : ℂ ↦ cexp (fadB b u c) * fadD (b ^ 2) (b * u) - fadN (b ^ 2) (b * u)) Ω :=
    ((Complex.differentiable_exp.comp_differentiableOn hF).mul hD).sub hN
  -- vanishing near `1 + iη`
  obtain ⟨r, hr, hA⟩ := n34_stepA (β := 1) (c' := 1 / 2) one_pos (by norm_num) (by norm_num)
    (by norm_num) (u := u) (by simp; positivity)
  have hcont1 : ∀ᶠ b in 𝓝 (1 : ℂ), c < b.re ∧ c < (b⁻¹).re :=
    (continuousAt_const.eventually_lt continuous_re.continuousAt (by simpa using hc1)).and
      (continuousAt_const.eventually_lt (continuous_re.continuousAt.comp
        (continuousAt_inv₀ one_ne_zero)) (by simpa using hc1))
  obtain ⟨r₁, hr₁, hb₁⟩ := Metric.eventually_nhds_iff.1 hcont1
  set ρ := min r r₁
  have hρ : 0 < ρ := lt_min hr hr₁
  set V : Set ℂ := ball (1 : ℂ) ρ ∩ {b | 0 < b.im}
  have hVo : IsOpen V := isOpen_ball.inter (isOpen_lt continuous_const continuous_im)
  have hvan : ∀ b ∈ V, cexp (fadB b u c) * fadD (b ^ 2) (b * u) - fadN (b ^ 2) (b * u) = 0 := by
    rintro b ⟨hbρ, hbi⟩
    have hbr : b ∈ ball (1 : ℂ) r := mem_ball.2 ((mem_ball.1 hbρ).trans_le (min_le_left _ _))
    obtain ⟨⟨h1, h2, h3⟩, ⟨h4, h5, h6⟩, h7⟩ := hA b hbr
    obtain ⟨h8, h9⟩ := hb₁ ((mem_ball.1 hbρ).trans_le (min_le_right _ _))
    simp only [ofReal_one, one_mul] at h1 h2 h3 h7
    have hpos : 0 < b.re := by linarith
    rw [fadB_height (c₂ := 1 / 2) hc (by norm_num) h8 h9 h1 h2 (by simpa using h3), h7,
      fad_product_upper (n34_im_sq_pos hpos hbi) h4 (by norm_num) (by norm_num) h5 h6, sub_self]
  set b₁ : ℂ := 1 + ((ρ / 2 : ℝ) : ℂ) * I
  have hb₁V : b₁ ∈ V := by
    refine ⟨?_, by simp [b₁]; positivity⟩
    rw [mem_ball, dist_eq_norm, show b₁ - 1 = ((ρ / 2 : ℝ) : ℂ) * I by simp [b₁], norm_mul,
      norm_I, mul_one, norm_real, Real.norm_of_nonneg (by positivity)]
    linarith
  have hb₁Ω : b₁ ∈ Ω := by
    have h := hb₁ ((mem_ball.1 hb₁V.1).trans_le (min_le_right _ _))
    exact (hmem b₁).2 ⟨hb₁V.2, h.1, h.2⟩
  have key := (hG.analyticOnNhd hΩo).eqOn_zero_of_preconnected_of_eventuallyEq_zero hΩc hb₁Ω
    (Filter.mem_of_superset (hVo.mem_nhds hb₁V) fun b hb ↦ hvan b hb)
    ((hmem b₀).2 ⟨hb₀, hcb, hcb'⟩)
  exact sub_eq_zero.1 key

/-- **The product formula for `Im b > 0`, `Re b > 0`** (`Im b² > 0`):
`e^{F_b(u)}·(−e^{−πi/b²}e^{u/b}; e^{−2πi/b²})_∞ = (−e^{πib²}e^{bu}; e^{2πib²})_∞` for
`0 < c < min(Re b, Re(1/b))` and `|Im u| < π(Re b + Re(1/b))`. -/
theorem n34_fadB_product_upper {b u : ℂ} {c : ℝ} (hb : 0 < b.im) (hc : 0 < c) (hcb : c < b.re)
    (hcb' : c < (b⁻¹).re) (hu : |u.im| < π * (b.re + (b⁻¹).re)) :
    cexp (fadB b u c) * fadD (b ^ 2) (b * u) = fadN (b ^ 2) (b * u) := by
  have hpi := Real.pi_pos
  have hbr : 0 < b.re := hc.trans hcb
  have hb2 := n34_im_sq_pos hbr hb
  set S : Set ℂ := {v | |v.im| < π * (b.re + (b⁻¹).re)}
  have hSo : IsOpen S := isOpen_abs_im_lt _
  have hF : DifferentiableOn ℂ (fun v : ℂ ↦ fadB b v c) S :=
    (differentiableOn_fadB hc).comp (f := fun v : ℂ ↦ (b, v)) (by fun_prop)
      fun v hv ↦ ⟨hcb, hcb', hv⟩
  have hG : DifferentiableOn ℂ
      (fun v : ℂ ↦ cexp (fadB b v c) * fadD (b ^ 2) (b * v) - fadN (b ^ 2) (b * v)) S := by
    refine ((Complex.differentiable_exp.comp_differentiableOn hF).mul ?_).sub ?_
    · exact ((differentiable_qPochhammerInf (fad_qtU hb2)).comp (by fun_prop)).differentiableOn
    · exact ((differentiable_qPochhammerInf (fad_qU hb2)).comp (by fun_prop)).differentiableOn
  have h0 : (0 : ℂ) ∈ S := by
    simp only [S, mem_setOf_eq, zero_im, abs_zero]
    have := n34_inv_re_pos hbr; positivity
  have key := (hG.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_frequently_eq_zero
    (convex_abs_im_lt _).isPreconnected h0 (by
      simpa using n34_frequently_real (β := 0) (a₁ := -1) (a₂ := 1) ⟨by norm_num, by norm_num⟩
        (P := fun v ↦ cexp (fadB b v c) * fadD (b ^ 2) (b * v) - fadN (b ^ 2) (b * v) = 0)
        fun t _ ↦ sub_eq_zero.2 (n34_stepB hc t hb hcb hcb')) hu
  exact sub_eq_zero.1 key

/-- **The product formula for `Im b < 0`** (`Im b² < 0`): `F_b = F_{1/b}`, and the product formula
at `1/b`. -/
theorem n34_fadB_product_lower {b u : ℂ} {c : ℝ} (hb : b.im < 0) (hc : 0 < c) (hcb : c < b.re)
    (hcb' : c < (b⁻¹).re) (hu : |u.im| < π * (b.re + (b⁻¹).re)) :
    cexp (fadB b u c) * fadD ((b⁻¹) ^ 2) (b⁻¹ * u) = fadN ((b⁻¹) ^ 2) (b⁻¹ * u) := by
  rw [← fadB_inv]
  exact n34_fadB_product_upper (n34_im_inv_pos hb) hc hcb' (by rwa [inv_inv]) (by
    rw [inv_inv, add_comm]; exact hu)

/-! ### Lemma Φ (i) in the notation of v12 -/

lemma n34_N_eq {b : ℂ} (hb : 0 < b.re) (z : ℂ) :
    z9_N (b ^ 2) z = fadN (b ^ 2) (b * (2 * π * z)) := by
  rw [MockTheta.N33.n33_N_eq, n34_b_sq hb]; ring_nf

lemma n34_D_eq {b : ℂ} (hb : 0 < b.re) (z : ℂ) :
    z9_D (b ^ 2) z = fadD (b ^ 2) (b * (2 * π * z)) := by
  have hb0 : b ≠ 0 := by rintro rfl; simp at hb
  unfold z9_D fadD z9_aD z9_Qt
  rw [n34_b_sq hb, show b * (2 * π * z) / b ^ 2 = 2 * π * z / b by field_simp]

lemma n34_sq_inv (b : ℂ) : (b ^ 2)⁻¹ = (b⁻¹) ^ 2 := by rw [inv_pow]

lemma n34_im_sq_iff {b : ℂ} (hb : 0 < b.re) : 0 < (b ^ 2).im ↔ 0 < b.im := by
  rw [sq, mul_im]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

lemma n34_im_sq_neg_iff {b : ℂ} (hb : 0 < b.re) : (b ^ 2).im < 0 ↔ b.im < 0 := by
  rw [sq, mul_im]
  constructor
  · intro h; nlinarith
  · intro h; nlinarith

/-- **Lemma Φ (i)** of v16: for `Re b > 0`, `0 < ε < π·min(Re b, Re(1/b))` (the line `ℝ + i0`)
and `|Im z| < Re(b + 1/b)/2`, Faddeev's integral `Φ_b(z) = e^{n34_fad b z ε}` is, for
`Im b² > 0`, the product formula of v12 at the modulus `x = b²`
(`(−q^{1/2}e^{2πbz}; q)_∞/(−p·e^{2πz/b}; p²)_∞`, `z9_Phi (b²)`), and for `Im b² < 0` the product
formula at the modulus `1/b²`, that is `Φ_{1/b}`.

Scope: all `b` with `Re b > 0` and `Im b² ≠ 0` (no restriction `Re b² > 0`), all `z` of the
strip. The contour `ℝ + i0` is the line `Im ξ = ε` with `0 < ε < π·min(Re b, Re(1/b))`, below the
first zeros `iπb`, `iπ/b` of the denominator (every such `ε` gives the same value,
`n34_fad_height`). The product formula is stated without division, `e^{Φ}·D = N` (numerator and
denominator can vanish together in the strip), and as `e^{Φ} = N/D` where `D ≠ 0`.
[formalises: v16 Lemma Φ (i)] -/
theorem n34_lemmaPhi_i {b z : ℂ} {ε : ℝ} (hb : 0 < b.re) (hε : 0 < ε) (hεb : ε < π * b.re)
    (hεb' : ε < π * (b⁻¹).re) (hz : 2 * |z.im| < b.re + (b⁻¹).re) :
    (0 < (b ^ 2).im → cexp (n34_fad b z ε) * z9_D (b ^ 2) z = z9_N (b ^ 2) z ∧
      (z9_D (b ^ 2) z ≠ 0 → cexp (n34_fad b z ε) = z9_Phi (b ^ 2) z)) ∧
    ((b ^ 2).im < 0 → cexp (n34_fad b z ε) * z9_D (b ^ 2)⁻¹ z = z9_N (b ^ 2)⁻¹ z ∧
      (z9_D (b ^ 2)⁻¹ z ≠ 0 → cexp (n34_fad b z ε) = z9_Phi (b ^ 2)⁻¹ z)) := by
  have hpi := Real.pi_pos
  have hc : 0 < ε / π := div_pos hε hpi
  have hcb : ε / π < b.re := by rwa [div_lt_iff₀' hpi]
  have hcb' : ε / π < (b⁻¹).re := by rwa [div_lt_iff₀' hpi]
  have hu : |(2 * π * z).im| < π * (b.re + (b⁻¹).re) := by
    rw [show (2 * π * z).im = 2 * π * z.im by simp, abs_mul, abs_of_pos (by positivity)]
    nlinarith
  have hbi := n34_inv_re_pos hb
  rw [n34_fad_eq]
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have h := n34_fadB_product_upper ((n34_im_sq_iff hb).1 hi) hc hcb hcb' hu
    rw [← n34_D_eq hb, ← n34_N_eq hb] at h
    exact ⟨h, fun hD ↦ by rw [z9_Phi, ← h, mul_div_cancel_right₀ _ hD]⟩
  · have h := n34_fadB_product_lower ((n34_im_sq_neg_iff hb).1 hi) hc hcb hcb' hu
    rw [← n34_D_eq hbi, ← n34_N_eq hbi, ← n34_sq_inv] at h
    exact ⟨h, fun hD ↦ by rw [z9_Phi, ← h, mul_div_cancel_right₀ _ hD]⟩

/-- The value of Faddeev's integral does not depend on the height `ε` of the line `ℝ + i0`. -/
theorem n34_fad_height {b z : ℂ} {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂)
    (h₁ : ε₁ < π * b.re) (h₁' : ε₁ < π * (b⁻¹).re) (h₂ : ε₂ < π * b.re)
    (h₂' : ε₂ < π * (b⁻¹).re) (hz : 2 * |z.im| < b.re + (b⁻¹).re) :
    n34_fad b z ε₁ = n34_fad b z ε₂ := by
  have hpi := Real.pi_pos
  rw [n34_fad_eq, n34_fad_eq]
  refine fadB_height (div_pos hε₁ hpi) (div_pos hε₂ hpi) (by rwa [div_lt_iff₀' hpi])
    (by rwa [div_lt_iff₀' hpi]) (by rwa [div_lt_iff₀' hpi]) (by rwa [div_lt_iff₀' hpi]) ?_
  rw [show (2 * π * z).im = 2 * π * z.im by simp, abs_mul, abs_of_pos (by positivity)]
  nlinarith

end MockTheta.N34
