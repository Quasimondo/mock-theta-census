module

public import MockTheta.N34PhiA
public import MockTheta.Z9Inv
public import QSeries.Modular.ThetaSign
import Mathlib.Tactic

/-!
# v16 Lemma Φ (ii): analyticity, functional equations, inversion relation for `Re b > 0`

* `n34_differentiableOn_fad`: `n34_fad b z ε` is holomorphic in `(b, z)`.
* `n34_fad_shift`, `n34_fad_shift_inv`: the functional equations
  `Φ_b(z − ib^{±1}/2) = (1 + e^{2πb^{±1}z})·Φ_b(z + ib^{±1}/2)` (`fadB_exp_shift`).
* `n34_K0`: the constant `K₀` of the inversion relation of the products is
  `e^{πi(x + 1/x)/12}` (Dedekind's `η(−1/x) = (−ix)^{1/2}η(x)`).
* `n34_inversion`: `Φ_b(z)Φ_b(−z) = e^{πi(b² + b⁻²)/12}·e^{πiz²}` for every `b` with `Re b > 0`:
  for `Im b² ≠ 0` from the products (`n34_lemmaPhi_i`, `z9_inversion`) and the identity theorem in
  `z`, for real `b` by continuity in `b`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory Metric
open scoped Real

noncomputable section

namespace MockTheta.N34

open QSeries.Analytic MockTheta.Z9

/-- The domain of `n34_fad · · ε`: `ε < π·min(Re b, Re(1/b))` and `2|Im z| < Re b + Re(1/b)`. -/
def n34_dom (ε : ℝ) : Set (ℂ × ℂ) :=
  {p | ε < π * p.1.re ∧ ε < π * (p.1⁻¹).re ∧ 2 * |p.2.im| < p.1.re + (p.1⁻¹).re}

lemma n34_dom_iff {ε : ℝ} (p : ℂ × ℂ) :
    p ∈ n34_dom ε ↔ (p.1, 2 * π * p.2) ∈ fadBDom (ε / π) := by
  have hpi := Real.pi_pos
  simp only [n34_dom, fadBDom, mem_setOf_eq]
  rw [div_lt_iff₀' hpi, div_lt_iff₀' hpi,
    show (2 * π * p.2).im = 2 * π * p.2.im by simp, abs_mul,
    abs_of_pos (show (0 : ℝ) < 2 * π by positivity)]
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by nlinarith⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by nlinarith⟩

lemma isOpen_n34_dom {ε : ℝ} (hε : 0 < ε) : IsOpen (n34_dom ε) := by
  have h := (isOpen_fadBDom (div_pos hε Real.pi_pos)).preimage
    (by fun_prop : Continuous fun p : ℂ × ℂ ↦ (p.1, 2 * π * p.2))
  convert h using 1
  ext p; exact n34_dom_iff p

/-- **Analyticity**: `n34_fad b z ε` is holomorphic in `(b, z)` on its domain. -/
theorem n34_differentiableOn_fad {ε : ℝ} (hε : 0 < ε) :
    DifferentiableOn ℂ (fun p : ℂ × ℂ ↦ n34_fad p.1 p.2 ε) (n34_dom ε) := by
  simp only [n34_fad_eq]
  exact (differentiableOn_fadB (div_pos hε Real.pi_pos)).comp
    (f := fun p : ℂ × ℂ ↦ (p.1, 2 * π * p.2)) (by fun_prop) fun p hp ↦ (n34_dom_iff p).1 hp

lemma n34_fad_inv (b z : ℂ) (ε : ℝ) : n34_fad b⁻¹ z ε = n34_fad b z ε := by
  rw [n34_fad_eq, n34_fad_eq, fadB_inv]

/-- **The functional equation in the direction `ib`**:
`Φ_b(z − ib/2) = (1 + e^{2πbz})·Φ_b(z + ib/2)` for `|Im z| < Re(1/b)/2`. -/
theorem n34_fad_shift {b z : ℂ} {ε : ℝ} (hε : 0 < ε) (hεb : ε < π * b.re)
    (hεb' : ε < π * (b⁻¹).re) (hz : 2 * |z.im| < (b⁻¹).re) :
    cexp (n34_fad b (z - I * b / 2) ε) =
      (1 + cexp (2 * π * b * z)) * cexp (n34_fad b (z + I * b / 2) ε) := by
  have hpi := Real.pi_pos
  rw [n34_fad_eq, n34_fad_eq, show 2 * π * (z - I * b / 2) = 2 * π * z - π * I * b by ring,
    show 2 * π * (z + I * b / 2) = 2 * π * z + π * I * b by ring,
    show 2 * π * b * z = 2 * π * z * b by ring]
  refine fadB_exp_shift (div_pos hε hpi) (by rwa [div_lt_iff₀' hpi]) (by rwa [div_lt_iff₀' hpi]) ?_
  rw [show (2 * π * z).im = 2 * π * z.im by simp, abs_mul, abs_of_pos (by positivity)]
  nlinarith

/-- **The functional equation in the direction `i/b`**:
`Φ_b(z − i/(2b)) = (1 + e^{2πz/b})·Φ_b(z + i/(2b))` for `|Im z| < Re b/2`. -/
theorem n34_fad_shift_inv {b z : ℂ} {ε : ℝ} (hε : 0 < ε) (hεb : ε < π * b.re)
    (hεb' : ε < π * (b⁻¹).re) (hz : 2 * |z.im| < b.re) :
    cexp (n34_fad b (z - I * b⁻¹ / 2) ε) =
      (1 + cexp (2 * π * b⁻¹ * z)) * cexp (n34_fad b (z + I * b⁻¹ / 2) ε) := by
  have h := n34_fad_shift (b := b⁻¹) (z := z) hε hεb' (by rwa [inv_inv]) (by rwa [inv_inv])
  rwa [n34_fad_inv, n34_fad_inv] at h

/-! ### The constant of the inversion relation -/

/-- `K₀ = (−ix)^{−1/2}(Q̃; Q̃)_∞/(Q; Q)_∞ = e^{πi(x + 1/x)/12}` for `Im x > 0`. -/
theorem n34_K0 {x : ℂ} (hx : 0 < x.im) : z9_K0 x = cexp (π * I * (x + x⁻¹) / 12) := by
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hx; simp at hx
  have hx' : 0 < (-1 / x).im := by
    rw [neg_div, neg_im, div_im]; simp; exact div_pos hx (normSq_pos.2 hx0)
  have h1 := QSeries.Modular.eta_eq_qPochhammerInf hx
  have h2 := QSeries.Modular.eta_eq_qPochhammerInf hx'
  have h3 := QSeries.Modular.eta_neg_inv hx
  have hQ := z9_Q_inf_ne_zero hx
  have hs : (-I * x) ^ (1 / 2 : ℂ) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h ↦ mul_ne_zero (neg_ne_zero.2 I_ne_zero) hx0 h.1
  have eQ : QSeries.Modular.qOf x = z9_Q x := rfl
  have eQt : QSeries.Modular.qOf (-1 / x) = z9_Qt x := by
    simp only [QSeries.Modular.qOf, z9_Qt]; congr 1; ring
  rw [eQ] at h1
  rw [eQt] at h2
  rw [h2, h1] at h3
  unfold z9_K0
  have he : cexp (2 * π * I * (-1 / x) / 24) ≠ 0 := Complex.exp_ne_zero _
  have key0 : qPochhammerInf (z9_Qt x) (z9_Qt x) = (-I * x) ^ (1 / 2 : ℂ) *
      (cexp (2 * π * I * x / 24) * qPochhammerInf (z9_Q x) (z9_Q x)) /
        cexp (2 * π * I * (-1 / x) / 24) := eq_div_of_mul_eq he (by rw [mul_comm]; exact h3)
  have key : qPochhammerInf (z9_Qt x) (z9_Qt x) = (-I * x) ^ (1 / 2 : ℂ) *
      (cexp (2 * π * I * x / 24) / cexp (2 * π * I * (-1 / x) / 24)) *
        qPochhammerInf (z9_Q x) (z9_Q x) := by
    rw [key0]; ring
  rw [key]
  have e2 : cexp (2 * π * I * x / 24) / cexp (2 * π * I * (-1 / x) / 24) =
      cexp (π * I * (x + x⁻¹) / 12) := by
    rw [← Complex.exp_sub]; congr 1; field_simp; ring
  rw [e2]
  field_simp

/-! ### The inversion relation -/

lemma n34_cN_zero (x : ℂ) : z9_cN x 0 = 0 := by simp [z9_cN]

lemma n34_differentiable_D {x : ℂ} (hx : 0 < x.im) : Differentiable ℂ fun y ↦ z9_D x y := by
  unfold z9_D z9_aD
  exact (differentiable_qPochhammerInf (z9_norm_Qt_lt_one hx)).comp (by fun_prop)

/-- The strip `2|Im z| < Re b + Re(1/b)`. -/
lemma n34_strip_convex (b : ℂ) : Convex ℝ {z : ℂ | 2 * |z.im| < b.re + (b⁻¹).re} := by
  have e : {z : ℂ | 2 * |z.im| < b.re + (b⁻¹).re} = {z : ℂ | |z.im| < (b.re + (b⁻¹).re) / 2} := by
    ext z; simp only [mem_setOf_eq]; constructor <;> intro h <;> linarith
  rw [e]; exact convex_abs_im_lt _

lemma n34_strip_open (b : ℂ) : IsOpen {z : ℂ | 2 * |z.im| < b.re + (b⁻¹).re} :=
  isOpen_lt (by fun_prop) continuous_const

lemma n34_differentiableOn_fad_z {b : ℂ} {ε : ℝ} (hε : 0 < ε) (hεb : ε < π * b.re)
    (hεb' : ε < π * (b⁻¹).re) :
    DifferentiableOn ℂ (fun z ↦ n34_fad b z ε) {z : ℂ | 2 * |z.im| < b.re + (b⁻¹).re} :=
  (n34_differentiableOn_fad hε).comp (f := fun z : ℂ ↦ (b, z)) (by fun_prop)
    fun z hz ↦ ⟨hεb, hεb', hz⟩

/-- The inversion relation for `Im b > 0`. -/
theorem n34_inversion_upper {b z : ℂ} {ε : ℝ} (hb : 0 < b.re) (hi : 0 < b.im) (hε : 0 < ε)
    (hεb : ε < π * b.re) (hεb' : ε < π * (b⁻¹).re) (hz : 2 * |z.im| < b.re + (b⁻¹).re) :
    cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) =
      cexp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * cexp (π * I * z ^ 2) := by
  have hx := n34_im_sq_pos hb hi
  set S := {z : ℂ | 2 * |z.im| < b.re + (b⁻¹).re}
  have hSo := n34_strip_open b
  have hneg : ∀ z ∈ S, -z ∈ S := fun z hz ↦ by simpa [S] using hz
  have hF := n34_differentiableOn_fad_z hε hεb hεb'
  have hF' : DifferentiableOn ℂ (fun z ↦ n34_fad b (-z) ε) S :=
    hF.comp (f := fun z : ℂ ↦ -z) (by fun_prop) hneg
  set h : ℂ → ℂ := fun z ↦ cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) -
    cexp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * cexp (π * I * z ^ 2)
  have hh : DifferentiableOn ℂ h S :=
    ((Complex.differentiable_exp.comp_differentiableOn hF).mul
      (Complex.differentiable_exp.comp_differentiableOn hF')).sub (by fun_prop)
  -- `h·D(z)D(−z) = 0` on the strip
  have hz0 : ∀ z ∈ S, h z * (z9_D (b ^ 2) z * z9_D (b ^ 2) (-z)) = 0 := by
    intro z hz
    have h1 := ((n34_lemmaPhi_i hb hε hεb hεb' hz).1 hx).1
    have h2 := ((n34_lemmaPhi_i hb hε hεb hεb' (hneg z hz)).1 hx).1
    have h3 := z9_inversion hx z
    rw [n34_K0 hx] at h3
    simp only [h]
    rw [← h1, ← h2] at h3
    linear_combination h3
  have hD0 : z9_D (b ^ 2) 0 * z9_D (b ^ 2) (-0) ≠ 0 := by
    rw [neg_zero]
    have := z9_D_ne_zero hx (y := 0) (by rw [n34_cN_zero]; norm_num)
    exact mul_ne_zero this this
  have hDc : ContinuousAt (fun z ↦ z9_D (b ^ 2) z * z9_D (b ^ 2) (-z)) 0 :=
    ((n34_differentiable_D hx).continuous.continuousAt).mul
      ((n34_differentiable_D hx).continuous.comp continuous_neg).continuousAt
  have h0S : (0 : ℂ) ∈ S := by
    simp only [S, mem_setOf_eq, zero_im, abs_zero, mul_zero]
    have := n34_inv_re_pos hb; linarith
  have hev : h =ᶠ[𝓝 0] 0 := by
    filter_upwards [hDc.eventually_ne hD0, hSo.mem_nhds h0S] with z hz hzS
    exact (mul_eq_zero.1 (hz0 z hzS)).resolve_right hz
  have key := (hh.analyticOnNhd hSo).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (n34_strip_convex b).isPreconnected h0S hev hz
  exact sub_eq_zero.1 key

/-- A function continuous at a real point that vanishes at the nearby non-real points vanishes
there. -/
lemma n34_zero_of_nonreal {h : ℂ → ℂ} {b₀ : ℂ} (hc : ContinuousAt h b₀) (hb₀ : b₀.im = 0)
    (hev : ∀ᶠ b in 𝓝 b₀, b.im ≠ 0 → h b = 0) : h b₀ = 0 := by
  by_contra hne
  have hT : Tendsto (fun t : ℝ ↦ b₀ + t * I) (𝓝[>] 0) (𝓝 b₀) := by
    have : Tendsto (fun t : ℝ ↦ b₀ + t * I) (𝓝 0) (𝓝 b₀) := by
      have h' : Continuous fun t : ℝ ↦ b₀ + t * I := by fun_prop
      simpa using h'.tendsto 0
    exact this.mono_left nhdsWithin_le_nhds
  have e1 := hT.eventually (hev.and (hc.eventually_ne hne))
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨h1, h2⟩, ht⟩ := (e1.and e2).exists
  exact h2 (h1 (by simp [hb₀]; exact ht.ne'))

/-- **The inversion relation** `Φ_b(z)Φ_b(−z) = e^{πi(b² + b⁻²)/12}·e^{πiz²}` for every `b`
with `Re b > 0` and `|Im z| < Re(b + 1/b)/2`. -/
theorem n34_inversion {b z : ℂ} {ε : ℝ} (hb : 0 < b.re) (hε : 0 < ε) (hεb : ε < π * b.re)
    (hεb' : ε < π * (b⁻¹).re) (hz : 2 * |z.im| < b.re + (b⁻¹).re) :
    cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) =
      cexp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * cexp (π * I * z ^ 2) := by
  have hbi := n34_inv_re_pos hb
  have low : ∀ b : ℂ, 0 < b.re → b.im < 0 → ε < π * b.re → ε < π * (b⁻¹).re →
      2 * |z.im| < b.re + (b⁻¹).re → cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) =
        cexp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * cexp (π * I * z ^ 2) := by
    intro b hb hi h1 h2 h3
    have h := n34_inversion_upper (b := b⁻¹) (n34_inv_re_pos hb) (n34_im_inv_pos hi) hε h2
      (by rwa [inv_inv]) (by rw [inv_inv, add_comm]; exact h3)
    rw [n34_fad_inv, n34_fad_inv, inv_pow, inv_inv, add_comm] at h
    exact h
  rcases lt_trichotomy b.im 0 with hi | hi | hi
  · exact low b hb hi hεb hεb' hz
  · -- real `b`: continuity in `b`
    set h : ℂ → ℂ := fun b ↦ cexp (n34_fad b z ε) * cexp (n34_fad b (-z) ε) -
      cexp (π * I * (b ^ 2 + (b ^ 2)⁻¹) / 12) * cexp (π * I * z ^ 2)
    have hb0 : b ≠ 0 := by rintro rfl; simp at hb
    have hmem : (b, z) ∈ n34_dom ε := ⟨hεb, hεb', hz⟩
    have hmem' : (b, -z) ∈ n34_dom ε := ⟨hεb, hεb', by simpa using hz⟩
    have hO := isOpen_n34_dom hε
    have hc1 : ContinuousAt (fun b ↦ n34_fad b z ε) b :=
      ((n34_differentiableOn_fad hε).continuousOn.continuousAt (hO.mem_nhds hmem)).comp
        (f := fun b : ℂ ↦ (b, z)) (by fun_prop)
    have hc2 : ContinuousAt (fun b ↦ n34_fad b (-z) ε) b :=
      ((n34_differentiableOn_fad hε).continuousOn.continuousAt (hO.mem_nhds hmem')).comp
        (f := fun b : ℂ ↦ (b, -z)) (by fun_prop)
    have hc3 : ContinuousAt (fun b : ℂ ↦ (b ^ 2)⁻¹) b :=
      (continuousAt_pow b 2).inv₀ (pow_ne_zero 2 hb0)
    have hc : ContinuousAt h b :=
      ((hc1.cexp).mul hc2.cexp).sub
        (((continuousAt_const.mul ((continuousAt_pow b 2).add hc3)).div_const _).cexp.mul
          continuousAt_const)
    have hev : ∀ᶠ b' in 𝓝 b, b'.im ≠ 0 → h b' = 0 := by
      have e0 : ∀ᶠ b' in 𝓝 b, 0 < b'.re :=
        continuousAt_const.eventually_lt continuous_re.continuousAt hb
      have e1 : ∀ᶠ b' in 𝓝 b, (b', z) ∈ n34_dom ε :=
        (by fun_prop : Continuous fun b' : ℂ ↦ (b', z)).continuousAt.preimage_mem_nhds
          (hO.mem_nhds hmem)
      filter_upwards [e0, e1] with b' h0 ⟨h1, h2, h3⟩ hne
      simp only [h, sub_eq_zero]
      rcases lt_or_gt_of_ne hne with hl | hl
      · exact low b' h0 hl h1 h2 h3
      · exact n34_inversion_upper h0 hl hε h1 h2 h3
    have := n34_zero_of_nonreal (h := h) hc hi hev
    exact sub_eq_zero.1 this
  · exact n34_inversion_upper hb hi hε hεb hεb' hz

/-- `e^{πi(x + 1/x)/12} = e^{−t/24 + π²/(6t)}` with `t = −2πix` (the variable `t` of v16). -/
lemma n34_exp_t {x : ℂ} (hx : x ≠ 0) :
    cexp (π * I * (x + x⁻¹) / 12) =
      cexp (-(-2 * π * I * x) / 24 + π ^ 2 / (6 * (-2 * π * I * x))) := by
  have hpi : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
  congr 1
  field_simp
  ring_nf
  rw [I_sq]
  ring

end MockTheta.N34
