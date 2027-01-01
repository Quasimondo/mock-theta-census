module

public import MockTheta.N76EP288
public import MockTheta.N52P268b
public import MockTheta.N69FP290
import Mathlib.Tactic

/-!
# v227 Lemma P289 (b), (c): the product formula on the whole strip `S_φ`

Variables: `w = û = u + π/2`. `S_φ = {w : 0 < A(w) < 2π}` with the oblique coordinate
`A(w) = Re w − Im w·cot φ` (`MockTheta.N52.n52_rot_A`), the open strip between `L₀ = e^{iφ}ℝ` and
`L₁ = 2π + e^{iφ}ℝ`. The continuations: `Li₂(e^{iw})` is `MockTheta.N69.n69_f_L` (the principal
value for `Im w ≥ 0`, `−Li₂(e^{−iw}) − π²/6 + (w − π)²/2` for `Im w < 0`), and
`(1 − e^{iw})^{−1/2}` is `n76_sq` (the principal value for `Im w ≥ 0`,
`e^{−i(w−π)/2}(1 − e^{−iw})^{−1/2}` for `Im w < 0`). Both are holomorphic on `S_φ`
(`n76_glue`: near the real points of `S_φ`, which lie in `0 < Re w < 2π`, the two pieces agree).
`𝔅_φ = MockTheta.N48.n48_fB τ φ`, holomorphic on `S_φ` (the proof of
`MockTheta.N52.n52_rot_B_diff` works on the whole strip). The formula is extended from `D_φ`
(`MockTheta.N52.n52_rot_P268_b`) to `S_φ` by the identity theorem.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V210 MockTheta.N48 MockTheta.N52 MockTheta.N69 MockTheta.V189

/-! ### The strip and the gluing -/

/-- `S_φ = {w : 0 < A(w) < 2π}`, the open strip between `L₀` and `L₁`. -/
def n76_Sphi (φ : ℝ) : Set ℂ := {w | 0 < n52_rot_A φ w ∧ n52_rot_A φ w < 2 * π}

/-- The vertical strip `|Re w − π| < π`. -/
def n76_W : Set ℂ := {w | |w.re - π| < π}

lemma n76_isOpen_W : IsOpen n76_W :=
  isOpen_lt (continuous_abs.comp (continuous_re.sub continuous_const)) continuous_const

lemma n76_convex_W : Convex ℝ n76_W := by
  have e : n76_W = {w : ℂ | 0 < w.re} ∩ {w | w.re < 2 * π} := by
    ext w; simp only [n76_W, mem_setOf_eq, mem_inter_iff, abs_lt]; constructor <;>
      rintro ⟨a, b⟩ <;> constructor <;> linarith
  rw [e]
  exact (convex_halfSpace_gt Complex.reLm.isLinear 0).inter
    (convex_halfSpace_lt Complex.reLm.isLinear _)

lemma n76_S_open_convex {φ : ℝ} : IsOpen (n76_Sphi φ) ∧ Convex ℝ (n76_Sphi φ) := by
  have hA := n52_rot_continuous_A φ
  have e : n76_Sphi φ = {w : ℂ | 0 < n52_rot_A φ w} ∩ {w | n52_rot_A φ w < 2 * π} := rfl
  rw [e]
  exact ⟨(isOpen_lt continuous_const hA).inter (isOpen_lt hA continuous_const),
    (convex_halfSpace_gt (n52_rot_isLinear_A φ) 0).inter
      (convex_halfSpace_lt (n52_rot_isLinear_A φ) _)⟩

lemma n76_S_real {φ : ℝ} {w : ℂ} (hw : w ∈ n76_Sphi φ) (h0 : w.im = 0) : w ∈ n76_W := by
  obtain ⟨h1, h2⟩ := hw
  simp only [n52_rot_A, h0, zero_mul, zero_div, sub_zero] at h1 h2
  simp only [n76_W, mem_setOf_eq, abs_lt]; constructor <;> linarith

lemma n76_D_sub_S {φ : ℝ} (hs : 0 < Real.sin φ) : n52_rot_Dphi φ ⊆ n76_Sphi φ := by
  intro w hw
  rw [n52_rot_Dphi_eq hs] at hw
  exact ⟨hw.2.2.1, hw.2.2.2⟩

lemma n76_D_sub_W {φ : ℝ} (hs : 0 < Real.sin φ) : n52_rot_Dphi φ ⊆ n76_W := by
  intro w hw
  rw [n52_rot_Dphi_eq hs] at hw
  simp only [n76_W, mem_setOf_eq, abs_lt]; constructor <;> linarith [hw.1, hw.2.1]

/-- Gluing: `F = f` on `S ∩ {Im ≥ 0}`, `F = g` on `{Im < 0}`, `f = g` on the vertical strip,
`f` holomorphic on `{Im > 0} ∪ W`, `g` on `{Im < 0} ∪ W`, and the real points of `S` in `W`. -/
lemma n76_glue {F f g : ℂ → ℂ} {S : Set ℂ} (hS : IsOpen S)
    (hf : DifferentiableOn ℂ f ({w | 0 < w.im} ∪ n76_W))
    (hg : DifferentiableOn ℂ g ({w | w.im < 0} ∪ n76_W)) (hfg : EqOn f g n76_W)
    (hF1 : ∀ w ∈ S, 0 ≤ w.im → F w = f w) (hF2 : ∀ w : ℂ, w.im < 0 → F w = g w)
    (hreal : ∀ w ∈ S, w.im = 0 → w ∈ n76_W) : DifferentiableOn ℂ F S := by
  have hup : IsOpen {w : ℂ | 0 < w.im} := isOpen_lt continuous_const continuous_im
  have hlo : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
  intro w hw
  rcases lt_trichotomy w.im 0 with h | h | h
  · have hd := hg.differentiableAt ((hlo.union n76_isOpen_W).mem_nhds (Or.inl h))
    have heq : F =ᶠ[𝓝 w] g := by
      filter_upwards [hlo.mem_nhds h] with v hv using hF2 v hv
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  · have hW := hreal w hw h
    have hd := hf.differentiableAt ((hup.union n76_isOpen_W).mem_nhds (Or.inr hW))
    have heq : F =ᶠ[𝓝 w] f := by
      filter_upwards [(hS.inter n76_isOpen_W).mem_nhds ⟨hw, hW⟩] with v hv
      by_cases hv0 : 0 ≤ v.im
      · exact hF1 v hv.1 hv0
      · rw [hF2 v (not_le.1 hv0), hfg hv.2]
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt
  · have hd := hf.differentiableAt ((hup.union n76_isOpen_W).mem_nhds (Or.inl h))
    have heq : F =ᶠ[𝓝 w] f := by
      filter_upwards [(hS.inter hup).mem_nhds ⟨hw, h⟩] with v hv using hF1 v hv.1 hv.2.le
    exact (hd.congr_of_eventuallyEq heq).differentiableWithinAt

/-! ### The slit conditions -/

lemma n76_memU_pos {w : ℂ} (hw : w ∈ {w : ℂ | 0 < w.im} ∪ n76_W) : cexp (I * w) ∈ Uslit := by
  rcases hw with h | h
  · exact n69_f_mem_of_im_pos h
  · exact n69_f_mem_of_strip h

lemma n76_memU_neg {w : ℂ} (hw : w ∈ {w : ℂ | w.im < 0} ∪ n76_W) :
    cexp (-(I * w)) ∈ Uslit := by
  rcases hw with h | h
  · exact n69_f_mem_of_im_neg h
  · have h2 : |(2 * π - w).re - π| < π := by
      have : (2 * π - w).re = 2 * π - w.re := by simp
      rw [this, show 2 * π - w.re - π = -(w.re - π) by ring, abs_neg]; exact h
    have := n69_f_mem_of_strip h2
    rwa [show I * (2 * π - w) = -(I * w) + 2 * π * I by ring, Complex.exp_add,
      Complex.exp_two_pi_mul_I, mul_one] at this

/-! ### The continued `(1 − e^{iw})^{−1/2}` -/

/-- `(1 − e^{iw})^{−1/2}`, principal. -/
def n76_sqA (w : ℂ) : ℂ := (1 - cexp (I * w)) ^ (-1 / 2 : ℂ)

/-- `e^{−i(w−π)/2}(1 − e^{−iw})^{−1/2}`, principal. -/
def n76_sqB (w : ℂ) : ℂ := cexp (-(I * (w - π)) / 2) * (1 - cexp (-(I * w))) ^ (-1 / 2 : ℂ)

/-- The continuation of `(1 − e^{iw})^{−1/2}` of Lemma P289 (b). -/
def n76_sq (w : ℂ) : ℂ := if 0 ≤ w.im then n76_sqA w else n76_sqB w

lemma n76_sqA_diff : DifferentiableOn ℂ n76_sqA ({w | 0 < w.im} ∪ n76_W) := fun w hw ↦ by
  have h : 1 - cexp (I * w) ∈ slitPlane := n76_memU_pos hw
  exact (((by fun_prop : DifferentiableAt ℂ (fun w ↦ 1 - cexp (I * w)) w).cpow_const h)
    ).differentiableWithinAt

lemma n76_sqB_diff : DifferentiableOn ℂ n76_sqB ({w | w.im < 0} ∪ n76_W) := fun w hw ↦ by
  have h : 1 - cexp (-(I * w)) ∈ slitPlane := n76_memU_neg hw
  exact ((by fun_prop : DifferentiableAt ℂ (fun w ↦ cexp (-(I * (w - π)) / 2)) w).mul
    ((by fun_prop : DifferentiableAt ℂ (fun w ↦ 1 - cexp (-(I * w))) w).cpow_const h)
    ).differentiableWithinAt

lemma n76_sq_neg_half {x : ℂ} (hx : x ≠ 0) : (x ^ (-1 / 2 : ℂ)) ^ 2 = x⁻¹ := by
  rw [← cpow_nat_mul]; norm_num; exact cpow_neg_one x

lemma n76_sqA_eq_sqB : EqOn n76_sqA n76_sqB n76_W := by
  have hne1 : ∀ w ∈ n76_W, 1 - cexp (I * w) ≠ 0 := fun w hw h ↦ by
    have := slitPlane_ne_zero (n76_memU_pos (Or.inr hw)); exact this h
  have hne2 : ∀ w ∈ n76_W, 1 - cexp (-(I * w)) ≠ 0 := fun w hw h ↦ by
    have := slitPlane_ne_zero (n76_memU_neg (Or.inr hw)); exact this h
  have hB : ∀ w ∈ n76_W, n76_sqB w ≠ 0 := fun w hw ↦ by
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    intro h; exact hne2 w hw ((cpow_eq_zero_iff _ _).1 h).1
  have hsq : EqOn (n76_sqA ^ 2) (n76_sqB ^ 2) n76_W := fun w hw ↦ by
    simp only [Pi.pow_apply, n76_sqA, n76_sqB, mul_pow, n76_sq_neg_half (hne1 w hw),
      n76_sq_neg_half (hne2 w hw), ← Complex.exp_nat_mul]
    have hpi : cexp ((2 : ℕ) * (-(I * (w - π)) / 2)) = -cexp (-(I * w)) := by
      rw [show ((2 : ℕ) : ℂ) * (-(I * (w - π)) / 2) = -(I * w) + π * I by push_cast; ring,
        Complex.exp_add, Complex.exp_pi_mul_I]; ring
    rw [hpi]
    have hab : cexp (I * w) * cexp (-(I * w)) = 1 := by
      rw [← Complex.exp_add]; simp
    have h1 := hne1 w hw
    have h2 := hne2 w hw
    field_simp
    linear_combination (-1 : ℂ) * hab
  rcases n76_convex_W.isPreconnected.eq_or_eq_neg_of_sq_eq
    (n76_sqA_diff.continuousOn.mono subset_union_right)
    (n76_sqB_diff.continuousOn.mono subset_union_right) hsq (fun hw ↦ hB _ hw) with h | h
  · exact h
  · exfalso
    have hπ : (π : ℂ) ∈ n76_W := by
      simp only [n76_W, mem_setOf_eq, ofReal_re, sub_self, abs_zero]; exact Real.pi_pos
    have h1 := h hπ
    have eA : n76_sqA π = 2 ^ (-1 / 2 : ℂ) := by
      rw [n76_sqA, mul_comm, Complex.exp_pi_mul_I]; norm_num
    have eB : n76_sqB π = 2 ^ (-1 / 2 : ℂ) := by
      rw [n76_sqB, sub_self, mul_zero, neg_zero, zero_div, Complex.exp_zero, one_mul,
        show -(I * π) = -(π * I) by ring, n76_exp_neg_pi_I]; norm_num
    rw [Pi.neg_apply, eA, eB] at h1
    have h2 : (2 : ℂ) ^ (-1 / 2 : ℂ) ≠ 0 := by
      intro h0; have := ((cpow_eq_zero_iff _ _).1 h0).1; norm_num at this
    exact h2 (by linear_combination h1 / 2)

lemma n76_sq_diff {φ : ℝ} : DifferentiableOn ℂ n76_sq (n76_Sphi φ) :=
  n76_glue n76_S_open_convex.1 n76_sqA_diff n76_sqB_diff n76_sqA_eq_sqB
    (fun w _ h ↦ by simp [n76_sq, h]) (fun w h ↦ by simp [n76_sq, not_le.2 h])
    (fun w hw h ↦ n76_S_real hw h)

lemma n76_sq_eq_W {w : ℂ} (hw : w ∈ n76_W) : n76_sq w = (1 - cexp (I * w)) ^ (-1 / 2 : ℂ) := by
  by_cases h : 0 ≤ w.im
  · simp [n76_sq, h, n76_sqA]
  · simp only [n76_sq, h, if_false]; rw [← n76_sqA_eq_sqB hw, n76_sqA]

/-! ### The continued `Li₂(e^{iw})` -/

lemma n76_A1_diff : DifferentiableOn ℂ n69_f_A1 ({w | 0 < w.im} ∪ n76_W) := fun w hw ↦
  (n69_f_hasDerivAt_A1 (n76_memU_pos hw)).differentiableAt.differentiableWithinAt

lemma n76_A2_diff : DifferentiableOn ℂ n69_f_A2 ({w | w.im < 0} ∪ n76_W) := fun w hw ↦
  (n69_f_hasDerivAt_A2 (n76_memU_neg hw)).differentiableAt.differentiableWithinAt

lemma n76_L_diff {φ : ℝ} : DifferentiableOn ℂ n69_f_L (n76_Sphi φ) :=
  n76_glue n76_S_open_convex.1 n76_A1_diff n76_A2_diff (fun w hw ↦ (n69_f_reflect hw).1.symm)
    (fun w hw h ↦ by
      rcases h.lt_or_eq with h' | h'
      · exact (n69_f_eq1 (Or.inl h) (n69_f_mem_of_im_pos h')).1
      · have hW := n76_S_real hw h'.symm
        exact (n69_f_eq1 (Or.inl h) (n69_f_mem_of_strip hW)).1)
    (fun w h ↦ (n69_f_eq2 h).1) (fun w hw h ↦ n76_S_real hw h)

lemma n76_L_eq_W {w : ℂ} (hw : w ∈ n76_W) : n69_f_L w = Li2c (cexp (I * w)) :=
  (n69_f_eq1 (Or.inr hw) (n69_f_mem_of_strip hw)).1

/-! ### `𝔅_φ` on `S_φ` -/

lemma n76_U_of_S {φ : ℝ} (hs : 0 < Real.sin φ) {w : ℂ} (hw : w ∈ n76_Sphi φ) :
    ∃ ℓ > 0, w ∈ n52_rot_U φ ℓ := by
  obtain ⟨h1, h2⟩ := hw
  refine ⟨min (Real.sin φ * n52_rot_A φ w) (Real.sin φ * (2 * π - n52_rot_A φ w)) / 2, ?_,
    ?_, ?_⟩
  · have : 0 < 2 * π - n52_rot_A φ w := by linarith
    positivity
  · have := min_le_left (Real.sin φ * n52_rot_A φ w) (Real.sin φ * (2 * π - n52_rot_A φ w))
    have : 0 < Real.sin φ * n52_rot_A φ w := by positivity
    linarith
  · have := min_le_right (Real.sin φ * n52_rot_A φ w) (Real.sin φ * (2 * π - n52_rot_A φ w))
    have : 0 < Real.sin φ * (2 * π - n52_rot_A φ w) := mul_pos hs (by linarith)
    linarith

/-- `𝔅_φ` is holomorphic on the whole strip `S_φ`. -/
theorem n76_B_diff {ρ φ : ℝ} (hρ : 0 < ρ) (hs : 0 < Real.sin φ) :
    DifferentiableOn ℂ (n48_fB (ρ * cexp (φ * I)) φ) (n76_Sphi φ) := by
  intro u hu
  obtain ⟨ℓ, hℓ, huU⟩ := n76_U_of_S hs hu
  have hU := n52_rot_isOpen_U φ ℓ
  have hd := (n52_rot_Lray_diff hρ hs hℓ).differentiableAt (hU.mem_nhds huU)
  have heq : (fun v ↦ cexp (n52_rot_Lray (ρ * cexp (φ * I)) φ v)) =ᶠ[𝓝 u]
      n48_fB (ρ * cexp (φ * I)) φ := by
    filter_upwards [hU.mem_nhds huU] with v hv
    exact (n52_rot_B_eq_exp hρ hℓ (n52_rot_line_of_U hs hv)).symm
  exact (hd.cexp.congr_of_eventuallyEq heq.symm).differentiableWithinAt


/-! ### The formula on `S_φ` -/

lemma n76_exp_I_ne_one {φ : ℝ} {w : ℂ} (hw : w ∈ n76_Sphi φ) : cexp (I * w) ≠ 1 := by
  intro h
  rw [show I * w = w * I by ring, Complex.exp_eq_one_iff] at h
  obtain ⟨k, hk⟩ := h
  have hw' : w = 2 * π * k := by
    have hI : (I : ℂ) ≠ 0 := I_ne_zero
    apply mul_right_cancel₀ hI; rw [hk]; ring
  obtain ⟨h1, h2⟩ := hw
  have hA : n52_rot_A φ w = 2 * π * k := by
    rw [hw']; simp [n52_rot_A]
  rw [hA] at h1 h2
  have hpi := Real.pi_pos
  have h3 : (0 : ℝ) < k := by
    by_contra h; push Not at h; nlinarith
  have h4 : (k : ℝ) < 1 := by
    by_contra h; push Not at h; nlinarith
  have h5 : (0 : ℤ) < k := by exact_mod_cast h3
  have h6 : k < (1 : ℤ) := by exact_mod_cast h4
  omega

/-- On `{Im > 0} ∪ W` the continuation is `A1`, its derivative `D1`. -/
lemma n76_L_eqOn_up : ∀ v ∈ ({w : ℂ | 0 < w.im} ∪ n76_W),
    n69_f_L v = n69_f_A1 v ∧ n69_f_D v = n69_f_D1 v := fun v hv ↦ by
  rcases hv with h | h
  · exact n69_f_eq1 (Or.inl h.le) (n69_f_mem_of_im_pos h)
  · exact n69_f_eq1 (Or.inr h) (n69_f_mem_of_strip h)

lemma n76_hasDerivAt_L_D {φ : ℝ} {w : ℂ} (hw : w ∈ n76_Sphi φ) :
    HasDerivAt n69_f_L (n69_f_D w) w ∧ HasDerivAt n69_f_D (n69_f_S w) w := by
  have hup : IsOpen ({w : ℂ | 0 < w.im} ∪ n76_W) :=
    (isOpen_lt continuous_const continuous_im).union n76_isOpen_W
  have hlo : IsOpen {w : ℂ | w.im < 0} := isOpen_lt continuous_im continuous_const
  by_cases h : w.im < 0
  · have hz := n69_f_mem_of_im_neg h
    have hz1 : cexp (I * w) ≠ 1 := n76_exp_I_ne_one hw
    have e1 : n69_f_L =ᶠ[𝓝 w] n69_f_A2 := by
      filter_upwards [hlo.mem_nhds h] with v hv using (n69_f_eq2 hv).1
    have e2 : n69_f_D =ᶠ[𝓝 w] n69_f_D2 := by
      filter_upwards [hlo.mem_nhds h] with v hv using (n69_f_eq2 hv).2
    rw [(n69_f_eq2 h).2]
    exact ⟨(n69_f_hasDerivAt_A2 hz).congr_of_eventuallyEq e1,
      (n69_f_hasDerivAt_D2 hz hz1).congr_of_eventuallyEq e2⟩
  · push Not at h
    have hmem : w ∈ ({w : ℂ | 0 < w.im} ∪ n76_W) := by
      rcases h.lt_or_eq with h' | h'
      · exact Or.inl h'
      · exact Or.inr (n76_S_real hw h'.symm)
    have hz := n76_memU_pos hmem
    have e1 : n69_f_L =ᶠ[𝓝 w] n69_f_A1 := by
      filter_upwards [hup.mem_nhds hmem] with v hv using (n76_L_eqOn_up v hv).1
    have e2 : n69_f_D =ᶠ[𝓝 w] n69_f_D1 := by
      filter_upwards [hup.mem_nhds hmem] with v hv using (n76_L_eqOn_up v hv).2
    rw [(n76_L_eqOn_up w hmem).2]
    exact ⟨(n69_f_hasDerivAt_A1 hz).congr_of_eventuallyEq e1,
      (n69_f_hasDerivAt_D1 hz).congr_of_eventuallyEq e2⟩

lemma n76_exp_half_pi_I : cexp (π / 2 * I) = I := by
  rw [show (π : ℂ) / 2 * I = (π / 2 : ℝ) * I by push_cast; ring, Complex.exp_mul_I]
  simp [← ofReal_cos, ← ofReal_sin]

lemma n76_I_exp (u : ℂ) : I * cexp (I * u) = cexp (I * (u + π / 2)) := by
  rw [show I * (u + π / 2) = I * u + π / 2 * I by ring, Complex.exp_add, n76_exp_half_pi_I]
  ring

/-- **Lemma P289 (b)** of v227: for `τ = ρe^{iφ}`, `0 < φ < π/2`, `𝔅_φ` is analytic on the strip
`S_φ`; `Li₂(e^{iû})` and `(1 − e^{iû})^{−1/2}` continue analytically from `D_φ` to `S_φ`, are the
principal values for `Im û ≥ 0` and given by the inversion formulas for `Im û < 0`; with them
`(z̃₀; p²)_∞ = (z; Q)_∞(1 − z)^{−1/2}e^{Li₂(z)/(2τ)}𝔅_φ(û)` on `S_φ`, hence
`𝔑(u) = e^{iu/2}(1 − z)^{−1/2}𝔅_φ(û)e^{Ψ(u)/τ}`, and `Ψ″(u) = −1/2 − (1/2)(1 − e^{iû})^{−1}`.

Scope: `S_φ = n76_Sphi φ` (`0 < A(û) < 2π` in the oblique coordinate `A = n52_rot_A φ`),
`𝔅_φ = n48_fB τ φ`, the continued `Li₂(e^{iû})` is `n69_f_L û` (Lemma P290 of v227), the continued
root is `n76_sq`, `Li₂ = Li2c` (principal branch on `ℂ ∖ [1, ∞)`), `Ψ = n69_f_Psi`,
`Ψ′(u) = n69_f_dPsi û`. The product formula is stated multiplied out (`(z; Q)_∞` on the right) and
needs no condition; the formula for `𝔑 = n76_N`, defined as a quotient, is stated where
`(z; Q)_∞ ≠ 0` (its zeros in `S_φ` are removable singularities of `𝔑`, part (a), not formalised).
"Single-valued" for `Ψ″` is the derivative formula on `S_φ`.

[formalises: v227 Lemma P289 (b)] -/
theorem n76_P289b {ρ φ : ℝ} (hρ : 0 < ρ) (hφ0 : 0 < φ) (hφ1 : φ < π / 2) :
    DifferentiableOn ℂ (n48_fB (ρ * cexp (φ * I)) φ) (n76_Sphi φ) ∧
    DifferentiableOn ℂ n69_f_L (n76_Sphi φ) ∧ DifferentiableOn ℂ n76_sq (n76_Sphi φ) ∧
    (∀ w ∈ n52_rot_Dphi φ,
      n69_f_L w = Li2c (cexp (I * w)) ∧ n76_sq w = (1 - cexp (I * w)) ^ (-1 / 2 : ℂ)) ∧
    (∀ w ∈ n76_Sphi φ, 0 ≤ w.im →
      n69_f_L w = Li2c (cexp (I * w)) ∧ n76_sq w = (1 - cexp (I * w)) ^ (-1 / 2 : ℂ)) ∧
    (∀ w : ℂ, w.im < 0 →
      n69_f_L w = -Li2c (cexp (-(I * w))) - (π : ℂ) ^ 2 / 6 + (w - π) ^ 2 / 2 ∧
      n76_sq w = cexp (-(I * (w - π)) / 2) * (1 - cexp (-(I * w))) ^ (-1 / 2 : ℂ)) ∧
    (∀ w ∈ n76_Sphi φ,
      qPochhammerInf (n52_rot_zt (ρ * cexp (φ * I)) w 0)
          (cexp (-(2 * π ^ 2) / (ρ * cexp (φ * I)))) =
        qPochhammerInf (cexp (I * w)) (cexp (-2 * (ρ * cexp (φ * I)))) * n76_sq w *
          cexp (n69_f_L w / (2 * (ρ * cexp (φ * I)))) * n48_fB (ρ * cexp (φ * I)) φ w) ∧
    (∀ u : ℂ, u + π / 2 ∈ n76_Sphi φ →
      qPochhammerInf (I * cexp (I * u)) (cexp (-2 * (ρ * cexp (φ * I)))) ≠ 0 →
      n76_N (ρ * cexp (φ * I)) u = cexp (I * u / 2) * n76_sq (u + π / 2) *
        n48_fB (ρ * cexp (φ * I)) φ (u + π / 2) * cexp (n69_f_Psi u / (ρ * cexp (φ * I)))) ∧
    (∀ u : ℂ, u + π / 2 ∈ n76_Sphi φ →
      HasDerivAt n69_f_Psi (n69_f_dPsi (u + π / 2)) u ∧
      HasDerivAt (fun v ↦ n69_f_dPsi (v + π / 2))
        (-1 / 2 - 1 / 2 * (1 - cexp (I * (u + π / 2)))⁻¹) u) := by
  have hpi := Real.pi_pos
  have hs : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ0 (by linarith)
  have hc : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo ⟨by linarith, hφ1⟩
  set τ : ℂ := ρ * cexp (φ * I) with hτ
  have hτ0 : τ ≠ 0 := mul_ne_zero (ofReal_ne_zero.2 hρ.ne') (Complex.exp_ne_zero _)
  set p := cexp (-(2 * π ^ 2) / τ) with hp_def
  have hp : ‖p‖ < 1 := n52_rot_norm_p hρ hc
  have hQ : ‖cexp (-2 * τ)‖ < 1 := norm_Q_lt (n52_rot_tau_re hρ hc)
  obtain ⟨hSo, hSc⟩ := n76_S_open_convex (φ := φ)
  have hB := n76_B_diff hρ hs
  have hDW := n76_D_sub_W hs
  have hprin : ∀ w ∈ n52_rot_Dphi φ,
      n69_f_L w = Li2c (cexp (I * w)) ∧ n76_sq w = (1 - cexp (I * w)) ^ (-1 / 2 : ℂ) :=
    fun w hw ↦ ⟨n76_L_eq_W (hDW hw), n76_sq_eq_W (hDW hw)⟩
  -- the identity theorem
  set L : ℂ → ℂ := fun w ↦ qPochhammerInf (n52_rot_zt τ w 0) p with hL
  set R : ℂ → ℂ := fun w ↦ qPochhammerInf (cexp (I * w)) (cexp (-2 * τ)) * n76_sq w *
    cexp (n69_f_L w / (2 * τ)) * n48_fB τ φ w with hR
  have hLd : DifferentiableOn ℂ L (n76_Sphi φ) := by
    have : Differentiable ℂ fun w ↦ n52_rot_zt τ w 0 := by unfold n52_rot_zt; fun_prop
    exact ((QSeries.Analytic.differentiable_qPochhammerInf hp).comp this).differentiableOn
  have hRd : DifferentiableOn ℂ R (n76_Sphi φ) := by
    have h1 : Differentiable ℂ fun w ↦ qPochhammerInf (cexp (I * w)) (cexp (-2 * τ)) :=
      (QSeries.Analytic.differentiable_qPochhammerInf hQ).comp (by fun_prop)
    exact ((h1.differentiableOn.mul n76_sq_diff).mul
      ((n76_L_diff.div_const _).cexp)).mul hB
  obtain ⟨hDo, -⟩ := n52_rot_Dphi_open_convex hs
  set u₀ : ℂ := 0 + ((π / 2 : ℝ) : ℂ) + ((1 : ℝ) : ℂ) * cexp (φ * I) with hu₀
  have hu₀D : u₀ ∈ n52_rot_Dphi φ := by
    rw [n52_rot_Dphi_eq hs]
    have hA : n52_rot_A φ u₀ = π / 2 := by
      rw [hu₀, n52_rot_A_add hs.ne']; simp [n52_rot_A]
    have hre : u₀.re = π / 2 + Real.cos φ := by
      simp [hu₀, exp_ofReal_mul_I_re]
    have hc1 := Real.cos_le_one φ
    have := Real.pi_gt_three
    refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [hre]; rw [hre]; rw [hA]; rw [hA]] <;> nlinarith
  have hev : L =ᶠ[𝓝 u₀] R := by
    filter_upwards [hDo.mem_nhds hu₀D] with w hw
    have h := ((n52_rot_P268_b hρ hφ0 hφ1).2 w hw).2.1
    simp only [hL, hR]
    rw [h, (hprin w hw).1, (hprin w hw).2]
  have heq := (hLd.analyticOnNhd hSo).eqOn_of_preconnected_of_eventuallyEq
    (hRd.analyticOnNhd hSo) hSc.isPreconnected (n76_D_sub_S hs hu₀D) hev
  refine ⟨hB, n76_L_diff, n76_sq_diff, hprin, fun w hw h ↦ ?_, fun w h ↦ ?_, fun w hw ↦ heq hw,
    fun u hu hP ↦ ?_, fun u hu ↦ ?_⟩
  · rcases h.lt_or_eq with h' | h'
    · refine ⟨(n69_f_eq1 (Or.inl h) (n69_f_mem_of_im_pos h')).1, by simp [n76_sq, h, n76_sqA]⟩
    · have hW := n76_S_real hw h'.symm
      exact ⟨n76_L_eq_W hW, n76_sq_eq_W hW⟩
  · exact ⟨(n69_f_eq2 h).1, by simp [n76_sq, not_le.2 h, n76_sqB]⟩
  · -- the formula for `𝔑`
    have h := heq hu
    simp only [hL, hR] at h
    have hzt : n76_zt τ u = n52_rot_zt τ (u + π / 2) 0 := by
      simp only [n76_zt, n52_rot_zt]; push_cast; ring_nf
    have hP' : qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * τ)) ≠ 0 := by
      rwa [← n76_I_exp]
    simp only [n76_N, n76_M, n76_ic]
    rw [n76_I_exp, hzt, show n76_p2 τ = p from rfl, h]
    have hz0 : n52_rot_zt τ (u + π / 2) 0 ≠ 0 := Complex.exp_ne_zero _
    have hexp : cexp (-u ^ 2 / (2 * τ)) * cexp (n69_f_L (u + π / 2) / (2 * τ)) /
        n52_rot_zt τ (u + π / 2) 0 = cexp (n69_f_Psi u / τ) := by
      rw [div_eq_mul_inv, n52_rot_zt, ← Complex.exp_neg, ← Complex.exp_add,
        ← Complex.exp_add, n69_f_Psi]
      congr 1; push_cast; field_simp; ring
    calc _ = (cexp (-u ^ 2 / (2 * τ)) * cexp (n69_f_L (u + π / 2) / (2 * τ)) /
          n52_rot_zt τ (u + π / 2) 0) * (cexp (I * u / 2) * n76_sq (u + π / 2) *
          n48_fB τ φ (u + π / 2)) * (qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * τ)) /
          qPochhammerInf (cexp (I * (u + π / 2))) (cexp (-2 * τ))) := by ring
      _ = _ := by rw [div_self hP', mul_one, hexp]; ring
  · -- `Ψ″`
    obtain ⟨h1, h2⟩ := n76_hasDerivAt_L_D hu
    have hshift : HasDerivAt (fun v : ℂ ↦ v + π / 2) 1 u := (hasDerivAt_id u).add_const _
    have hL' := h1.comp u hshift
    have hD' := h2.comp u hshift
    simp only [mul_one] at hL' hD'
    have hne : 1 - cexp (I * (u + π / 2)) ≠ 0 := sub_ne_zero.2 (n76_exp_I_ne_one hu).symm
    constructor
    · have := ((((hasDerivAt_pow 2 u).neg.div_const 2).add (hL'.div_const 2)).add
        (hshift.const_mul (π : ℂ)))
      refine HasDerivAt.congr_deriv (f := n69_f_Psi) this ?_
      simp only [n69_f_dPsi]; push_cast; ring
    · have := (((hshift.sub_const ((π : ℂ) / 2)).neg.add (hD'.div_const 2)).add_const (π : ℂ))
      refine HasDerivAt.congr_deriv (f := fun v ↦ n69_f_dPsi (v + π / 2)) this ?_
      simp only [n69_f_S]
      generalize cexp (I * (u + π / 2)) = e at hne ⊢
      field_simp
      ring

end MockTheta.N76
