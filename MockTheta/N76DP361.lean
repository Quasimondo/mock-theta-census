module

public import MockTheta.N76DLine
public import MockTheta.N76DP364
public import MockTheta.N53V280A
public import MockTheta.N49B
public import QSeries.Analytic.TaylorBall
import Mathlib.Tactic

/-!
# v266 Lemma P361: the height above the strip, the angle of the height, the directions at `w₀`

Notation of v266 §0: `x = |x|e^{iε}`, `t = −2πix`, `0 < a < 1`, `V = N53.n53_V a`
(`V(w) = −w²/2 − 2πi(a−1)w + Li₂(−e^w)`), `w₀ = N53.n53_w0 a = Log W₀`, `p = n21_p x`,
`1/Φ_b(w) = n29_Psi x (1/2) (w/(2πb))` (the continuation), and

  `E_ε(w) = Re(i·e^{−iε}·(V(w) − V(w₀)))`, `E₀ = −(Im V − Im V(w₀)) = −N53.n53_vc_D a`,
  `E₉₀ = Re V − Re V(w₀) = N53.n53_vc_R a`, `Q = {E₀ < 0} ∩ {E₉₀ < 0}`.

* `n76_P361_i`: (i) for `π ≤ Im w ≤ 3π`: `|1/Φ_b(w)| ≤ e^{63π}(1 + |p·e^{w/x}|)·|e^{Li₂(−e^w)/t}|`,
  `|p·e^{w/x}| = e^{Re(e^{−iε}(w − iπ))/|x|}`, which is `≤ 1` iff `Re(e^{−iε}(w − iπ)) ≤ 0`;
* `n76_P361_ii`: (ii) `E_ε = cos ε·E₀ + sin ε·E₉₀`, and on a contour in `Q` outside the wedge
  `E_ε ≤ cos ε·E₀`, the extra term of (i) vanishes, and (L1) carries over;
* `n76_P361_iii`: (iii) the directions `s` at `w₀` that point into `Q` are those with
  `90° < arg(V″(w₀)s²) < 180°`: two opposite sectors of opening 45°;
* `n76_lemmaP361` (tagged).
-/

@[expose] public section

open Complex Set Filter Topology Metric QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.Z9 MockTheta.N21 MockTheta.N29 MockTheta.N46 MockTheta.N49
  MockTheta.N53

/-! ### (i) One step of the functional equation above the strip -/

/-- `|p·e^{w/x}| = e^{Re(e^{−iε}(w − iπ))/|x|}`. -/
lemma n76_norm_pw {x : ℂ} (hx0 : x ≠ 0) (w : ℂ) :
    ‖n21_p x * cexp (w / x)‖ =
      Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hn0 : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [n21_p_eq, ← Complex.exp_add, Complex.norm_exp]
  congr 1
  have e : -(π * I / x) + w / x =
      cexp (-((arg x : ℂ) * I)) * (w - π * I) / ((‖x‖ : ℝ) : ℂ) := by
    conv_lhs => rw [n76_x_polar x]
    have hE := Complex.exp_ne_zero ((arg x : ℂ) * I)
    rw [Complex.exp_neg]
    field_simp
    ring
  rw [e, Complex.div_ofReal_re]

/-- `Ψ = T₁` for `π ≤ Im w ≤ 3π`. -/
lemma n76_Psi_T1 {x : ℂ} (hxr : 0 < x.re) (hcx : 1 / 2 < (x⁻¹).re) {w : ℂ} (hw1 : π ≤ w.im)
    (hw3 : w.im ≤ 3 * π) :
    n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) = n29_T x (1 / 2) w 1 := by
  have hpi := Real.pi_pos
  have hb := n29_b_ne hxr
  have hp0 : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hw' : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  rw [n29_Psi, hw']
  rcases hw3.lt_or_eq with h3 | h3
  · have e1 : 1 / 2 ≤ w.im / (2 * π) := by rw [le_div_iff₀ (by positivity)]; linarith
    have e2 : w.im / (2 * π) < 3 / 2 := by rw [div_lt_iff₀ (by positivity)]; linarith
    have hN : n29_N w = 1 := by
      rw [n29_N, Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    rw [hN]
  · have hN : n29_N w = 1 + 1 := by
      rw [n29_N, Int.floor_eq_iff, h3]
      push_cast
      have e : 3 * π / (2 * π) + 1 / 2 = 2 := by field_simp; norm_num
      rw [e]; norm_num
    rw [hN]
    exact n29_T_succ hxr (by norm_num) (by norm_num) hcx (by
      push_cast; rw [h3]; ring_nf; simp only [abs_zero]; positivity)

/-- **Lemma P361 (i).** -/
theorem n76_P361_i {x : ℂ} (hx0 : x ≠ 0) (hx4 : ‖x‖ ≤ 1 / 4) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ π / 3) {w : ℂ} (hw1 : π ≤ w.im) (hw3 : w.im ≤ 3 * π) :
    ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
      Real.exp (63 * π) * (1 + ‖n21_p x * cexp (w / x)‖) *
        ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
    ‖n21_p x * cexp (w / x)‖ =
      Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖) ∧
    (‖n21_p x * cexp (w / x)‖ ≤ 1 ↔ (cexp (-((arg x : ℂ) * I)) * (w - π * I)).re ≤ 0) ∧
    1 + ‖n21_p x * cexp (w / x)‖ ≤
      2 * Real.exp (max 0 ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re) / ‖x‖) := by
  have hpi := Real.pi_pos
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  obtain ⟨hcone, hxr, hcx, -, -⟩ := n76_xfacts hx0 hx4 harg0 harg
  have hpw := n76_norm_pw hx0 w
  set y := (cexp (-((arg x : ℂ) * I)) * (w - π * I)).re
  refine ⟨?_, hpw, ?_, ?_⟩
  · rw [n76_Psi_T1 hxr hcx hw1 hw3, n29_T, n29_P, if_pos (by norm_num)]
    simp only [Int.toNat_one, Finset.range_one, Finset.prod_singleton, Int.cast_one, mul_one,
      Nat.cast_zero, Int.cast_zero, mul_zero, sub_zero]
    have hf : n29_f x w 0 = 1 + n21_p x * cexp (w / x) := by
      rw [n29_f, n21_p_eq, ← Complex.exp_add]
      congr 2
      push_cast
      ring
    have hB := n49_lemmaB_i_cone hx0 hx4 hcone (w := w - 2 * π * I) (by
      rw [show (w - 2 * π * I).im = w.im - 2 * π by simp]
      rw [abs_le]; constructor <;> linarith)
    have hexp : cexp (w - 2 * π * I) = cexp w := by
      rw [Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one]
    rw [hexp] at hB
    rw [norm_mul, hf]
    calc ‖cexp (-fadInt x (w - 2 * π * I) (1 / 2))‖ * ‖1 + n21_p x * cexp (w / x)‖ ≤
        (Real.exp (63 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) *
          (1 + ‖n21_p x * cexp (w / x)‖) := by
          refine mul_le_mul hB ?_ (norm_nonneg _) (by positivity)
          exact (norm_add_le _ _).trans (by rw [norm_one])
      _ = _ := by ring
  · rw [hpw, Real.exp_le_one_iff, div_nonpos_iff]
    constructor
    · rintro (⟨-, h⟩ | ⟨h, -⟩)
      · linarith
      · exact h
    · intro h; exact Or.inr ⟨h, hn.le⟩
  · rw [hpw]
    have h1 : Real.exp (y / ‖x‖) ≤ Real.exp (max 0 y / ‖x‖) :=
      Real.exp_le_exp.2 (div_le_div_of_nonneg_right (le_max_right _ _) hn.le)
    have h2 : 1 ≤ Real.exp (max 0 y / ‖x‖) :=
      Real.one_le_exp (div_nonneg (le_max_left _ _) hn.le)
    linarith

/-! ### (ii) The height at the angle `ε` -/

/-- `E_ε(w) = Re(i·e^{−iε}·(V(w) − V(w₀)))`. -/
def n76_Eh (a ε : ℝ) (w : ℂ) : ℝ :=
  (I * cexp (-((ε : ℂ) * I)) * (n53_V a w - n53_V a (n53_w0 a))).re

/-- `E_ε = cos ε·E₀ + sin ε·E₉₀`, `E₀ = −D`, `E₉₀ = R`. -/
lemma n76_Eh_eq (a ε : ℝ) (w : ℂ) :
    n76_Eh a ε w = Real.cos ε * (-n53_vc_D a w) + Real.sin ε * n53_vc_R a w := by
  rw [n76_Eh, n76_E_eq, n76_im_rot, n53_vc_D, n53_vc_R, n53_Vol]
  simp only [Complex.sub_im, Complex.sub_re]
  ring

lemma n76_w0_im_lt {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : (n53_w0 a).im < π := by
  rw [n53_w0, Complex.log_im]
  have hW := n46_W_im_pos h0 h1
  rcases (arg_le_pi (n46_W a)).lt_or_eq with h | h
  · exact h
  · exfalso
    rw [arg_eq_pi_iff] at h
    linarith [h.2]

/-- Outside the wedge `{Im w > π, 0 < arg(w − iπ) < 90° + ε_max}`, above the strip:
`Re(e^{−iε}(w − iπ)) ≤ 0` for `0 ≤ ε ≤ ε_max ≤ 90°`. -/
lemma n76_wedge {w : ℂ} {ε εmax : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ εmax) (hm : εmax ≤ π / 2)
    (hw : π < w.im) (hwe : ¬ (0 < arg (w - π * I) ∧ arg (w - π * I) < π / 2 + εmax)) :
    (cexp (-((ε : ℂ) * I)) * (w - π * I)).re ≤ 0 := by
  have hpi := Real.pi_pos
  set z := w - π * I
  have hzi : 0 < z.im := by simp [z]; linarith
  have hz0 : z ≠ 0 := fun h ↦ by rw [h, zero_im] at hzi; exact lt_irrefl _ hzi
  have harg0 : 0 < arg z := by
    rcases (arg_nonneg_iff.2 hzi.le).lt_or_eq with h | h
    · exact h
    · exfalso; rw [eq_comm, arg_eq_zero_iff] at h; linarith [h.2]
  have harg1 : π / 2 + εmax ≤ arg z := by
    by_contra h; exact hwe ⟨harg0, not_le.1 h⟩
  have hargπ : arg z ≤ π := arg_le_pi z
  have hre : (cexp (-((ε : ℂ) * I)) * z).re = ‖z‖ * Real.cos (arg z - ε) := by
    rw [mul_re, MockTheta.N63.n63_e_u_re, MockTheta.N63.n63_e_u_im, Real.cos_sub,
      ← Complex.norm_mul_cos_arg z, ← Complex.norm_mul_sin_arg z]
    ring
  rw [hre]
  exact mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
    (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))

/-- **Lemma P361 (ii).** Let `Γ` be a contour through `w₀` that lies, apart from `w₀`, in `Q`
and outside the wedge of angle `ε_max ≤ 90°`. For every `0 ≤ ε ≤ ε_max` and `w ∈ Γ`:
`E_ε = cos ε·E₀ + sin ε·E₉₀ ≤ cos ε·E₀`; above the strip the extra term of (i) vanishes
(`Re(e^{−iε}(w − iπ)) ≤ 0`); and if `E₀ ≤ −c·m` on `Γ` (`c ≥ 0`), then `E_ε ≤ −c·cos ε·m`. -/
theorem n76_P361_ii {a εmax c : ℝ} (h0 : 0 < a) (h1 : a < 1) (hm0 : 0 ≤ εmax)
    (hm : εmax ≤ π / 2) (hc : 0 ≤ c) (Γ : Set ℂ)
    (hΓ : ∀ w ∈ Γ, w ≠ n53_w0 a → (0 < n53_vc_D a w ∧ n53_vc_R a w < 0) ∧
      ¬ (π < w.im ∧ 0 < arg (w - π * I) ∧ arg (w - π * I) < π / 2 + εmax))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ εmax) {w : ℂ} (hw : w ∈ Γ) :
    n76_Eh a ε w = Real.cos ε * (-n53_vc_D a w) + Real.sin ε * n53_vc_R a w ∧
    n76_Eh a ε w ≤ Real.cos ε * (-n53_vc_D a w) ∧
    (π < w.im → (cexp (-((ε : ℂ) * I)) * (w - π * I)).re ≤ 0) ∧
    (∀ m : ℝ, -n53_vc_D a w ≤ -(c * m) → n76_Eh a ε w ≤ -(c * Real.cos ε * m)) := by
  have hpi := Real.pi_pos
  have hs : 0 ≤ Real.sin ε := Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith)
  have hco : 0 ≤ Real.cos ε := Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  have hR : n53_vc_R a w ≤ 0 := by
    by_cases hw0 : w = n53_w0 a
    · rw [hw0, n53_vc_R_w0]
    · exact ((hΓ w hw hw0).1.2).le
  have heq := n76_Eh_eq a ε w
  have hle : n76_Eh a ε w ≤ Real.cos ε * (-n53_vc_D a w) := by
    rw [heq]; nlinarith
  refine ⟨heq, hle, fun him ↦ ?_, fun m hD ↦ ?_⟩
  · have hw0 : w ≠ n53_w0 a := fun h ↦ by
      rw [h] at him; linarith [n76_w0_im_lt h0 h1]
    have hnw := (hΓ w hw hw0).2
    exact n76_wedge hε0 hε hm him (fun h ↦ hnw ⟨him, h⟩)
  · have := mul_le_mul_of_nonneg_left hD hco
    nlinarith

/-! ### (iii) The directions at the saddle -/

lemma n76_slit_open : IsOpen {w : ℂ | 1 + cexp w ∈ slitPlane} :=
  isOpen_slitPlane.preimage (by fun_prop)

lemma n76_w0_slit {a : ℝ} (h0 : 0 < a) (h1 : a < 1) : 1 + cexp (n53_w0 a) ∈ slitPlane := by
  rw [n53_exp_w0 h0 h1]; exact n53_vv_one_add_W_slit h0 h1

/-- **The cubic remainder at `w₀`**: `|V(w₀ + u) − V(w₀) − ½V″(w₀)u²| ≤ C|u|³` for `|u| ≤ r`. -/
theorem n76_V_taylor {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ u : ℂ, ‖u‖ ≤ r →
      ‖n53_V a (n53_w0 a + u) - n53_V a (n53_w0 a) - n53_vc_V2 (n53_w0 a) / 2 * u ^ 2‖ ≤
        C * ‖u‖ ^ 3 := by
  set w₀ := n53_w0 a
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 n76_slit_open w₀ (n76_w0_slit h0 h1)
  set R := ε / 2 with hRdef
  have hR : 0 < R := by positivity
  set f : ℂ → ℂ := fun u ↦ n53_V a (w₀ + u)
  have hU : ∀ u : ℂ, ‖u‖ < ε → 1 + cexp (w₀ + u) ∈ slitPlane := fun u hu ↦
    hball (by rw [mem_ball, dist_eq_norm, add_sub_cancel_left]; exact hu)
  have hfd : ∀ u : ℂ, ‖u‖ < ε → HasDerivAt f (n53_vc_Vp a (w₀ + u)) u := fun u hu ↦ by
    have h : HasDerivAt (n53_V a) (n53_vc_Vp a (w₀ + u)) (w₀ + u) :=
      n53_vl_hasDerivAt_V a (hU u hu)
    exact HasDerivAt.comp_const_add w₀ u h
  have hdiff : DifferentiableOn ℂ f (closedBall 0 R) := fun u hu ↦ by
    rw [mem_closedBall, dist_zero_right] at hu
    exact (hfd u (by linarith)).differentiableAt.differentiableWithinAt
  obtain ⟨B, hB⟩ := (isCompact_sphere (0 : ℂ) R).exists_bound_of_continuousOn
    (hdiff.continuousOn.mono sphere_subset_closedBall)
  have hB0 : 0 ≤ B := by
    have := hB (R : ℂ) (by
      rw [mem_sphere_zero_iff_norm, Complex.norm_real, Real.norm_of_nonneg hR.le])
    exact (norm_nonneg _).trans this
  -- the derivatives at `0`
  have hd0 : iteratedDeriv 0 f 0 = n53_V a w₀ := by simp [f]
  have hd1 : iteratedDeriv 1 f 0 = 0 := by
    rw [iteratedDeriv_one]
    have := hfd 0 (by simpa using hε)
    rw [this.deriv, add_zero]
    exact n53_vc_Vp_w0 h0 h1
  have hd2 : iteratedDeriv 2 f 0 = n53_vc_V2 w₀ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hev : deriv f =ᶠ[𝓝 0] fun u ↦ n53_vc_Vp a (w₀ + u) := by
      have : ∀ᶠ u in 𝓝 (0 : ℂ), ‖u‖ < ε := by
        have := Metric.ball_mem_nhds (0 : ℂ) hε
        filter_upwards [this] with u hu
        simpa using hu
      filter_upwards [this] with u hu
      exact (hfd u hu).deriv
    rw [hev.deriv_eq]
    have h := n53_vc_hasDerivAt_Vp a (hU 0 (by simpa using hε))
    have h2 := HasDerivAt.comp_const_add w₀ 0 h
    rw [h2.deriv, add_zero]
  refine ⟨R / 2, 2 * B / R ^ 3, by positivity, by positivity, fun u hu ↦ ?_⟩
  have hT := QSeries.Analytic.norm_sub_taylor_le_of_sphere hR hdiff hB 3 hu
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, hd0, hd1, hd2] at hT
  have e : n53_V a (w₀ + u) - n53_V a w₀ - n53_vc_V2 w₀ / 2 * u ^ 2 =
      f u - (0 + n53_V a w₀ / (Nat.factorial 0 : ℕ) * u ^ 0 + 0 / (Nat.factorial 1 : ℕ) * u ^ 1 +
        n53_vc_V2 w₀ / (Nat.factorial 2 : ℕ) * u ^ 2) := by
    simp [f, Nat.factorial]
    ring
  rw [e]
  refine hT.trans (le_of_eq ?_)
  rw [div_pow]; field_simp

/-- `sin ψ > 0 ∧ cos ψ < 0 ↔ ψ ∈ (90°, 180°) mod 360°`. -/
lemma n76_second_quadrant (ψ : ℝ) :
    (0 < Real.sin ψ ∧ Real.cos ψ < 0) ↔
      ∃ k : ℤ, π / 2 + k * (2 * π) < ψ ∧ ψ < π + k * (2 * π) := by
  have hpi := Real.pi_pos
  constructor
  · rintro ⟨hs, hc⟩
    set k := ⌊ψ / (2 * π)⌋
    set ψ' := ψ - k * (2 * π)
    have hk1 : (k : ℝ) ≤ ψ / (2 * π) := Int.floor_le _
    have hk2 : ψ / (2 * π) < k + 1 := Int.lt_floor_add_one _
    have h0 : 0 ≤ ψ' := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hk1; simp only [ψ']; linarith
    have h2 : ψ' < 2 * π := by
      have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * π)).1 hk2; simp only [ψ']; linarith
    have hs' : 0 < Real.sin ψ' := by rw [Real.sin_sub_int_mul_two_pi]; exact hs
    have hc' : Real.cos ψ' < 0 := by rw [Real.cos_sub_int_mul_two_pi]; exact hc
    have h3 : ψ' < π := by
      by_contra h
      push Not at h
      have : Real.sin (ψ' - 2 * π) ≤ 0 :=
        Real.sin_nonpos_of_nonpos_of_neg_pi_le (by linarith) (by linarith)
      rw [Real.sin_sub_two_pi] at this
      linarith
    have h4 : π / 2 < ψ' := by
      by_contra h
      push Not at h
      have := Real.cos_nonneg_of_mem_Icc ⟨by linarith, h⟩
      linarith
    exact ⟨k, by simp only [ψ'] at h4; linarith, by simp only [ψ'] at h3; linarith⟩
  · rintro ⟨k, hk1, hk2⟩
    set ψ' := ψ - k * (2 * π)
    have hs : 0 < Real.sin ψ' := Real.sin_pos_of_pos_of_lt_pi (by simp only [ψ']; linarith)
      (by simp only [ψ']; linarith)
    have hc : Real.cos ψ' < 0 := Real.cos_neg_of_pi_div_two_lt_of_lt (by simp only [ψ']; linarith)
      (by simp only [ψ']; linarith)
    rw [Real.sin_sub_int_mul_two_pi] at hs
    rw [Real.cos_sub_int_mul_two_pi] at hc
    exact ⟨hs, hc⟩

/-- **Lemma P361 (iii).** With `L = V″(w₀) = −1 − W₀/(1 + W₀) = −(1 + 2W₀)/(1 + W₀)`:
(1) if `90° < arg(L·s²) < 180°` (that is `Im(Ls²) > 0`, `Re(Ls²) < 0`), then `w₀ + hs ∈ Q` for
all small `h > 0`; (2) if `Im(Ls²) < 0` or `Re(Ls²) > 0`, then `w₀ + hs ∉ Q` for all small `h > 0`;
(3) for `s = e^{iφ}` the condition of (1) holds iff `90° < 2φ + arg L < 180°` modulo `360°`, that
is `φ` lies in one of two opposite open sectors of opening `45°`. -/
theorem n76_P361_iii {a : ℝ} (h0 : 0 < a) (h1 : a < 1) :
    n53_vc_V2 (n53_w0 a) = -(1 + 2 * n46_W a) / (1 + n46_W a) ∧
    (∀ s : ℂ, 0 < (n53_vc_V2 (n53_w0 a) * s ^ 2).im → (n53_vc_V2 (n53_w0 a) * s ^ 2).re < 0 →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
        0 < n53_vc_D a (n53_w0 a + h * s) ∧ n53_vc_R a (n53_w0 a + h * s) < 0) ∧
    (∀ s : ℂ, ((n53_vc_V2 (n53_w0 a) * s ^ 2).im < 0 ∨ 0 < (n53_vc_V2 (n53_w0 a) * s ^ 2).re) →
      ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
        ¬ (0 < n53_vc_D a (n53_w0 a + h * s) ∧ n53_vc_R a (n53_w0 a + h * s) < 0)) ∧
    (∀ φ : ℝ, (0 < (n53_vc_V2 (n53_w0 a) * cexp (φ * I) ^ 2).im ∧
        (n53_vc_V2 (n53_w0 a) * cexp (φ * I) ^ 2).re < 0) ↔
      ∃ k : ℤ, π / 2 + k * (2 * π) < 2 * φ + arg (n53_vc_V2 (n53_w0 a)) ∧
        2 * φ + arg (n53_vc_V2 (n53_w0 a)) < π + k * (2 * π)) := by
  have hpi := Real.pi_pos
  set L := n53_vc_V2 (n53_w0 a) with hLdef
  obtain ⟨r, C, hr, hC, hT⟩ := n76_V_taylor h0 h1
  -- `D`, `R` at `w₀ + u` through the remainder
  have hDR : ∀ u : ℂ, ‖u‖ ≤ r →
      |n53_vc_D a (n53_w0 a + u) - (L / 2 * u ^ 2).im| ≤ C * ‖u‖ ^ 3 ∧
      |n53_vc_R a (n53_w0 a + u) - (L / 2 * u ^ 2).re| ≤ C * ‖u‖ ^ 3 := fun u hu ↦ by
    have h := hT u hu
    set E := n53_V a (n53_w0 a + u) - n53_V a (n53_w0 a) - L / 2 * u ^ 2
    have hD : n53_vc_D a (n53_w0 a + u) - (L / 2 * u ^ 2).im = E.im := by
      simp only [E, n53_vc_D, n53_Vol, Complex.sub_im]; ring
    have hR : n53_vc_R a (n53_w0 a + u) - (L / 2 * u ^ 2).re = E.re := by
      simp only [E, n53_vc_R, Complex.sub_re]
    rw [hD, hR]
    exact ⟨(Complex.abs_im_le_norm E).trans h, (Complex.abs_re_le_norm E).trans h⟩
  have hsc : ∀ (h : ℝ) (s : ℂ), L / 2 * ((h : ℂ) * s) ^ 2 = ((h ^ 2 / 2 : ℝ) : ℂ) * (L * s ^ 2) :=
    fun h s ↦ by push_cast; ring
  have hnorm : ∀ (h : ℝ) (s : ℂ), 0 < h → ‖(h : ℂ) * s‖ = h * ‖s‖ := fun h s hh ↦ by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hh.le]
  -- a common choice of `h₀`
  have key : ∀ (s : ℂ) (q : ℝ), 0 < q → ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
      ‖(h : ℂ) * s‖ ≤ r ∧ C * ‖(h : ℂ) * s‖ ^ 3 < h ^ 2 / 2 * q := fun s q hq ↦ by
    refine ⟨min (r / (‖s‖ + 1)) (q / (2 * (C + 1) * (‖s‖ + 1) ^ 3)), by positivity,
      fun h hh hlt ↦ ?_⟩
    have hs1 : ‖s‖ < ‖s‖ + 1 := by linarith
    have hl1 : h < r / (‖s‖ + 1) := lt_of_lt_of_le hlt (min_le_left _ _)
    have hl2 : h < q / (2 * (C + 1) * (‖s‖ + 1) ^ 3) := lt_of_lt_of_le hlt (min_le_right _ _)
    rw [hnorm h s hh]
    constructor
    · rw [lt_div_iff₀ (by positivity)] at hl1; nlinarith [norm_nonneg s]
    · rw [lt_div_iff₀ (by positivity)] at hl2
      have hsn := norm_nonneg s
      have e1 : C * (h * ‖s‖) ^ 3 ≤ (C + 1) * (‖s‖ + 1) ^ 3 * h ^ 3 := by
        have : (h * ‖s‖) ^ 3 ≤ h ^ 3 * (‖s‖ + 1) ^ 3 := by
          rw [mul_pow]; gcongr
        nlinarith [pow_pos hh 3]
      have e2 : (C + 1) * (‖s‖ + 1) ^ 3 * h ^ 3 < h ^ 2 / 2 * q := by
        have : 0 < h ^ 2 := by positivity
        nlinarith
      linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `V″(w₀) = −1 − W/(1 + W) = −(1 + 2W)/(1 + W)`
    have hW := n46_W_ne h0 h1
    have h1W : 1 + n46_W a ≠ 0 := fun h ↦ by
      have := n46_W_im_pos h0 h1
      have h' := congrArg Complex.im h
      simp at h'; linarith
    rw [hLdef, n53_vc_V2, n53_exp_w0 h0 h1]
    field_simp
    ring
  · intro s him hre
    obtain ⟨h₁, hh₁, hk1⟩ := key s (L * s ^ 2).im him
    obtain ⟨h₂, hh₂, hk2⟩ := key s (-(L * s ^ 2).re) (by linarith)
    refine ⟨min h₁ h₂, lt_min hh₁ hh₂, fun h hh hlt ↦ ?_⟩
    obtain ⟨hr1, hc1⟩ := hk1 h hh (lt_of_lt_of_le hlt (min_le_left _ _))
    obtain ⟨-, hc2⟩ := hk2 h hh (lt_of_lt_of_le hlt (min_le_right _ _))
    obtain ⟨hD, hR⟩ := hDR _ hr1
    rw [hsc, Complex.re_ofReal_mul, abs_le] at hR
    rw [hsc, Complex.im_ofReal_mul, abs_le] at hD
    constructor <;> nlinarith
  · intro s hs
    rcases hs with him | hre
    · obtain ⟨h₁, hh₁, hk1⟩ := key s (-(L * s ^ 2).im) (by linarith)
      refine ⟨h₁, hh₁, fun h hh hlt ⟨hDp, _⟩ ↦ ?_⟩
      obtain ⟨hr1, hc1⟩ := hk1 h hh hlt
      obtain ⟨hD, -⟩ := hDR _ hr1
      rw [hsc, Complex.im_ofReal_mul, abs_le] at hD
      nlinarith
    · obtain ⟨h₁, hh₁, hk1⟩ := key s (L * s ^ 2).re hre
      refine ⟨h₁, hh₁, fun h hh hlt ⟨_, hRn⟩ ↦ ?_⟩
      obtain ⟨hr1, hc1⟩ := hk1 h hh hlt
      obtain ⟨-, hR⟩ := hDR _ hr1
      rw [hsc, Complex.re_ofReal_mul, abs_le] at hR
      nlinarith
  · intro φ
    have hL0 : L ≠ 0 := by
      rw [hLdef, n53_vc_V2, n53_exp_w0 h0 h1]
      intro h
      have hW := n46_W_ne h0 h1
      have h1W : 1 + n46_W a ≠ 0 := fun h' ↦ by
        have := n46_W_im_pos h0 h1
        have h'' := congrArg Complex.im h'
        simp at h''; linarith
      have h2 := n46_one_add_two_W_ne a
      have : -1 - n46_W a / (1 + n46_W a) = -(1 + 2 * n46_W a) / (1 + n46_W a) := by
        field_simp; ring
      rw [this, div_eq_zero_iff, neg_eq_zero] at h
      rcases h with h | h
      · exact h2 h
      · exact h1W h
    have hLn : 0 < ‖L‖ := norm_pos_iff.2 hL0
    have e : L * cexp (φ * I) ^ 2 =
        ((‖L‖ : ℝ) : ℂ) * cexp (((2 * φ + arg L : ℝ) : ℂ) * I) := by
      conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I L]
      rw [← Complex.exp_nat_mul]
      rw [mul_assoc, ← Complex.exp_add]
      congr 2
      push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, ← n76_second_quadrant]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨pos_of_mul_pos_right h1 hLn.le, by nlinarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨mul_pos hLn h1, mul_neg_of_pos_of_neg hLn h2⟩

/-- **v266 Lemma P361.** (i) Above the strip, for `π ≤ Im w ≤ 3π` and `0 ≤ ε ≤ 60°`:
`|1/Φ_b(w)| ≤ C·(1 + |p·e^{w/x}|)·|e^{Li₂(−e^w)/t}|` with the principal (periodic) dilogarithm, and
`|p·e^{w/x}| = e^{Re(e^{−iε}(w − iπ))/|x|} ≤ 1` exactly on the side of the line through `iπ` of
direction `i·e^{iε}` that contains `−∞`; so the height above the strip is at most `E_ε` plus
`2π·max(0, Re(e^{−iε}(w − iπ)))` (in units of `1/(2π|x|)`, up to the factor 2). (ii) If a
contour through `w₀` lies, apart from `w₀`, in `Q` and outside the wedge
`{Im w > π, 0 < arg(w − iπ) < 90° + ε_max}`, then `E_ε ≤ cos ε·E₀` on it for every
`0 ≤ ε ≤ ε_max`, and (L1) at real `x` gives (L1) in the whole sector. (iii) At `w₀` the
directions `s` that point into `Q` are those with `90° < arg(V″(w₀)·s²) < 180°`: two opposite
sectors of opening `45°`.

Scope: `1/Φ_b(w) = n29_Psi x (1/2) (w/(2πb))`, `C = e^{63π}`, `p = n21_p x`, `t = −2πix`,
`V = N53.n53_V a`, `w₀ = N53.n53_w0 a`, `E₀ = −N53.n53_vc_D a`, `E₉₀ = N53.n53_vc_R a`,
`E_ε = n76_Eh a ε`, `ε_max ≤ 90°`; the remark on the continuation of `Li₂` across its cut is
not formalised. (iii): directions with `Im(V″s²) > 0`, `Re(V″s²) < 0` point into `Q` for small
steps, those with `Im(V″s²) < 0` or `Re(V″s²) > 0` point out of it; the sector statement is for
`s = e^{iφ}`.
[formalises: v266 Lemma P361] -/
theorem n76_lemmaP361 :
    (∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → 0 ≤ arg x → arg x ≤ π / 3 → ∀ w : ℂ, π ≤ w.im →
      w.im ≤ 3 * π →
      ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
        Real.exp (63 * π) * (1 + ‖n21_p x * cexp (w / x)‖) *
          ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
      ‖n21_p x * cexp (w / x)‖ =
        Real.exp ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re / ‖x‖) ∧
      (‖n21_p x * cexp (w / x)‖ ≤ 1 ↔ (cexp (-((arg x : ℂ) * I)) * (w - π * I)).re ≤ 0) ∧
      1 + ‖n21_p x * cexp (w / x)‖ ≤
        2 * Real.exp (max 0 ((cexp (-((arg x : ℂ) * I)) * (w - π * I)).re) / ‖x‖)) ∧
    (∀ a εmax c : ℝ, 0 < a → a < 1 → 0 ≤ εmax → εmax ≤ π / 2 → 0 ≤ c → ∀ Γ : Set ℂ,
      (∀ w ∈ Γ, w ≠ n53_w0 a → (0 < n53_vc_D a w ∧ n53_vc_R a w < 0) ∧
        ¬ (π < w.im ∧ 0 < arg (w - π * I) ∧ arg (w - π * I) < π / 2 + εmax)) →
      ∀ ε : ℝ, 0 ≤ ε → ε ≤ εmax → ∀ w ∈ Γ,
      n76_Eh a ε w = Real.cos ε * (-n53_vc_D a w) + Real.sin ε * n53_vc_R a w ∧
      n76_Eh a ε w ≤ Real.cos ε * (-n53_vc_D a w) ∧
      (π < w.im → (cexp (-((ε : ℂ) * I)) * (w - π * I)).re ≤ 0) ∧
      (∀ m : ℝ, -n53_vc_D a w ≤ -(c * m) → n76_Eh a ε w ≤ -(c * Real.cos ε * m))) ∧
    (∀ a : ℝ, 0 < a → a < 1 →
      n53_vc_V2 (n53_w0 a) = -(1 + 2 * n46_W a) / (1 + n46_W a) ∧
      (∀ s : ℂ, 0 < (n53_vc_V2 (n53_w0 a) * s ^ 2).im → (n53_vc_V2 (n53_w0 a) * s ^ 2).re < 0 →
        ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
          0 < n53_vc_D a (n53_w0 a + h * s) ∧ n53_vc_R a (n53_w0 a + h * s) < 0) ∧
      (∀ s : ℂ, ((n53_vc_V2 (n53_w0 a) * s ^ 2).im < 0 ∨ 0 < (n53_vc_V2 (n53_w0 a) * s ^ 2).re) →
        ∃ h₀ : ℝ, 0 < h₀ ∧ ∀ h : ℝ, 0 < h → h < h₀ →
          ¬ (0 < n53_vc_D a (n53_w0 a + h * s) ∧ n53_vc_R a (n53_w0 a + h * s) < 0)) ∧
      (∀ φ : ℝ, (0 < (n53_vc_V2 (n53_w0 a) * cexp (φ * I) ^ 2).im ∧
          (n53_vc_V2 (n53_w0 a) * cexp (φ * I) ^ 2).re < 0) ↔
        ∃ k : ℤ, π / 2 + k * (2 * π) < 2 * φ + arg (n53_vc_V2 (n53_w0 a)) ∧
          2 * φ + arg (n53_vc_V2 (n53_w0 a)) < π + k * (2 * π))) :=
  ⟨fun _ hx0 hx4 harg0 harg _ hw1 hw3 ↦ n76_P361_i hx0 hx4 harg0 harg hw1 hw3,
    fun _ _ _ h0 h1 hm0 hm hc Γ hΓ _ hε0 hε _ hw ↦ n76_P361_ii h0 h1 hm0 hm hc Γ hΓ hε0 hε hw,
    fun _ h0 h1 ↦ n76_P361_iii h0 h1⟩

end MockTheta.N76
