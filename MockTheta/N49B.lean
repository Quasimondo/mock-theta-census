module

public import MockTheta.N49F
public import MockTheta.N33MInv
import Mathlib.Tactic

/-!
# v19 Lemma B: bounds for `1/Φ_b` on the sector `|arg x| ≤ 60°`

Notation of v19 §1–§2 and v16 §1: `x ≠ 0` with `|x| ≤ ¼`, `|arg x| ≤ 60°`, `t = −2πix`,
`Λ(w) = fadInt x w (1/2)` Faddeev's integral (so `1/Φ_b(w/(2πb)) = e^{−Λ(w)}` in the strip),
`Li₂ = V189.Li2c` the principal dilogarithm (on the cut `[1, ∞)` the value from below,
`N49.n49_tendsto_Li2c_cut`). Outside the strip `1/Φ_b(y)` is `N29.n29_Psi x (1/2) y`, the
continuation by the functional equation in the direction `i/b`.

* `n49_inversion`: `e^{−Λ(w)}·e^{−Λ(−w)} = e^{−2Λ(0)}·e^{−w²/(2t)}` for `|Im w| < π` (from
  `N33.n33_m_Psi_inversion`; the value of `Λ(0)` is not needed);
* `n49_lemmaB_i`: `|e^{−Λ(w)}| ≤ e^{63π}·|e^{Li₂(−e^w)/t}|` on the closed strip `|Im w| ≤ π`;
* `n49_lemmaB_ii`: `e^{−Λ(w)} = e^{Li₂(−e^w)/t}·(1 + O(|t|))` for `|Im w| ≤ π − ε`;
* `n49_lemmaB_iii`: on the ray `w = iπ − ρe^{−iδ₁}`, `|1/Φ_b| ≤ e^{63π}·2^N·|e^{Li₂(−e^w)/t}|`,
  `1 ≤ N ≤ 1 + ρ/(2π)`;
* `n49_lemmaB`: the three together.
-/

@[expose] public section

open Complex Set Filter Topology QSeries.Analytic
open scoped Real ComplexConjugate

noncomputable section

namespace MockTheta.N49

open MockTheta.V189 MockTheta.N47 MockTheta.N29 MockTheta.Z9

/-! ### The inversion relation -/

lemma n49_N_zero {w : ℂ} (hw : |w.im| < π) : n29_N w = 0 := by
  have hpi := Real.pi_pos
  rw [n29_N, Int.floor_eq_zero_iff]
  rw [abs_lt] at hw
  constructor
  · rw [← sub_nonneg]
    have : w.im / (2 * π) + 1 / 2 = (w.im + π) / (2 * π) := by field_simp
    rw [sub_zero, this]; exact div_nonneg (by linarith) (by positivity)
  · have : w.im / (2 * π) + 1 / 2 = (w.im + π) / (2 * π) := by field_simp
    rw [this, div_lt_one (by positivity)]; linarith

lemma n49_Psi_strip {x w : ℂ} (hx : 0 < x.re) (hw : |w.im| < π) :
    n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) = cexp (-fadInt x w (1 / 2)) := by
  have hb := n29_b_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hw' : n29_w x (w / (2 * π * z9_b x)) = w := by
    rw [n29_w]; field_simp
  rw [n29_Psi, hw', n49_N_zero hw, n29_T]
  simp [n29_P]

lemma n49_good {x w : ℂ} (hx : 0 < x.re) (hw : |w.im| < π) :
    n29_good x (w / (2 * π * z9_b x)) := by
  intro m n h
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : w = -(2 * π * I * (((m : ℂ) + 1 / 2) + ((n : ℂ) + 1 / 2) * x)) := by
    have : w = 2 * π * z9_b x * (w / (2 * π * z9_b x)) := by field_simp
    rw [this, h]
    generalize z9_b x = b at hb hb2 ⊢
    rw [← hb2]; field_simp
  have him : w.im = -(2 * π * ((m + 1 / 2) + (n + 1 / 2) * x.re)) := by
    rw [e]; simp
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rw [abs_lt, him] at hw
  nlinarith [Real.pi_pos, mul_nonneg hn hx.le]

/-- **Inversion**: `e^{−Λ(w)}·e^{−Λ(−w)} = e^{−Λ(0)}²·e^{−w²/(2t)}` for `|Im w| < π`. -/
theorem n49_inversion {x w : ℂ} (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re)
    (hw : |w.im| < π) :
    cexp (-fadInt x w (1 / 2)) * cexp (-fadInt x (-w) (1 / 2)) =
      cexp (-fadInt x 0 (1 / 2)) ^ 2 * cexp (-(w ^ 2 / (2 * (-2 * π * I * x)))) := by
  have hw' : |(-w).im| < π := by rwa [neg_im, abs_neg]
  have h0 : |(0 : ℂ).im| < π := by simpa using Real.pi_pos
  have h := N33.n33_m_Psi_inversion hx (c := 1 / 2) (by norm_num) (by norm_num) hcx
    (n49_good hx hw) (by rw [← neg_div]; exact n49_good hx hw')
  rw [← neg_div, n49_Psi_strip hx hw, n49_Psi_strip hx hw',
    show (0 : ℂ) = 0 / (2 * π * z9_b x) by simp, n49_Psi_strip hx h0] at h
  rw [h]
  congr 2
  have hb := n29_b_ne hx
  have hb2 := n29_b_sq hx
  have hx0 : x ≠ 0 := n29_ne_zero_of_re hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  generalize z9_b x = b at hb hb2 ⊢
  rw [← hb2]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-! ### The continuation `G` of `Li₂(−e^w)` to `Re w ≥ 0` -/

/-- `G(w) = −Li₂(−e^{−w}) − π²/6 − w²/2`, continuous on `Re w ≥ 0`. -/
def n49_G (w : ℂ) : ℂ := -V210.Li2 (-cexp (-w)) - (π : ℂ) ^ 2 / 6 - w ^ 2 / 2

lemma n49_mem_ball_neg {w : ℂ} (hre : 0 ≤ w.re) : -cexp (-w) ∈ Metric.closedBall (0 : ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right, norm_neg, Complex.norm_exp, neg_re]
  exact Real.exp_le_one_iff.2 (by linarith)

lemma n49_G_eq {w : ℂ} (hre : 0 ≤ w.re) (hw : |w.im| < π) : n49_G w = Li2c (-cexp w) := by
  have h := n49_Li2c_reflect hw
  have hd : Li2c (-cexp (-w)) = V210.Li2 (-cexp (-w)) := by
    have := n49_mem_ball_neg hre
    rw [Metric.mem_closedBall, dist_zero_right] at this
    exact n49_Li2c_eq_Li2_disc this
  rw [n49_G, ← hd]
  linear_combination -h

lemma n49_G_conj (w : ℂ) : n49_G (conj w) = conj (n49_G w) := by
  simp only [n49_G, map_sub, map_neg, map_div₀, map_pow, ← n49_Li2_conj, ← Complex.exp_conj,
    Complex.conj_ofReal, map_ofNat]

lemma n49_tendsto_G {w : ℂ} (hre : 0 ≤ w.re) {l : Filter ℝ} {f : ℝ → ℂ}
    (hf : Tendsto f l (𝓝 w)) (hfre : ∀ s, 0 ≤ (f s).re) :
    Tendsto (fun s ↦ n49_G (f s)) l (𝓝 (n49_G w)) := by
  have hLi : Tendsto (fun s ↦ V210.Li2 (-cexp (-f s))) l (𝓝 (V210.Li2 (-cexp (-w)))) := by
    refine (continuousOn_Li2 _ (n49_mem_ball_neg hre)).tendsto.comp ?_
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun s ↦ n49_mem_ball_neg (hfre s)⟩
    exact ((continuous_exp.tendsto (-w)).comp hf.neg).neg
  exact ((hLi.neg.sub tendsto_const_nhds).sub ((hf.pow 2).div_const 2))

/-- The edge `Im w = π`, `Re w > 0`: `G(w) = Li₂(−e^w)` (the value from below on the cut). -/
lemma n49_G_edge_top {w : ℂ} (hre : 0 < w.re) (him : w.im = π) : n49_G w = Li2c (-cexp w) := by
  set X : ℝ := Real.exp w.re
  have hX : 1 ≤ X := Real.one_le_exp hre.le
  have hwX : -cexp w = (X : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im w, him]
    rw [Complex.exp_add, Complex.exp_pi_mul_I, ← ofReal_exp]; ring
  set ws : ℝ → ℂ := fun s ↦ (w.re : ℂ) + (s * π : ℝ) * I
  have hws1 : ws 1 = w := by
    simp only [ws, one_mul]; rw [← him]; exact Complex.re_add_im w
  have hlimw : Tendsto ws (𝓝[<] 1) (𝓝 w) := by
    rw [← hws1]
    exact ((by fun_prop : Continuous ws).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s ∧ s < 1 := by
    have h2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h2, self_mem_nhdsWithin] with s hs1 hs2 using ⟨hs1, hs2⟩
  have hG := n49_tendsto_G hre.le hlimw (fun s ↦ by simp [ws, hre.le])
  -- `−e^{w_s} = X·e^{−iθ}`, `θ = (1 − s)π`
  have hθ : Tendsto (fun s : ℝ ↦ (1 - s) * π) (𝓝[<] 1) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have : Continuous fun s : ℝ ↦ (1 - s) * π := by fun_prop
      have := (this.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio 1))
      simpa using this
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos (by linarith [mem_Iio.1 hs]) Real.pi_pos
  have hL := (n49_tendsto_Li2c_cut hX).comp hθ
  have hL' : Tendsto (fun s ↦ n49_G (ws s)) (𝓝[<] 1) (𝓝 (Li2c X)) := by
    refine hL.congr' ?_
    filter_upwards [hev] with s ⟨hs0, hs1⟩
    have hims : |(ws s).im| < π := by
      simp only [ws, add_im, ofReal_im, mul_im, ofReal_re, I_re, I_im, mul_zero, mul_one,
        zero_add]
      rw [abs_of_pos (by positivity)]; nlinarith [Real.pi_pos]
    have hz : (X : ℂ) * cexp (-((((1 - s) * π : ℝ) : ℂ) * I)) = -cexp (ws s) := by
      simp only [ws, X]
      rw [Complex.exp_add, ← ofReal_exp]
      rw [show -((((1 - s) * π : ℝ) : ℂ) * I) = ((s * π : ℝ) : ℂ) * I - (π : ℂ) * I by
        push_cast; ring]
      rw [Complex.exp_sub, Complex.exp_pi_mul_I]
      ring
    rw [Function.comp_apply, n49_G_eq (by simp [ws, hre.le]) hims, ← hz]
  rw [hwX]
  exact tendsto_nhds_unique hG hL'

/-- The edge `Im w = −π`, `Re w > 0`: `Re(G(w)/t) ≤ Re(Li₂(−e^w)/t)`. -/
lemma n49_G_edge_bot {x w : ℂ} (hx : 0 < x.re) (hre : 0 < w.re) (him : w.im = -π) :
    (n49_G w / (-2 * π * I * x)).re ≤ (Li2c (-cexp w) / (-2 * π * I * x)).re := by
  have hc : (conj w).im = π := by simp [him]
  have hcre : 0 < (conj w).re := by simpa using hre
  have htop := n49_G_edge_top hcre hc
  have hconj : -cexp w = -cexp (conj w) := by
    conv_lhs => rw [← Complex.re_add_im w, him]
    conv_rhs => rw [← Complex.re_add_im (conj w), hc]
    simp only [conj_re, Complex.exp_add]
    rw [show ((-π : ℝ) : ℂ) * I = -((π : ℂ) * I) by push_cast; ring, Complex.exp_neg,
      Complex.exp_pi_mul_I]
    norm_num
  set L := Li2c (-cexp w)
  have hG : n49_G w = conj L := by
    have := congrArg conj (n49_G_conj w)
    rw [Complex.conj_conj] at this
    rw [← this, htop, ← hconj]
  have hXre : -cexp w = ((Real.exp w.re : ℝ) : ℂ) := by
    conv_lhs => rw [← Complex.re_add_im w, him]
    rw [Complex.exp_add, show ((-π : ℝ) : ℂ) * I = -((π : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, ← ofReal_exp]
    norm_num
  have hLim : L.im ≤ 0 := by
    simp only [L]; rw [hXre]; exact n49_im_Li2c_nonpos _
  have hx0 : x ≠ 0 := n29_ne_zero_of_re hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : L / (-2 * π * I * x) - conj L / (-2 * π * I * x) =
      ((-(L.im / π) : ℝ) : ℂ) * x⁻¹ := by
    rw [← sub_div, Complex.sub_conj]
    push_cast
    field_simp
  have hre' := congrArg Complex.re e
  rw [sub_re, re_ofReal_mul] at hre'
  have hxi : 0 < (x⁻¹).re := by
    rw [inv_re]; exact div_pos hx (Complex.normSq_pos.2 hx0)
  rw [hG]
  have h1 : L.im / π ≤ 0 := div_nonpos_of_nonpos_of_nonneg hLim Real.pi_pos.le
  have : 0 ≤ -(L.im / π) * (x⁻¹).re := mul_nonneg (by linarith) hxi.le
  linarith

/-! ### Lemma B (i) -/

lemma n49_norm_exp_le_of {a b E : ℂ} (h : a = b + E) {M : ℝ} (hE : ‖E‖ ≤ M) :
    ‖cexp a‖ ≤ Real.exp M * ‖cexp b‖ := by
  rw [h, Complex.exp_add, norm_mul, mul_comm, Complex.norm_exp E]
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
  exact (Complex.re_le_norm E).trans hE

/-- Lemma B (i) for `Re w ≤ 0` (Lemma F). -/
lemma n49_B_left {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re) {w : ℂ}
    (hre : w.re ≤ 0) (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp (21 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hn : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [n49_Li2c_eq_Li2_disc hn]
  set E := fadInt x w (1 / 2) + V210.Li2 (-cexp w) / (-2 * π * I * x)
  have hE := n49_lemmaF_cone hx0 hx hcone hre him
  have hE1 : ‖-E‖ ≤ 21 * π := by
    rw [norm_neg]
    have : Real.exp (w.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    nlinarith [Real.pi_pos]
  exact n49_norm_exp_le_of (by simp only [E]; ring) hE1

/-- Lemma B (i) for `Re w ≥ 0` in the open strip, in the form `e^{−Λ(w)} = e^{G(w)/t + E}`,
`|E| ≤ 63π` (inversion and Lemma F at `−w` and `0`). -/
lemma n49_B_right_open {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hre : 0 ≤ w.re) (him : |w.im| < π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤ Real.exp (63 * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖ := by
  have hxr := n49_re_pos hx0 hcone
  have hcx := half_lt_inv_re_cone hx0 hx hcone
  set t : ℂ := -2 * π * I * x
  have hinv := n49_inversion hxr hcx him
  set E1 := fadInt x (-w) (1 / 2) + V210.Li2 (-cexp (-w)) / t
  set E0 := fadInt x 0 (1 / 2) + V210.Li2 (-cexp 0) / t
  have hE1 : ‖E1‖ ≤ 21 * π := by
    have h := n49_lemmaF_cone hx0 hx hcone (w := -w) (by simp; linarith)
      (by rw [neg_im, abs_neg]; exact him.le)
    have : Real.exp ((-w).re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by simp; linarith)
    nlinarith [Real.pi_pos]
  have hE0 : ‖E0‖ ≤ 21 * π := by
    have h : ‖E0‖ ≤ 21 * π * Real.exp ((0 : ℂ).re / 2) :=
      n49_lemmaF_cone hx0 hx hcone (by simp) (by simpa using Real.pi_pos.le)
    rwa [zero_re, zero_div, Real.exp_zero, mul_one] at h
  have hB : cexp (-fadInt x (-w) (1 / 2)) ≠ 0 := Complex.exp_ne_zero _
  have hA : cexp (-fadInt x w (1 / 2)) = cexp (-fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2) +
      -(w ^ 2 / (2 * t)) - -fadInt x (-w) (1 / 2)) := by
    rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, eq_div_iff hB, hinv]; ring
  rw [hA]
  refine n49_norm_exp_le_of (E := E1 - 2 * E0) ?_ ?_
  · simp only [E1, E0, n49_G, Complex.exp_zero, MockTheta.Z8.z8_Li2_neg_one]
    have hx0' : x ≠ 0 := hx0
    have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    simp only [t]
    field_simp
    ring
  · calc ‖E1 - 2 * E0‖ ≤ ‖E1‖ + 2 * ‖E0‖ := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]
      _ ≤ 63 * π := by linarith

/-- The same on the closed half-strip `Re w ≥ 0`, `|Im w| ≤ π` (continuity in `w`). -/
lemma n49_B_right {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (hre : 0 ≤ w.re) (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤ Real.exp (63 * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖ := by
  rcases him.lt_or_eq with h | h
  · exact n49_B_right_open hx0 hx hcone hre h
  set ws : ℝ → ℂ := fun s ↦ (w.re : ℂ) + (s * w.im : ℝ) * I
  have hws1 : ws 1 = w := by simp [ws, Complex.re_add_im]
  have hlimw : Tendsto ws (𝓝[<] 1) (𝓝 w) := by
    rw [← hws1]
    exact ((by fun_prop : Continuous ws).continuousAt.tendsto).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 ≤ s ∧ s < 1 := by
    have h2 : ∀ᶠ s in 𝓝[<] (1 : ℝ), 0 < s :=
      nhdsWithin_le_nhds (lt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [h2, self_mem_nhdsWithin] with s hs1 hs2 using ⟨hs1.le, hs2⟩
  have hre_s : ∀ s : ℝ, (ws s).re = w.re := fun s ↦ by simp [ws]
  have him_s : ∀ s : ℝ, (ws s).im = s * w.im := fun s ↦ by simp [ws]
  have hpi := Real.pi_pos
  have hxr := n49_re_pos hx0 hcone
  have hF : ContinuousAt (fun z : ℂ ↦ fadInt x z (1 / 2)) w := by
    have hmem : (x, w) ∈ fadDom (1 / 2) := by
      refine ⟨hxr, half_lt_inv_re_cone hx0 hx hcone, ?_⟩
      simp only; rw [h]; nlinarith
    have hd := (differentiableOn_fadInt (c := 1 / 2) (by norm_num) (by norm_num)).differentiableAt
      ((isOpen_fadDom _).mem_nhds hmem)
    exact hd.continuousAt.comp (f := fun z : ℂ ↦ (x, z)) (by fun_prop)
  have hG := n49_tendsto_G hre hlimw (fun s ↦ by rw [hre_s]; exact hre)
  have hlim1 : Tendsto (fun s ↦ ‖cexp (-fadInt x (ws s) (1 / 2))‖) (𝓝[<] 1)
      (𝓝 ‖cexp (-fadInt x w (1 / 2))‖) :=
    ((hF.tendsto.comp hlimw).neg.cexp).norm
  have hlim2 : Tendsto (fun s ↦ Real.exp (63 * π) * ‖cexp (n49_G (ws s) / (-2 * π * I * x))‖)
      (𝓝[<] 1) (𝓝 (Real.exp (63 * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖)) :=
    ((hG.div_const _).cexp.norm).const_mul _
  refine le_of_tendsto_of_tendsto hlim1 hlim2 ?_
  filter_upwards [hev] with s ⟨hs0, hs1⟩
  refine n49_B_right_open hx0 hx hcone (by rw [hre_s]; exact hre) ?_
  rw [him_s, abs_mul, abs_of_nonneg hs0, h]
  nlinarith

/-- **Lemma B (i)** on the closed strip, with `‖x‖ ≤ 2·Re x`. -/
theorem n49_lemmaB_i_cone {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {w : ℂ} (him : |w.im| ≤ π) :
    ‖cexp (-fadInt x w (1 / 2))‖ ≤
      Real.exp (63 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  rcases le_or_gt w.re 0 with hre | hre
  · refine (n49_B_left hx0 hx hcone hre him).trans ?_
    gcongr; linarith
  refine (n49_B_right hx0 hx hcone hre.le him).trans ?_
  gcongr
  rcases him.lt_or_eq with h | h
  · rw [n49_G_eq hre.le h]
  rcases abs_eq hpi.le |>.1 h with h1 | h1
  · rw [n49_G_edge_top hre h1]
  · rw [Complex.norm_exp, Complex.norm_exp]
    exact Real.exp_le_exp.2 (n49_G_edge_bot (n49_re_pos hx0 hcone) hre h1)

/-! ### Lemma B (ii) -/

lemma n49_norm_exp_sub_one {z : ℂ} {M : ℝ} (hz : ‖z‖ ≤ M) :
    ‖cexp z - 1‖ ≤ (Real.exp M + 2) * ‖z‖ := by
  rcases le_or_gt ‖z‖ 1 with h | h
  · refine (Complex.norm_exp_sub_one_le h).trans ?_
    nlinarith [Real.exp_pos M, norm_nonneg z]
  · calc ‖cexp z - 1‖ ≤ ‖cexp z‖ + 1 := by
          refine (norm_sub_le _ _).trans ?_; rw [norm_one]
      _ ≤ Real.exp M + 1 := by
          rw [Complex.norm_exp]
          gcongr
          exact (Complex.re_le_norm z).trans hz
      _ ≤ (Real.exp M + 2) * ‖z‖ := by nlinarith [Real.exp_pos M]

lemma n49_exp_eq_mul {a b E : ℂ} (h : a = b + E) {M : ℝ} (hE : ‖E‖ ≤ M) :
    ‖cexp a - cexp b‖ ≤ (Real.exp M + 2) * ‖E‖ * ‖cexp b‖ := by
  rw [h, Complex.exp_add, show cexp b * cexp E - cexp b = cexp b * (cexp E - 1) by ring,
    norm_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right (n49_norm_exp_sub_one hE) (norm_nonneg _)

/-- **Lemma B (ii)** with `‖x‖ ≤ 2·Re x`: for `0 < ε` there is `C` such that
`|e^{−Λ(w)} − e^{Li₂(−e^w)/t}| ≤ C|t|·|e^{Li₂(−e^w)/t}|` for `|Im w| ≤ π − ε`. -/
theorem n49_lemmaB_ii_cone {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → ‖x‖ ≤ 2 * x.re → ∀ w : ℂ,
      |w.im| ≤ π - ε →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        C * ‖-2 * π * I * x‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  set K : ℝ := 42 * π / ε + 84
  have hK : 0 < K := by positivity
  refine ⟨(Real.exp (K / 4) + 2) * K / (2 * π), by positivity, ?_⟩
  intro x hx0 hx hcone w hw
  have hnt : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]; ring
  have hfin : ∀ E : ℂ, ‖E‖ ≤ K * ‖x‖ →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        (Real.exp (K / 4) + 2) * ‖E‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        (Real.exp (K / 4) + 2) * K / (2 * π) * ‖-2 * π * I * x‖ *
          ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
    intro E hE h
    refine h.trans (le_of_eq_of_le rfl ?_)
    rw [hnt]
    have : (Real.exp (K / 4) + 2) * K / (2 * π) * (2 * π * ‖x‖) =
        (Real.exp (K / 4) + 2) * (K * ‖x‖) := by field_simp
    rw [this]
    gcongr
  have hKx : K * ‖x‖ ≤ K / 4 := by nlinarith
  rcases le_or_gt w.re 0 with hre | hre
  · set E := fadInt x w (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)
    have hE := n49_fad_small hx0 hx hcone hε hw
    have hE' : ‖-E‖ ≤ K * ‖x‖ := by
      rw [norm_neg]
      have h1 : Real.exp (w.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      have h2 : 42 * π * ‖x‖ * Real.exp (w.re / 2) / ε ≤ 42 * π / ε * ‖x‖ := by
        rw [div_le_iff₀ hε, div_mul_eq_mul_div, div_mul_cancel₀ _ hε.ne']
        have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 42 * π * ‖x‖)
        linarith
      have h3 : 42 * π / ε * ‖x‖ ≤ K * ‖x‖ := by
        gcongr; simp only [K]; linarith
      linarith
    exact hfin (-E) hE' (n49_exp_eq_mul (by simp only [E]; ring) (hE'.trans hKx))
  · have hxr := n49_re_pos hx0 hcone
    have hcx := half_lt_inv_re_cone hx0 hx hcone
    have him : |w.im| < π := by linarith
    set t : ℂ := -2 * π * I * x
    have hinv := n49_inversion hxr hcx him
    set E1 := fadInt x (-w) (1 / 2) + Li2c (-cexp (-w)) / t
    set E0 := fadInt x 0 (1 / 2) + Li2c (-cexp 0) / t
    have hE1 : ‖E1‖ ≤ 42 * π / ε * ‖x‖ := by
      have h := n49_fad_small hx0 hx hcone hε (w := -w) (by rw [neg_im, abs_neg]; exact hw)
      have h1 : Real.exp ((-w).re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by simp; linarith)
      refine h.trans ?_
      rw [div_le_iff₀ hε, div_mul_eq_mul_div, div_mul_cancel₀ _ hε.ne']
      have := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 42 * π * ‖x‖)
      linarith
    have hE0 : ‖E0‖ ≤ 42 * ‖x‖ := by
      have h := n49_fad_small hx0 hx hcone hpi (w := 0) (by simp)
      simp only [zero_re, zero_div, Real.exp_zero, mul_one] at h
      refine h.trans (le_of_eq ?_); field_simp
    have hB : cexp (-fadInt x (-w) (1 / 2)) ≠ 0 := Complex.exp_ne_zero _
    have hA : cexp (-fadInt x w (1 / 2)) = cexp (-fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2) +
        -(w ^ 2 / (2 * t)) - -fadInt x (-w) (1 / 2)) := by
      rw [Complex.exp_sub, Complex.exp_add, Complex.exp_add, eq_div_iff hB, hinv]; ring
    have hrefl := n49_Li2c_reflect him
    have hEE : ‖E1 - 2 * E0‖ ≤ K * ‖x‖ := by
      calc ‖E1 - 2 * E0‖ ≤ ‖E1‖ + 2 * ‖E0‖ := by
            refine (norm_sub_le _ _).trans ?_; rw [norm_mul, Complex.norm_ofNat]
        _ ≤ K * ‖x‖ := by simp only [K]; nlinarith
    have heq : -fadInt x 0 (1 / 2) + -fadInt x 0 (1 / 2) + -(w ^ 2 / (2 * t)) -
        -fadInt x (-w) (1 / 2) = Li2c (-cexp w) / t + (E1 - 2 * E0) := by
      simp only [E1, E0, Complex.exp_zero, n49_Li2c_neg_one]
      have hpi' : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
      have hLi : Li2c (-cexp w) = -((π : ℂ) ^ 2 / 6) - w ^ 2 / 2 - Li2c (-cexp (-w)) := by
        linear_combination hrefl
      rw [hLi]
      simp only [t]
      field_simp
      ring
    have hm := n49_exp_eq_mul heq (hEE.trans hKx)
    rw [← hA] at hm
    exact hfin (E1 - 2 * E0) hEE hm

/-! ### Lemma B (iii) -/

lemma n49_norm_f_le {x : ℂ} (hx0 : x ≠ 0) (hxi : 0 ≤ x.im) (harg : |arg x| ≤ π / 3)
    {δ₁ ρ : ℝ} (hδ0 : 0 ≤ δ₁) (hδ : δ₁ + arg x ≤ π / 2) (hρ : 0 ≤ ρ) (j : ℕ) :
    ‖n29_f x ((π : ℂ) * I - ρ * cexp (-(δ₁ * I))) j‖ ≤ 2 := by
  have hpi := Real.pi_pos
  set φ := arg x
  have hφ0 : 0 ≤ φ := Complex.arg_nonneg_iff.2 hxi
  have hφ1 : φ ≤ π / 3 := (le_abs_self _).trans harg
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hx : x = (‖x‖ : ℂ) * cexp (φ * I) := (Complex.norm_mul_exp_arg_mul_I x).symm
  have hre : (((π : ℂ) * I - ρ * cexp (-(δ₁ * I)) - 2 * π * I * (j : ℤ) - π * I) / x).re ≤ 0 := by
    have e : ((π : ℂ) * I - ρ * cexp (-(δ₁ * I)) - 2 * π * I * (j : ℤ) - π * I) / x =
        ((-(ρ : ℂ) * cexp (-(δ₁ * I)) - ((2 * π * j : ℝ) : ℂ) * I) * cexp (-(φ * I))) /
          (‖x‖ : ℂ) := by
      conv_lhs => rw [hx]
      have h1 := Complex.exp_ne_zero (φ * I)
      have h2 : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hn.ne'
      rw [Complex.exp_neg (φ * I)]
      push_cast
      field_simp
      ring
    rw [e, Complex.div_ofReal_re]
    refine div_nonpos_of_nonpos_of_nonneg ?_ hn.le
    rw [show -((δ₁ : ℂ) * I) = ((-δ₁ : ℝ) : ℂ) * I by push_cast; ring,
      show -((φ : ℂ) * I) = ((-φ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
      ← ofReal_sin]
    simp only [mul_re, sub_re, neg_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im,
      sub_im, neg_im, Real.cos_neg, Real.sin_neg, mul_zero, zero_mul, sub_zero, add_zero,
      zero_add, mul_one, neg_zero, neg_mul, mul_neg, neg_neg]
    have hc : 0 ≤ Real.cos (δ₁ + φ) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hδ
    have hs : 0 ≤ Real.sin φ := Real.sin_nonneg_of_nonneg_of_le_pi hφ0 (by linarith)
    rw [Real.cos_add] at hc
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    nlinarith [mul_nonneg hρ hc, mul_nonneg (mul_nonneg hpi.le hj) hs]
  rw [n29_f]
  calc ‖1 + cexp (((π : ℂ) * I - ρ * cexp (-(δ₁ * I)) - 2 * π * I * ((j : ℤ) : ℂ) - π * I) / x)‖
      ≤ ‖(1 : ℂ)‖ + ‖cexp (((π : ℂ) * I - ρ * cexp (-(δ₁ * I)) - 2 * π * I * ((j : ℤ) : ℂ) -
        π * I) / x)‖ := norm_add_le _ _
    _ ≤ 1 + 1 := by
        rw [norm_one, Complex.norm_exp]
        gcongr
        exact Real.exp_le_one_iff.2 (by exact_mod_cast hre)
    _ = 2 := by norm_num

/-- **Lemma B (iii)** with `‖x‖ ≤ 2·Re x`: on the ray `w = iπ − ρe^{−iδ₁}`, `ρ ≥ 0`,
`0 ≤ δ₁`, `δ₁ + arg x ≤ 90°`, `Im x ≥ 0`: `|1/Φ_b| ≤ e^{63π}·2^N·|e^{Li₂(−e^w)/t}|`, with `N`
the integer nearest to `Im w/(2π)` and `1 ≤ N ≤ 1 + ρ/(2π)`. -/
theorem n49_lemmaB_iii_cone {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    (hxi : 0 ≤ x.im) {δ₁ ρ : ℝ} (hδ0 : 0 ≤ δ₁) (hδ : δ₁ + arg x ≤ π / 2) (hρ : 0 ≤ ρ) :
    let w := (π : ℂ) * I - ρ * cexp (-(δ₁ * I))
    ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
      Real.exp (63 * π) * 2 ^ (n29_N w).toNat * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
      1 ≤ n29_N w ∧ (n29_N w : ℝ) ≤ 1 + ρ / (2 * π) := by
  intro w
  have hpi := Real.pi_pos
  have hcone := n49_cone_of_arg harg
  have hxr := n49_re_pos hx0 hcone
  have hb := n29_b_ne hxr
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast hpi.ne'
  have hδ1 : δ₁ ≤ π / 2 := by
    have : 0 ≤ arg x := Complex.arg_nonneg_iff.2 hxi
    linarith
  have hwre : w.re = -(ρ * Real.cos δ₁) := by
    simp only [w]
    rw [show -((δ₁ : ℂ) * I) = ((-δ₁ : ℝ) : ℂ) * I by push_cast; ring]
    simp only [sub_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re, I_re, mul_zero, zero_sub,
      Real.cos_neg]
  have hwim : w.im = π + ρ * Real.sin δ₁ := by
    simp only [w]
    rw [show -((δ₁ : ℂ) * I) = ((-δ₁ : ℝ) : ℂ) * I by push_cast; ring]
    simp only [sub_im, im_ofReal_mul, Complex.exp_ofReal_mul_I_im, I_im, mul_one, Real.sin_neg]
    ring
  have hsin : 0 ≤ Real.sin δ₁ := Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith)
  have hsin1 := Real.sin_le_one δ₁
  have hcos : 0 ≤ Real.cos δ₁ := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hδ1
  -- bounds for `N`
  have hN1 : 1 ≤ n29_N w := by
    rw [n29_N, Int.le_floor]
    push_cast
    rw [hwim]
    have : π / (2 * π) = 1 / 2 := by field_simp
    have h2 : 1 / 2 ≤ (π + ρ * Real.sin δ₁) / (2 * π) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [mul_nonneg hρ hsin]
    rw [add_div] at h2 ⊢
    linarith
  have hN2 : (n29_N w : ℝ) ≤ 1 + ρ / (2 * π) := by
    have := Int.floor_le (w.im / (2 * π) + 1 / 2)
    rw [← n29_N, hwim] at this
    refine this.trans ?_
    have : (π + ρ * Real.sin δ₁) / (2 * π) ≤ 1 / 2 + ρ / (2 * π) := by
      rw [div_le_iff₀ (by positivity)]; field_simp; nlinarith [mul_le_mul_of_nonneg_left hsin1 hρ]
    linarith
  refine ⟨?_, hN1, hN2⟩
  have hw' : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  rw [n29_Psi, hw', n29_T, n29_P, ite_eq_left (by omega : (0 : ℤ) ≤ n29_N w), norm_mul]
  set N := n29_N w
  set w' := w - 2 * π * I * N
  have hspec := n29_N_spec w
  have hw'im : |w'.im| ≤ π := by
    have : w'.im = w.im - 2 * π * N := by simp [w']
    rw [abs_le, this]; constructor <;> linarith [hspec.1, hspec.2]
  have hw're : w'.re ≤ 0 := by
    have : w'.re = w.re := by simp [w']
    rw [this, hwre]; nlinarith [mul_nonneg hρ hcos]
  have hexp : cexp w' = cexp w := by
    simp only [w']
    rw [Complex.exp_sub, show 2 * (π : ℂ) * I * N = N * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have h1 := n49_B_left hx0 hx hcone hw're hw'im
  rw [hexp] at h1
  have hP : ‖∏ j ∈ Finset.range N.toNat, n29_f x w (j : ℤ)‖ ≤ 2 ^ N.toNat := by
    refine (Finset.norm_prod_le _ _).trans ?_
    calc ∏ j ∈ Finset.range N.toNat, ‖n29_f x w (j : ℤ)‖ ≤ ∏ _j ∈ Finset.range N.toNat, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _)
            (fun j _ ↦ n49_norm_f_le hx0 hxi harg hδ0 hδ hρ j)
      _ = 2 ^ N.toNat := by simp
  calc ‖cexp (-fadInt x w' (1 / 2))‖ * ‖∏ j ∈ Finset.range N.toNat, n29_f x w (j : ℤ)‖ ≤
        (Real.exp (21 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) * 2 ^ N.toNat :=
        mul_le_mul h1 hP (norm_nonneg _) (by positivity)
    _ ≤ Real.exp (63 * π) * 2 ^ N.toNat * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ := by
        rw [mul_right_comm, mul_comm (Real.exp (21 * π))]
        rw [mul_comm (Real.exp (63 * π))]
        gcongr; linarith

/-- **Lemma B** of v19: for `0 < |x| ≤ ¼` with `|arg x| ≤ 60°`, `t = −2πix`, constants
independent of `x`:

* (i) on the closed strip `|Im w| ≤ π`, for every `Re w`:
  `1/|Φ_b| ≤ C·|exp(Li₂(−e^w)/t)|`, `C = e^{63π}`;
* (ii) for `0 < ε₁ ≤ π` there is `C′` with `|1/Φ_b − exp(Li₂(−e^w)/t)| ≤ C′|t|·|exp(Li₂/t)|`
  for `|Im w| ≤ π − ε₁`, that is `1/Φ_b = exp(Li₂(−e^w)/t)·(1 + O(|t|))` uniformly;
* (iii) if also `0 ≤ arg x`, on the ray `w = iπ − ρe^{−iδ₁}` (`ρ ≥ 0`, `0 ≤ δ₁`,
  `δ₁ + arg x ≤ 90°`): `1/|Φ_b| ≤ C·2^N·|exp(Li₂(−e^w)/t)|` with `N` the integer nearest to
  `Im w/(2π)`, `1 ≤ N ≤ 1 + ρ/(2π)`.

Scope: (i), (ii) on `|arg x| ≤ 60°` (the text: `0 ≤ arg x ≤ 60°`), (iii) as in the text with
`δ₁ ≥ 0`. In the strip `1/Φ_b = exp(−fadInt x w (1/2))`; on the ray `1/Φ_b(y)` is the
continuation `n29_Psi x (1/2) y` at `y = w/(2πb)`. `Li₂ = Li2c` is the principal branch; at
`Re w > 0`, `Im w = ±π` the point `−e^w` lies on the cut, where `Li2c` is the value from below
(`n49_tendsto_Li2c_cut`), so at `Im w = π` the bound is the continuous one and at `Im w = −π` it
is weaker by the factor `|e^{2πi·Re w/t}|`; the text leaves this convention open. (ii) is proved
directly from the integral (the remainder `1/sinh u − 1/u = O(u)`), not via Lemma S of v16.
[formalises: v19 Lemma B] -/
theorem n49_lemmaB :
    (∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 → ∀ w : ℂ, |w.im| ≤ π →
      ‖cexp (-fadInt x w (1 / 2))‖ ≤
        Real.exp (63 * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ π → ∃ C : ℝ, 0 < C ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 →
      |arg x| ≤ π / 3 → ∀ w : ℂ, |w.im| ≤ π - ε →
      ‖cexp (-fadInt x w (1 / 2)) - cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ≤
        C * ‖-2 * π * I * x‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) ∧
    (∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 → 0 ≤ arg x → ∀ δ₁ ρ : ℝ, 0 ≤ δ₁ →
      δ₁ + arg x ≤ π / 2 → 0 ≤ ρ →
      let w := (π : ℂ) * I - ρ * cexp (-(δ₁ * I))
      ‖n29_Psi x (1 / 2) (w / (2 * π * z9_b x))‖ ≤
        Real.exp (63 * π) * 2 ^ (n29_N w).toNat * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ ∧
      1 ≤ n29_N w ∧ (n29_N w : ℝ) ≤ 1 + ρ / (2 * π)) := by
  refine ⟨fun x hx0 hx harg w hw ↦ n49_lemmaB_i_cone hx0 hx (n49_cone_of_arg harg) hw,
    fun ε hε _ ↦ ?_, fun x hx0 hx harg ha δ₁ ρ hδ0 hδ hρ ↦
      n49_lemmaB_iii_cone hx0 hx harg (Complex.arg_nonneg_iff.1 ha) hδ0 hδ hρ⟩
  obtain ⟨C, hC, h⟩ := n49_lemmaB_ii_cone hε
  exact ⟨C, hC, fun x hx0 hx harg w hw ↦ h x hx0 hx (n49_cone_of_arg harg) w hw⟩

end MockTheta.N49
