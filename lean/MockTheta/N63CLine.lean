module

public import MockTheta.N63CShift
public import MockTheta.N49Li2
import Mathlib.Tactic

/-!
# v252 Theorem 279, Step 1: the effective potential on the `−45°` lines and (L1)

Notation of v252 Step 1: `V_L(w; α) = n53_Va α w = −w²/2 − 2πiαw + Li₂(−e^w)`,
`V_R(w; α) = n63_c_VR α w = −w² − 2πiαw − Li₂(−e^{−w}) − π²/6`, and

  `V_eff = V_L` on `Re w ≤ 0`, `V_eff = V_R` on `Re w > 0`  (`n63_c_Veff`),

with first and second derivatives `n63_c_V1`, `n63_c_V2` (piecewise:
`V_L′ = −w − 2πiα − log(1 + e^w)`, `V_L″ = −1 − e^w/(1 + e^w)`,
`V_R′ = −2w − 2πiα − log(1 + e^{−w})`, `V_R″ = −2 + e^{−w}/(1 + e^{−w})`).
On the strip `|Im w| < π`, `V_L = V_R` (dilogarithm reflection `N49.n49_Li2c_reflect`) and
`V_L′ = V_R′` (`N49.n49_log_one_add_exp`), so `V_eff` is holomorphic at every point of a line
`w₀ + ℝd` that crosses `Re w = 0` inside the strip.

* `n63_c_hasDerivAt_Veff`, `n63_c_hasDerivAt_V1`: `V_eff′ = V1`, `V1′ = V2` at every `w` with
  `Re w ≠ 0` or `|Im w| < π`;
* `n63_c_V2_left`, `n63_c_V2_right`: `Re V_L″ ≤ −1/10` if `Re w ≤ 0` and
  (`cos Im w ≥ −0.93` or `Re w ≤ −1`); `Re V_R″ ≤ −3/2` for `Re w > 0`
  (`H″ = Re V_eff″` along a `−45°` line, `d² = −i`);
* `n63_c_concave`: a `C²` function with `H″ ≤ −κ` and `H′(0) = 0` has `H(s) ≤ H(0) − κs²/2`;
* `n63_c_L1`: **(L1) on `w₀ + ℝd`**: if `V1(w₀) = 0`, `|Re w₀ + Im w₀| < π`, and every point
  of the line with `Re w ≤ 0` satisfies the hypothesis of `n63_c_V2_left`, then
  `Im V_eff(w₀ + sd) − Im V_eff(w₀) ≥ s²/20`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.N46 MockTheta.N47 MockTheta.N49 MockTheta.N53

/-- `V_eff`. -/
def n63_c_Veff (α : ℝ) (w : ℂ) : ℂ := if w.re ≤ 0 then n53_Va α w else n63_c_VR α w

/-- The left first derivative `V_L′`. -/
def n63_c_VL1 (α : ℝ) (w : ℂ) : ℂ := -w - 2 * π * I * α - Complex.log (1 + cexp w)

/-- The right first derivative `V_R′`. -/
def n63_c_VR1 (α : ℝ) (w : ℂ) : ℂ := -(2 * w) - 2 * π * I * α - Complex.log (1 + cexp (-w))

/-- `V_eff′`. -/
def n63_c_V1 (α : ℝ) (w : ℂ) : ℂ := if w.re ≤ 0 then n63_c_VL1 α w else n63_c_VR1 α w

/-- `V_eff″`. -/
def n63_c_V2 (w : ℂ) : ℂ :=
  if w.re ≤ 0 then -1 - cexp w / (1 + cexp w) else -2 + cexp (-w) / (1 + cexp (-w))

lemma n63_c_slit_L {w : ℂ} (h : w.re < 0 ∨ |w.im| < π) : 1 + cexp w ∈ slitPlane := by
  rcases h with h | h
  · refine mem_slitPlane_iff.2 (Or.inl ?_)
    have h1 : ‖cexp w‖ < 1 := by rw [Complex.norm_exp]; exact Real.exp_lt_one_iff.2 h
    have h2 := neg_abs_le (cexp w).re
    have h3 := abs_re_le_norm (cexp w)
    simp only [add_re, one_re]; linarith
  · exact QSeries.Analytic.one_add_exp_mem_slitPlane h

lemma n63_c_slit_R {w : ℂ} (h : 0 < w.re ∨ |w.im| < π) : 1 + cexp (-w) ∈ slitPlane := by
  refine n63_c_slit_L ?_
  rcases h with h | h
  · left; simp; linarith
  · right; simpa using h

lemma n63_c_hasDerivAt_VL (α : ℝ) {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) :
    HasDerivAt (n53_Va α) (n63_c_VL1 α w) w := by
  have hq : HasDerivAt (fun w : ℂ ↦ -(w ^ 2 / 2) - 2 * π * I * α * w)
      (-w - 2 * π * I * α) w := by
    have h1 := ((hasDerivAt_pow 2 w).div_const 2).fun_neg
    have h2 := (hasDerivAt_id' w).const_mul (2 * π * I * α)
    convert h1.fun_sub h2 using 1
    ring
  have h := hq.fun_add (n53_vl_hasDerivAt_Li2exp hw)
  convert h using 1
  · funext w; simp [n53_Va]
  · simp [n63_c_VL1]; ring

lemma n63_c_hasDerivAt_VR (α : ℝ) {w : ℂ} (hw : 1 + cexp (-w) ∈ slitPlane) :
    HasDerivAt (n63_c_VR α) (n63_c_VR1 α w) w := by
  have hq : HasDerivAt (fun w : ℂ ↦ -w ^ 2 - 2 * π * I * α * w)
      (-(2 * w) - 2 * π * I * α) w := by
    have h1 := (hasDerivAt_pow 2 w).fun_neg
    have h2 := (hasDerivAt_id' w).const_mul (2 * π * I * α)
    convert h1.fun_sub h2 using 1
    simp
  have hL : HasDerivAt (fun w : ℂ ↦ Li2c (-cexp (-w))) (Complex.log (1 + cexp (-w))) w := by
    have := (n53_vl_hasDerivAt_Li2exp hw).comp w (hasDerivAt_neg w)
    convert this using 1 <;> (try rfl) <;> ring
  have h := (hq.fun_sub hL).sub_const (π ^ 2 / 6 : ℂ)
  convert h using 1
  · funext w; simp [n63_c_VR]
  · simp [n63_c_VR1]

lemma n63_c_hasDerivAt_VL1 (α : ℝ) {w : ℂ} (hw : 1 + cexp w ∈ slitPlane) :
    HasDerivAt (n63_c_VL1 α) (-1 - cexp w / (1 + cexp w)) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + cexp w) (cexp w) w := (Complex.hasDerivAt_exp w).const_add 1
  have h2 := (h1.clog hw)
  have h3 : HasDerivAt (fun w : ℂ ↦ -w - 2 * π * I * α) (-1) w := by
    simpa using (hasDerivAt_id' w).neg.sub_const (2 * π * I * α)
  convert h3.sub h2 using 1
  funext w; simp [n63_c_VL1]

lemma n63_c_hasDerivAt_VR1 (α : ℝ) {w : ℂ} (hw : 1 + cexp (-w) ∈ slitPlane) :
    HasDerivAt (n63_c_VR1 α) (-2 + cexp (-w) / (1 + cexp (-w))) w := by
  have h1 : HasDerivAt (fun w : ℂ ↦ 1 + cexp (-w)) (-cexp (-w)) w := by
    have := ((Complex.hasDerivAt_exp (-w)).comp w (hasDerivAt_neg w)).const_add 1
    convert this using 1 <;> (try rfl) <;> ring
  have h2 := (h1.clog hw)
  have h3 : HasDerivAt (fun w : ℂ ↦ -(2 * w) - 2 * π * I * α) (-2) w := by
    have := ((hasDerivAt_id' w).const_mul 2).neg.sub_const (2 * π * I * α)
    simpa using this
  convert h3.sub h2 using 1
  · funext w; simp [n63_c_VR1]
  · rw [neg_div, sub_neg_eq_add]

/-- `V_L = V_R` on the strip. -/
lemma n63_c_VL_eq_VR (α : ℝ) {w : ℂ} (hw : |w.im| < π) : n53_Va α w = n63_c_VR α w := by
  have h := n49_Li2c_reflect hw
  simp only [n53_Va, n63_c_VR]
  linear_combination h

lemma n63_c_VL1_eq_VR1 (α : ℝ) {w : ℂ} (hw : |w.im| < π) : n63_c_VL1 α w = n63_c_VR1 α w := by
  have h := n49_log_one_add_exp hw
  simp only [n63_c_VL1, n63_c_VR1]
  rw [h]; ring

lemma n63_c_strip_nhds {w : ℂ} (hw : |w.im| < π) : {z : ℂ | |z.im| < π} ∈ 𝓝 w :=
  (isOpen_lt (continuous_abs.comp continuous_im) continuous_const).mem_nhds hw

lemma n63_c_Veff_ev_L (α : ℝ) {w : ℂ} (h : w.re < 0 ∨ |w.im| < π) :
    n63_c_Veff α =ᶠ[𝓝 w] n53_Va α := by
  rcases h with h | h
  · filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with z hz
    simp only [n63_c_Veff, if_pos (le_of_lt hz)]
  · filter_upwards [n63_c_strip_nhds h] with z hz
    unfold n63_c_Veff
    split_ifs
    · rfl
    · exact (n63_c_VL_eq_VR α hz).symm

lemma n63_c_Veff_ev_R (α : ℝ) {w : ℂ} (h : 0 < w.re) : n63_c_Veff α =ᶠ[𝓝 w] n63_c_VR α := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h] with z hz
  simp only [n63_c_Veff, if_neg (not_le.2 hz)]

lemma n63_c_V1_ev_L (α : ℝ) {w : ℂ} (h : w.re < 0 ∨ |w.im| < π) :
    n63_c_V1 α =ᶠ[𝓝 w] n63_c_VL1 α := by
  rcases h with h | h
  · filter_upwards [(isOpen_lt continuous_re continuous_const).mem_nhds h] with z hz
    simp only [n63_c_V1, if_pos (le_of_lt hz)]
  · filter_upwards [n63_c_strip_nhds h] with z hz
    unfold n63_c_V1
    split_ifs
    · rfl
    · exact (n63_c_VL1_eq_VR1 α hz).symm

lemma n63_c_V1_ev_R (α : ℝ) {w : ℂ} (h : 0 < w.re) : n63_c_V1 α =ᶠ[𝓝 w] n63_c_VR1 α := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds h] with z hz
  simp only [n63_c_V1, if_neg (not_le.2 hz)]

/-- `V_eff′ = V1` off the junction outside the strip. -/
theorem n63_c_hasDerivAt_Veff (α : ℝ) {w : ℂ} (h : w.re ≠ 0 ∨ |w.im| < π) :
    HasDerivAt (n63_c_Veff α) (n63_c_V1 α w) w := by
  rcases lt_or_ge 0 w.re with hr | hr
  · rw [show n63_c_V1 α w = n63_c_VR1 α w by simp [n63_c_V1, not_le.2 hr]]
    exact (n63_c_hasDerivAt_VR α (n63_c_slit_R (Or.inl hr))).congr_of_eventuallyEq
      (n63_c_Veff_ev_R α hr)
  · have hL : w.re < 0 ∨ |w.im| < π := by
      rcases h with h | h
      · left; exact lt_of_le_of_ne hr h
      · right; exact h
    rw [show n63_c_V1 α w = n63_c_VL1 α w by simp [n63_c_V1, hr]]
    exact (n63_c_hasDerivAt_VL α (n63_c_slit_L hL)).congr_of_eventuallyEq (n63_c_Veff_ev_L α hL)

theorem n63_c_hasDerivAt_V1 (α : ℝ) {w : ℂ} (h : w.re ≠ 0 ∨ |w.im| < π) :
    HasDerivAt (n63_c_V1 α) (n63_c_V2 w) w := by
  rcases lt_or_ge 0 w.re with hr | hr
  · rw [show n63_c_V2 w = -2 + cexp (-w) / (1 + cexp (-w)) by simp [n63_c_V2, not_le.2 hr]]
    exact (n63_c_hasDerivAt_VR1 α (n63_c_slit_R (Or.inl hr))).congr_of_eventuallyEq
      (n63_c_V1_ev_R α hr)
  · have hL : w.re < 0 ∨ |w.im| < π := by
      rcases h with h | h
      · left; exact lt_of_le_of_ne hr h
      · right; exact h
    rw [show n63_c_V2 w = -1 - cexp w / (1 + cexp w) by simp [n63_c_V2, hr]]
    exact (n63_c_hasDerivAt_VL1 α (n63_c_slit_L hL)).congr_of_eventuallyEq (n63_c_V1_ev_L α hL)

/-! ### The second derivative -/

/-- `Re(u/(1 + u)) = (Re u + |u|²)/|1 + u|²`. -/
lemma n63_c_re_frac (u : ℂ) : (u / (1 + u)).re = (u.re + normSq u) / normSq (1 + u) := by
  rw [div_re]
  simp only [add_re, one_re, add_im, one_im, zero_add, normSq_apply]
  ring

lemma n63_c_cos_ge {θ : ℝ} (h1 : -2.75 ≤ θ) (h2 : θ ≤ 2.75) : -0.93 ≤ Real.cos θ := by
  have hpi := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hc : Real.cos 2.75 ≤ Real.cos |θ| :=
    Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg θ) (by linarith) (abs_le.2 ⟨by linarith, h2⟩)
  rw [Real.cos_abs] at hc
  have e : Real.cos 2.75 = -Real.cos (π - 2.75) := by rw [Real.cos_pi_sub]; ring
  have hb := Real.cos_bound (x := π - 2.75) (abs_le.2 ⟨by linarith, by linarith⟩)
  have hy : (0.39 : ℝ) ≤ π - 2.75 := by linarith
  have habs : |π - 2.75| = π - 2.75 := abs_of_pos (by linarith)
  rw [habs] at hb
  have hy1 : π - 2.75 ≤ 0.4 := by linarith [Real.pi_lt_d2]
  have h4 : (π - 2.75) ^ 4 ≤ 0.4 ^ 4 := by gcongr
  have h22 : (0.39 : ℝ) ^ 2 ≤ (π - 2.75) ^ 2 := by gcongr
  have := (abs_le.1 hb).2
  nlinarith

/-- **The left second derivative**: `Re(−1 − u/(1 + u)) ≤ −1/10`. -/
theorem n63_c_V2_left {w : ℂ} (hre : w.re ≤ 0) (h : -0.93 ≤ Real.cos w.im ∨ w.re ≤ -1) :
    (-1 - cexp w / (1 + cexp w)).re ≤ -1 / 10 := by
  set u := cexp w with hu
  have hρ : ‖u‖ = Real.exp w.re := Complex.norm_exp w
  have hure : u.re = Real.exp w.re * Real.cos w.im := Complex.exp_re w
  have hnu : normSq u = Real.exp w.re ^ 2 := by rw [Complex.normSq_eq_norm_sq, hρ]  -- `|u|² = ρ²`
  set ρ := Real.exp w.re with hρdef
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ ≤ 1 := Real.exp_le_one_iff.2 hre
  have hc1 := Real.cos_le_one w.im
  have hcm := Real.neg_one_le_cos w.im
  have hn1 : normSq (1 + u) = 1 + 2 * u.re + normSq u := by
    rw [normSq_apply, normSq_apply]; simp; ring
  -- the key quadratic inequality `1.9ρ² + 2.8·Re u + 0.9 ≥ 0` and `|1 + u|² > 0`
  have key : 0 ≤ 1.9 * ρ ^ 2 + 2.8 * u.re + 0.9 ∧ 0 < 1 + 2 * u.re + ρ ^ 2 := by
    rw [hure]
    rcases h with h | h
    · have h1 := mul_le_mul_of_nonneg_left h hρ0.le
      constructor
      · nlinarith [sq_nonneg (ρ - 0.685)]
      · nlinarith [sq_nonneg (ρ - 0.93)]
    · have : ρ ≤ Real.exp (-1) := Real.exp_le_exp.2 h
      have : Real.exp (-1) < 0.37 := by
        have := Real.exp_one_gt_d9
        rw [Real.exp_neg]; rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]; linarith
      have h1 := mul_le_mul_of_nonneg_left hcm hρ0.le
      constructor
      · nlinarith
      · nlinarith
  obtain ⟨key, hpos⟩ := key
  simp only [sub_re, neg_re, one_re]
  rw [n63_c_re_frac, hnu, hn1, hnu]
  have : -((u.re + ρ ^ 2) / (1 + 2 * u.re + ρ ^ 2)) ≤ 9 / 10 := by
    rw [neg_le, le_div_iff₀ hpos]; nlinarith
  linarith

/-- **The right second derivative**: `Re(−2 + v/(1 + v)) ≤ −3/2` for `Re w > 0`. -/
theorem n63_c_V2_right {w : ℂ} (hre : 0 < w.re) :
    (-2 + cexp (-w) / (1 + cexp (-w))).re ≤ -3 / 2 := by
  set v := cexp (-w) with hv
  have hρ : ‖v‖ < 1 := by
    rw [hv, Complex.norm_exp]; exact Real.exp_lt_one_iff.2 (by simp; linarith)
  have hn : normSq v < 1 := by rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg v]
  have hn0 := normSq_nonneg v
  have hvre := abs_re_le_norm v
  have hn1 : normSq (1 + v) = 1 + 2 * v.re + normSq v := by
    rw [normSq_apply, normSq_apply]; simp; ring
  have hnv : normSq v = ‖v‖ ^ 2 := Complex.normSq_eq_norm_sq v
  have hpos : 0 < normSq (1 + v) := by
    rw [hn1, hnv]; nlinarith [neg_abs_le v.re, norm_nonneg v]
  have e : (-2 + v / (1 + v)).re = -2 + (v / (1 + v)).re := by simp
  rw [e, n63_c_re_frac]
  have : (v.re + normSq v) / normSq (1 + v) ≤ 1 / 2 := by
    rw [div_le_iff₀ hpos, hn1]; nlinarith
  linarith

/-! ### Concavity and (L1) -/

/-- **`C²` with `H″ ≤ −κ`, `H′(0) = 0` gives `H(s) ≤ H(0) − κs²/2`.** -/
theorem n63_c_concave {H H1 H2 : ℝ → ℝ} {κ : ℝ} (hH : ∀ s, HasDerivAt H (H1 s) s)
    (hH1 : ∀ s, HasDerivAt H1 (H2 s) s) (hH2 : ∀ s, H2 s ≤ -κ) (h0 : H1 0 = 0) (s : ℝ) :
    H s ≤ H 0 - κ / 2 * s ^ 2 := by
  set g : ℝ → ℝ := fun s ↦ H s + κ / 2 * s ^ 2 with hg
  set g1 : ℝ → ℝ := fun s ↦ H1 s + κ * s with hg1
  have hgd : ∀ s, HasDerivAt g (g1 s) s := by
    intro s
    have := (hH s).add (((hasDerivAt_pow 2 s).const_mul (κ / 2)))
    convert this using 1; simp [g1]; ring
  have hg1d : ∀ s, HasDerivAt g1 (H2 s + κ) s := by
    intro s
    have := (hH1 s).add ((hasDerivAt_id s).const_mul κ)
    convert this using 1
    · funext y; simp [g1]
    · simp
  have hanti : Antitone g1 :=
    antitone_of_deriv_nonpos (fun s ↦ (hg1d s).differentiableAt) fun s ↦ by
      rw [(hg1d s).deriv]; linarith [hH2 s]
  have hg10 : g1 0 = 0 := by simp [g1, h0]
  have hgdiff : Differentiable ℝ g := fun s ↦ (hgd s).differentiableAt
  have key : g s ≤ g 0 := by
    rcases le_total 0 s with hs | hs
    · have := antitoneOn_of_deriv_nonpos (convex_Ici 0) hgdiff.continuous.continuousOn
        hgdiff.differentiableOn (fun y hy ↦ by
          rw [interior_Ici] at hy
          rw [(hgd y).deriv]; have := hanti (le_of_lt hy); rw [hg10] at this; exact this)
      exact this (Set.mem_Ici.2 le_rfl) hs hs
    · have := monotoneOn_of_deriv_nonneg (convex_Iic 0) hgdiff.continuous.continuousOn
        hgdiff.differentiableOn (fun y hy ↦ by
          rw [interior_Iic] at hy
          rw [(hgd y).deriv]; have := hanti (le_of_lt hy); rw [hg10] at this; exact this)
      exact this hs (Set.mem_Iic.2 le_rfl) hs
  simp only [g] at key
  linarith

/-- **(L1) on `w₀ + ℝd`.** -/
theorem n63_c_L1 (α : ℝ) {w₀ : ℂ} (hcrit : n63_c_V1 α w₀ = 0) (hη : |w₀.re + w₀.im| < π)
    (hleft : ∀ s : ℝ, (w₀ + s * n63_c_d).re ≤ 0 →
      -0.93 ≤ Real.cos (w₀ + s * n63_c_d).im ∨ (w₀ + s * n63_c_d).re ≤ -1) (s : ℝ) :
    s ^ 2 / 20 ≤ (n63_c_Veff α (w₀ + s * n63_c_d)).im - (n63_c_Veff α w₀).im := by
  have hd := n63_c_d_sq
  -- every point of the line is admissible
  have hadm : ∀ σ : ℝ, (w₀ + σ * n63_c_d).re ≠ 0 ∨ |(w₀ + σ * n63_c_d).im| < π := by
    intro σ
    by_cases h : (w₀ + σ * n63_c_d).re = 0
    · right
      have hs : (w₀ + σ * n63_c_d).re + (w₀ + σ * n63_c_d).im = w₀.re + w₀.im := by
        simp [n63_c_d_re, n63_c_d_im]; ring
      rw [h, zero_add] at hs; rw [hs]; exact hη
    · left; exact h
  set H : ℝ → ℝ := fun σ ↦ -(n63_c_Veff α (w₀ + σ * n63_c_d)).im
  set H1 : ℝ → ℝ := fun σ ↦ -(n63_c_V1 α (w₀ + σ * n63_c_d) * n63_c_d).im
  set H2 : ℝ → ℝ := fun σ ↦ (n63_c_V2 (w₀ + σ * n63_c_d)).re
  have hline : ∀ σ : ℝ, HasDerivAt (fun σ : ℝ ↦ w₀ + (σ : ℂ) * n63_c_d) n63_c_d σ := by
    intro σ
    have := (((hasDerivAt_id σ).ofReal_comp).mul_const n63_c_d).const_add w₀
    simpa using this
  have hH : ∀ σ, HasDerivAt H (H1 σ) σ := by
    intro σ
    have h1' : HasDerivAt (fun σ : ℝ ↦ n63_c_Veff α (w₀ + σ * n63_c_d))
        (n63_c_V1 α (w₀ + σ * n63_c_d) * n63_c_d) σ := by
      have := (n63_c_hasDerivAt_Veff α (hadm σ)).comp (σ : ℂ)
        ((hasDerivAt_id (σ : ℂ)).mul_const n63_c_d |>.const_add w₀)
      simp only [id, one_mul] at this
      exact this.comp_ofReal
    have := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ h1').neg
    convert this using 1
    · funext y; simp [H]
    · simp [H1]
  have hH1 : ∀ σ, HasDerivAt H1 (H2 σ) σ := by
    intro σ
    have h1' : HasDerivAt (fun σ : ℝ ↦ n63_c_V1 α (w₀ + σ * n63_c_d) * n63_c_d)
        (n63_c_V2 (w₀ + σ * n63_c_d) * n63_c_d * n63_c_d) σ := by
      have := (n63_c_hasDerivAt_V1 α (hadm σ)).comp (σ : ℂ)
        ((hasDerivAt_id (σ : ℂ)).mul_const n63_c_d |>.const_add w₀)
      simp only [id, one_mul] at this
      exact this.comp_ofReal.mul_const n63_c_d
    have := (Complex.imCLM.hasFDerivAt.comp_hasDerivAt σ h1').neg
    convert this using 1
    · funext y; simp [H1]
    · simp only [H2]
      rw [mul_assoc, ← sq, hd]
      simp
  have hH2 : ∀ σ, H2 σ ≤ -(1 / 10) := by
    intro σ
    simp only [H2, n63_c_V2]
    split_ifs with h
    · have := n63_c_V2_left h (hleft σ h); linarith
    · have := n63_c_V2_right (not_le.1 h); linarith
  have h0 : H1 0 = 0 := by simp [H1, hcrit]
  have := n63_c_concave hH hH1 hH2 h0 s
  simp only [H, ofReal_zero, zero_mul, add_zero] at this
  linarith

end MockTheta.N63
