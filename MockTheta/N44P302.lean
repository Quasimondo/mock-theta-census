module

public import MockTheta.Z10P302b
import Mathlib.Tactic

/-!
# v231 Lemma P302: the saddle of `V_α`, its value, and the bounds (c)–(e)

Assembly of the parts proved in `MockTheta/Z10Saddle.lean`, `Z10U.lean`, `Z10P302b.lean`, plus
the missing pieces:

* the root `w(α)` tends to `e^{−2πi/3}` as `α → ½⁻` (`n44_tendsto_w`), through the explicit
  form `w(β) = (−1 − i(−1 − 4e^{−2πiβ})^{1/2})/2` for `0 < β < ½` (`n44_W_eq`);
* `Φ*` extended to `[0, ½]` by `Φ*(½) = Re V_{1/2}(2πi/3) = −π²/3` (`n44_Phi`), continuous and
  strictly decreasing on `[0, ½]` with exactly one zero in `(0, ½)`;
* the sharp constant `−2 + 2/√3` in (c), and the bounds `U(s) ≤ s·log 2`, `U(s) ≤ π²/12 − s²/2`
  of (e).
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N44

open MockTheta.V189 MockTheta.Z8 MockTheta.Z2 MockTheta.Z10

/-! ### (a) -/

lemma n44_Xs_mem {α : ℝ} (hα : |α| < 1 / 2) {w : ℂ} (hw : w ^ 2 + w = cexp (-(2 * π * I * α)))
    (hw1 : ‖w‖ < 1) : z10_Xs w ∈ z10_St := by
  have := (z10_Xs_facts hα hw hw1).2.2.1
  simp only [z10_St, mem_ofPred_eq]
  linarith [Real.pi_pos]

/-- `V_α′(X) = 2πiα + U′(X)` on the strip. -/
lemma n44_hasDerivAt_V (α : ℝ) {X : ℂ} (hX : X ∈ z10_St) :
    HasDerivAt (z10_V α) (2 * π * I * α + z8_U1 X) X := by
  have h0 : HasDerivAt (fun X : ℂ ↦ 2 * π * I * (α : ℂ) * X) (2 * π * I * α) X := by
    simpa using (hasDerivAt_id X).const_mul (2 * π * I * (α : ℂ))
  exact h0.add (z10_hasDerivAt_U hX)

lemma n44_hasDerivAt_V1 (α : ℝ) {X : ℂ} (hX : X ∈ z10_St) :
    HasDerivAt (fun X ↦ 2 * π * I * α + z8_U1 X) (z8_U2 X) X :=
  (z10_hasDerivAt_U1 hX).const_add _

lemma n44_Xs_gold : z10_Xs ((zf_wφ : ℝ) : ℂ) = ((Real.log Real.goldenRatio : ℝ) : ℂ) := by
  rw [z10_Xs, ← Complex.ofReal_log (by rw [z8_wφ_eq]; positivity), z8_wφ_eq, Real.log_inv]
  push_cast; ring

/-- The point `2πi/3`. -/
def n44_Xh : ℂ := ((2 * π / 3 : ℝ) : ℂ) * I

lemma n44_Xh_im : n44_Xh.im = 2 * π / 3 := by simp [n44_Xh]

lemma n44_Xh_mem : n44_Xh ∈ z10_St := by
  simp only [z10_St, mem_ofPred_eq, n44_Xh_im]
  rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos]

lemma n44_Xs_half : z10_Xs (cexp (-n44_Xh)) = n44_Xh := by
  rw [z10_Xs, Complex.log_exp] <;> simp [n44_Xh] <;> linarith [Real.pi_pos]

/-- **Lemma P302 (a)** of v231: for `0 ≤ α < ½` the root `w` of `w² + w = e^{−2πiα}` with
`|w| < 1` exists and is unique; `X* = −log w = s* + iy*` has `s* > 0`, `0 ≤ y* < 2π/3`, `y* > 0`
for `α > 0`, `V_α′(X*) = 0` and `V_α″(X*) = −(1 + 2w)/(1 + w)`; at `α = 0`, `w = 1/φ` and
`X* = log φ`; at `α = ½`, `w = e^{−2πi/3}` gives `X* = 2πi/3` and `V_{1/2}′(X*) = 0`.

[formalises: v231 Lemma P302 (a)]

Scope: `V_α(X) = 2πiαX + U(X)` is `z10_V`, `X* = −log w` is `z10_Xs w` (principal log),
`V_α′ = 2πiα + U′` with `U′ = z8_U1`, `U″ = z8_U2`; the derivatives are complex derivatives. -/
theorem n44_P302_a :
    (∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
      (∃! w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) ∧ ‖w‖ < 1) ∧
      ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) → ‖w‖ < 1 →
        0 < (z10_Xs w).re ∧ 0 ≤ (z10_Xs w).im ∧ (z10_Xs w).im < 2 * π / 3 ∧
        (0 < α → 0 < (z10_Xs w).im) ∧ HasDerivAt (z10_V α) 0 (z10_Xs w) ∧
        HasDerivAt (fun X ↦ 2 * π * I * α + z8_U1 X) (-((1 + 2 * w) / (1 + w))) (z10_Xs w)) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((0 : ℝ) : ℂ))) → ‖w‖ < 1 →
      w = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ∧ z10_Xs w = ((Real.log Real.goldenRatio : ℝ) : ℂ)) ∧
    z10_Xs (cexp (-n44_Xh)) = n44_Xh ∧ HasDerivAt (z10_V (1 / 2)) 0 n44_Xh := by
  have hgold : ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((0 : ℝ) : ℂ))) → ‖w‖ < 1 →
      w = ((zf_wφ : ℝ) : ℂ) := fun w hw hw1 ↦ by
    obtain ⟨h1, h2⟩ := z10_wφ_spec
    exact z10_w_unique h1 h2 hw (z10_w_facts hw hw1).2.2.2.2.1
  refine ⟨fun α h0 h1 ↦ ?_, fun w hw hw1 ↦ ?_, n44_Xs_half, ?_⟩
  · have hα : |α| < 1 / 2 := abs_lt.2 ⟨by linarith, h1⟩
    refine ⟨?_, fun w hw hw1 ↦ ?_⟩
    · obtain ⟨w, hw, hw1⟩ := z10_w_exists hα
      exact ⟨w, ⟨hw, hw1⟩, fun w' hw' ↦ z10_w_unique hw hw1 hw'.1
        (z10_w_facts hw'.1 hw'.2).2.2.2.2.1⟩
    obtain ⟨hs, -, hy, -, hay, -⟩ := z10_Xs_facts hα hw hw1
    have hmem := n44_Xs_mem hα hw hw1
    have hpos : 0 < α → 0 < (z10_Xs w).im := fun ha ↦ by
      obtain ⟨h3, h4⟩ := z10_im_Xs_pos ha h1 hw hw1
      have := (z10_w_facts hw hw1).2.2.2.2.1
      simp at this
      nlinarith
    refine ⟨hs, ?_, (abs_lt.1 hy).2, hpos, ?_, ?_⟩
    · rcases h0.lt_or_eq with ha | ha
      · exact (hpos ha).le
      · subst ha
        rw [show ((0 : ℝ) : ℂ) = ((0 : ℝ) : ℂ) from rfl] at hw
        rw [hgold w hw hw1, n44_Xs_gold, ofReal_im]
    · have := n44_hasDerivAt_V α hmem
      rwa [z10_U1_Xs hα hw hw1, add_neg_cancel] at this
    · have := n44_hasDerivAt_V1 α hmem
      rwa [z10_U2_Xs hα hw hw1] at this
  · rw [hgold w hw hw1, n44_Xs_gold, z8_wφ_eq]; exact ⟨rfl, rfl⟩
  · have := n44_hasDerivAt_V (1 / 2) n44_Xh_mem
    rw [n44_Xh, z10_U1_half, add_neg_cancel] at this
    exact this

/-! ### (b): the limit at `½` -/

/-- `w(β) = (−1 − i(−g(β))^{1/2})/2`, `g(β) = 1 + 4e^{−2πiβ}`: the root for `0 < β < ½`. -/
def n44_W (β : ℝ) : ℂ := (-1 - I * (-z10_g β) ^ (1 / 2 : ℂ)) / 2

lemma n44_neg_g_im (β : ℝ) : (-z10_g β).im = 4 * Real.sin (2 * π * β) := by
  rw [z10_g, show -(2 * π * I * (β : ℂ)) = ((-(2 * π * β)) : ℝ) * I by push_cast; ring]
  simp only [neg_im, add_im, one_im, zero_add, mul_im, re_ofNat, im_ofNat, zero_mul, add_zero,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ring

lemma n44_neg_g_half : -z10_g (1 / 2) = 3 := by
  rw [z10_g, show -(2 * π * I * (((1 / 2 : ℝ)) : ℂ)) = -(π * I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

lemma n44_W_root (β : ℝ) : n44_W β ^ 2 + n44_W β = cexp (-(2 * π * I * β)) := by
  have hsq : ((-z10_g β) ^ (1 / 2 : ℂ)) ^ 2 = -z10_g β := by
    rw [one_div]; exact Complex.cpow_ofNat_inv_pow _ 2
  have hg : z10_g β = 1 + 4 * cexp (-(2 * π * I * (β : ℂ))) := rfl
  simp only [n44_W]
  linear_combination (I ^ 2 / 4) * hsq + hg / 4 - (z10_g β / 4) * I_sq

lemma n44_W_eq {β : ℝ} (h0 : 0 < β) (h1 : β < 1 / 2) : z10_wα β = n44_W β := by
  have hβ : |β| < 1 / 2 := abs_lt.2 ⟨by linarith, h1⟩
  obtain ⟨hw, hw1⟩ := z10_wα_spec hβ
  refine (z10_w_unique hw hw1 (n44_W_root β) ?_).symm
  set S := (-z10_g β) ^ (1 / 2 : ℂ) with hS
  have hs : 0 < Real.sin (2 * π * β) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos])
  have him : 0 < (-z10_g β).im := by rw [n44_neg_g_im]; positivity
  have hslit : -z10_g β ∈ slitPlane := Or.inr him.ne'
  have hre : 0 < S.re := z10_re_cpow_half_pos hslit
  have hsq : S ^ 2 = -z10_g β := by rw [hS, one_div]; exact Complex.cpow_ofNat_inv_pow _ 2
  have hSim : 0 < S.im := by
    have : (S ^ 2).im = 2 * S.re * S.im := by simp [sq]; ring
    rw [hsq] at this
    nlinarith
  have e : 1 + 2 * n44_W β = -(I * S) := by simp only [n44_W, ← hS]; ring
  rw [e]; simpa using hSim

lemma n44_W_cont : ContinuousAt n44_W (1 / 2) := by
  have hg : Continuous fun β : ℝ ↦ -z10_g β := by unfold z10_g; fun_prop
  have h3 : -z10_g (1 / 2) ∈ slitPlane := by rw [n44_neg_g_half]; exact Or.inl (by norm_num)
  have h : ContinuousAt (fun β : ℝ ↦ (-z10_g β) ^ (1 / 2 : ℂ)) (1 / 2) :=
    ContinuousAt.comp (f := fun β : ℝ ↦ -z10_g β) (g := fun z : ℂ ↦ z ^ (1 / 2 : ℂ))
      (continuousAt_cpow_const h3) hg.continuousAt
  change ContinuousAt (fun β : ℝ ↦ (-1 - I * (-z10_g β) ^ (1 / 2 : ℂ)) / 2) (1 / 2)
  exact (continuousAt_const.sub (continuousAt_const.mul h)).div_const 2

lemma n44_W_half : n44_W (1 / 2) = cexp (-n44_Xh) := by
  have h3 : (3 : ℂ) ^ (1 / 2 : ℂ) = ((√3 : ℝ) : ℂ) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (by norm_num)]; push_cast; rfl
  rw [n44_W, n44_neg_g_half, h3, n44_Xh, show -(((2 * π / 3 : ℝ) : ℂ) * I) =
    ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I, ← ofReal_cos,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg, show 2 * π / 3 = π - π / 3 by ring,
    Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_three, Real.sin_pi_div_three]
  push_cast; ring

/-- The root `w(α)` tends to `e^{−2πi/3}` as `α → ½⁻`. -/
theorem n44_tendsto_w : Tendsto z10_wα (𝓝[<] (1 / 2)) (𝓝 (cexp (-n44_Xh))) := by
  rw [← n44_W_half]
  refine (n44_W_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0 : ℝ) < 1 / 2)] with β hβ
  exact (n44_W_eq hβ.1 hβ.2).symm

/-- **`Φ*` on `[0, ½]`**: `Re V_α(X*)` for `α < ½` and `Re V_{1/2}(2πi/3)` at `½`. -/
def n44_Phi (α : ℝ) : ℝ := if α < 1 / 2 then z10_Phi α else (z10_V (1 / 2) n44_Xh).re

lemma n44_Phi_of_lt {α : ℝ} (h : α < 1 / 2) : n44_Phi α = z10_Phi α := by
  simp only [n44_Phi, h, ↓reduceIte]

lemma n44_Phi_half : n44_Phi (1 / 2) = -(π ^ 2 / 3) := by
  simp only [n44_Phi, lt_irrefl, ite_false]
  rw [z10_V_re, n44_Xh_im, n44_Xh, z10_re_U_I (by rw [abs_of_pos (by positivity)]; linarith
    [Real.pi_pos])]
  ring

lemma n44_F_cont : ContinuousAt (fun β : ℝ ↦ (z10_V β (z10_Xs (n44_W β))).re) (1 / 2) := by
  have hW := n44_W_cont
  have hslit : n44_W (1 / 2) ∈ slitPlane := by
    rw [n44_W_half, n44_Xh]; right
    rw [show -(((2 * π / 3 : ℝ) : ℂ) * I) = ((-(2 * π / 3) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg, show 2 * π / 3 = π - π / 3 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_three]
    have h3 : (0 : ℝ) < √3 / 2 := by positivity
    exact (neg_neg_of_pos h3).ne
  have hX : ContinuousAt (fun β ↦ z10_Xs (n44_W β)) (1 / 2) :=
    ((continuousAt_clog hslit).comp hW).neg
  have hX2 : z10_Xs (n44_W (1 / 2)) = n44_Xh := by rw [n44_W_half, n44_Xs_half]
  have hU : ContinuousAt z8_U (z10_Xs (n44_W (1 / 2))) := by
    rw [hX2]; exact (z10_hasDerivAt_U n44_Xh_mem).continuousAt
  have hU' := ContinuousAt.comp (f := fun β ↦ z10_Xs (n44_W β)) hU hX
  unfold z10_V
  refine Complex.continuous_re.continuousAt.comp ?_
  exact ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul hX).add hU'

lemma n44_Phi_cont : ContinuousOn n44_Phi (Icc 0 (1 / 2)) := by
  intro x hx
  rcases hx.2.lt_or_eq with hlt | heq
  · have hx' : |x| < 1 / 2 := abs_lt.2 ⟨by linarith [hx.1], hlt⟩
    refine ((z10_hasDerivAt_Phi hx').continuousAt.congr ?_).continuousWithinAt
    filter_upwards [Iio_mem_nhds hlt] with y hy
    exact (n44_Phi_of_lt hy).symm
  · subst heq
    refine n44_F_cont.continuousWithinAt.congr_of_eventuallyEq ?_ ?_
    · refine mem_nhdsWithin.2 ⟨Ioi 0, isOpen_Ioi, by norm_num, fun y hy ↦ ?_⟩
      rcases hy.2.2.lt_or_eq with h | h
      · change n44_Phi y = _
        rw [n44_Phi_of_lt h, ← z10_Phi_eq (abs_lt.2 ⟨by linarith [hy.1.out], h⟩)
          (n44_W_root y) (by rw [← n44_W_eq hy.1 h]; exact (z10_wα_spec
            (abs_lt.2 ⟨by linarith [hy.1.out], h⟩)).2)]
      · subst h
        change n44_Phi (1 / 2) = _
        simp only [n44_Phi, lt_irrefl, ite_false]
        rw [n44_W_half, n44_Xs_half]
    · simp only [n44_Phi, lt_irrefl, ite_false]
      rw [n44_W_half, n44_Xs_half]

lemma n44_Phi_anti : StrictAntiOn n44_Phi (Icc 0 (1 / 2)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 (1 / 2)) n44_Phi_cont fun x hx ↦ ?_
  rw [interior_Icc] at hx
  have hx' : |x| < 1 / 2 := abs_lt.2 ⟨by linarith [hx.1], hx.2⟩
  have hd : HasDerivAt n44_Phi (-(2 * π * (z10_Xs (z10_wα x)).im)) x := by
    refine (z10_hasDerivAt_Phi hx').congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds hx.2] with y hy
    exact n44_Phi_of_lt hy
  rw [hd.deriv]
  obtain ⟨hw, hw1⟩ := z10_wα_spec hx'
  obtain ⟨h1, h2⟩ := z10_im_Xs_pos hx.1 hx.2 hw hw1
  have : 0 < -(z10_wα x).im := by
    have := (z10_w_facts hw hw1).2.2.2.2.1; simp at this; nlinarith
  have := Real.pi_pos
  nlinarith

/-- **Lemma P302 (b)** of v231: `Φ*(α) = Re V_α(X*)` is continuous and strictly decreasing on
`[0, ½]`, `Φ*(0) = π²/60`, `Φ*(½) = −π²/3`, and it has exactly one zero `a₀` in `(0, ½)`.

[formalises: v231 Lemma P302 (b)]

Scope: `Φ*` is `n44_Phi`: `Re V_α(−log w)` with the root `|w| < 1` for `0 ≤ α < ½`
(`z10_Phi`), and `Re V_{1/2}(2πi/3)` at `α = ½`, where `w → e^{−2πi/3}` as `α → ½⁻`
(the limit `X* = 2πi/3` of the text) is part of the statement. -/
theorem n44_P302_b :
    ContinuousOn n44_Phi (Icc 0 (1 / 2)) ∧ StrictAntiOn n44_Phi (Icc 0 (1 / 2)) ∧
    n44_Phi 0 = π ^ 2 / 60 ∧ n44_Phi (1 / 2) = -(π ^ 2 / 3) ∧
    (∃! a₀ : ℝ, a₀ ∈ Ioo 0 (1 / 2) ∧ n44_Phi a₀ = 0) ∧
    Tendsto z10_wα (𝓝[<] (1 / 2)) (𝓝 (cexp (-n44_Xh))) ∧
    (∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) → ‖w‖ < 1 →
      n44_Phi α = (z10_V α (z10_Xs w)).re) ∧
    n44_Phi (1 / 2) = (z10_V (1 / 2) n44_Xh).re := by
  obtain ⟨a0, a1, a2⟩ := z10_a0_spec
  refine ⟨n44_Phi_cont, n44_Phi_anti, ?_, n44_Phi_half, ⟨z10_a0, ⟨⟨a0, by linarith⟩, ?_⟩, ?_⟩,
    n44_tendsto_w, fun α h0 h1 w hw hw1 ↦ ?_, by simp [n44_Phi]⟩
  · rw [n44_Phi_of_lt (by norm_num), z10_Phi_zero]
  · rw [n44_Phi_of_lt (by linarith), a2]
  · rintro b ⟨hb, hb0⟩
    have hA : z10_a0 ∈ Icc (0 : ℝ) (1 / 2) := ⟨a0.le, by linarith⟩
    have hB : b ∈ Icc (0 : ℝ) (1 / 2) := ⟨hb.1.le, hb.2.le⟩
    refine n44_Phi_anti.injOn hB hA ?_
    rw [hb0, n44_Phi_of_lt (by linarith), a2]
  · rw [n44_Phi_of_lt h1, z10_Phi_eq (abs_lt.2 ⟨by linarith, h1⟩) hw hw1]

/-! ### (c), (d), (e) -/

lemma n44_re_U2_le {s y : ℝ} (hy : -(1 / 2) ≤ Real.cos y) :
    (z8_U2 ((s : ℂ) + y * I)).re ≤ -2 + 2 / √3 := by
  set u := cexp (-((s : ℂ) + y * I)) with hu
  have hl0 : 0 < Real.exp (-s) := Real.exp_pos _
  have hure : u.re = Real.exp (-s) * Real.cos y := by
    rw [hu, Complex.exp_re]; simp
  have huim : u.im = -(Real.exp (-s) * Real.sin y) := by
    rw [hu, Complex.exp_im]; simp
  have hsq : 3 / 4 ≤ ‖1 + u‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [add_re, one_re, add_im, one_im, zero_add, hure, huim]
    have hsc := Real.sin_sq_add_cos_sq y
    have e : (1 + Real.exp (-s) * Real.cos y) * (1 + Real.exp (-s) * Real.cos y) +
        -(Real.exp (-s) * Real.sin y) * -(Real.exp (-s) * Real.sin y) =
        1 + 2 * (Real.exp (-s) * Real.cos y) + Real.exp (-s) ^ 2 := by
      linear_combination (Real.exp (-s)) ^ 2 * hsc
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hy hl0.le, sq_nonneg (Real.exp (-s) - 1 / 2)]
  have h3 : 0 < √3 := by positivity
  have h33 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hn : √3 / 2 ≤ ‖1 + u‖ := by
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _)]; nlinarith
  have hne : 1 + u ≠ 0 := fun h ↦ by rw [h, norm_zero] at hn; linarith
  have e : z8_U2 ((s : ℂ) + y * I) = -2 + (1 + u)⁻¹ := by
    rw [z8_U2, ← hu]; field_simp; ring
  rw [e, add_re]
  have h1 : (1 + u)⁻¹.re ≤ 2 / √3 := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_inv]
    rw [inv_le_comm₀ (by linarith) (by positivity), inv_div]
    exact hn
  simp only [re_ofNat, neg_re] at *
  linarith

lemma n44_const_lt : -2 + 2 / √3 < -(4 / 5) := by
  have h3 : 5 / 3 < √3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have : 2 / √3 < 6 / 5 := by
    rw [div_lt_iff₀ (by positivity)]; linarith
  linarith

lemma n44_line {F F' : ℂ → ℂ} {y : ℝ} (hy : |y| < π) (hF : ∀ X ∈ z10_St, HasDerivAt F (F' X) X)
    (u : ℝ) : HasDerivAt (fun u : ℝ ↦ (F ((u : ℂ) + y * I)).re) (F' ((u : ℂ) + y * I)).re u := by
  have h1 : HasDerivAt (fun Z : ℂ ↦ Z + y * I) 1 (u : ℂ) := (hasDerivAt_id _).add_const _
  have := ((hF _ (z10_mem_St (s := u) hy)).comp (u : ℂ) h1).real_of_complex
  simpa using this

/-- **Lemma P302 (c)** of v231: for `s ≥ 0`, `|y| ≤ 2π/3`:
`∂²Φ/∂s² = Re V_α″(s + iy) ≤ −2 + 2/√3 < −4/5`, `Φ(X) = Re V_α(X)`.

[formalises: v231 Lemma P302 (c)]

Scope: the two `s`-derivatives of `s ↦ Re V_α(s + iy)` are given as `HasDerivAt` statements,
`V_α′ = 2πiα + U′` (`z8_U1`), `V_α″ = U″` (`z8_U2`); every real `α`. -/
theorem n44_P302_c (α : ℝ) {s y : ℝ} (_hs : 0 ≤ s) (hy : |y| ≤ 2 * π / 3) :
    HasDerivAt (fun u : ℝ ↦ (z10_V α ((u : ℂ) + y * I)).re)
      ((2 * π * I * α + z8_U1 ((s : ℂ) + y * I)).re) s ∧
    HasDerivAt (fun u : ℝ ↦ (2 * π * I * α + z8_U1 ((u : ℂ) + y * I)).re)
      (z8_U2 ((s : ℂ) + y * I)).re s ∧
    (z8_U2 ((s : ℂ) + y * I)).re ≤ -2 + 2 / √3 ∧ -2 + 2 / √3 < -(4 / 5) := by
  have hπ := Real.pi_pos
  have hy' : |y| < π := by linarith
  have hcos : -(1 / 2) ≤ Real.cos y := by
    rw [← Real.cos_abs]
    have := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg y) (by linarith) hy
    rw [show 2 * π / 3 = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three] at this
    linarith
  exact ⟨n44_line hy' (fun X hX ↦ n44_hasDerivAt_V α hX) s,
    n44_line (F := fun X ↦ 2 * π * I * α + z8_U1 X) hy' (fun X hX ↦ n44_hasDerivAt_V1 α hX) s,
    n44_re_U2_le hcos, n44_const_lt⟩

/-- **Lemma P302 (d)** of v231: for `s ≥ 0`, `|y| < π`:
`Φ(s + iy) ≤ U(s) − 2παy + 3y²/4`, with equality at `s = 0`, where `U(0) = 0`.

[formalises: v231 Lemma P302 (d)]

Scope: `Φ(X) = Re V_α(X)` (`z10_V`), `U(s)` is `Re z8_U s`; every real `α`. -/
theorem n44_P302_d (α : ℝ) {s y : ℝ} (hs : 0 ≤ s) (hy : |y| < π) :
    (z10_V α ((s : ℂ) + y * I)).re ≤ (z8_U s).re - 2 * π * α * y + 3 * y ^ 2 / 4 ∧
    (z10_V α (((0 : ℝ) : ℂ) + y * I)).re =
      (z8_U ((0 : ℝ) : ℂ)).re - 2 * π * α * y + 3 * y ^ 2 / 4 ∧ z8_U 0 = 0 := by
  refine ⟨?_, ?_, z8_U_zero⟩
  · rw [z10_V_re]
    have := z10_re_U_le hs hy
    simp only [add_im, ofReal_im, mul_im, ofReal_re, I_re, mul_zero, I_im, mul_one, zero_add]
    linarith
  · rw [z10_V_re]
    simp only [ofReal_zero, zero_add, mul_im, ofReal_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      z8_U_zero, zero_re]
    rw [z10_re_U_I hy]; ring

lemma n44_Li2R_nonpos {x : ℝ} (h1 : -1 < x) (h0 : x ≤ 0) : Li2R x ≤ 0 := by
  rw [← Li2R_zero]
  refine z10_mvt_ge h0 (g' := Li2d) (fun c hc ↦ hasDerivAt_Li2R ?_) fun c hc ↦ ?_
  · rw [abs_lt]; constructor <;> linarith [hc.1, hc.2]
  · have hc1 : |c| < 1 := by rw [abs_lt]; constructor <;> linarith [hc.1, hc.2]
    have hm := mul_Li2d hc1
    have hl : 0 < Real.log (1 - c) := Real.log_pos (by linarith [hc.2])
    have : c * Li2d c < 0 := by rw [hm]; linarith
    by_contra hneg; push Not at hneg
    nlinarith [hc.2]

/-- **Lemma P302 (e)** of v231: for real `s ≥ 0`: `U(s) ≤ π²/60`, `U(s) ≤ s·log 2` and
`U(s) ≤ π²/12 − s²/2`.

[formalises: v231 Lemma P302 (e)]

Scope: `U(s) = Re z8_U s` (it is real on the real axis). -/
theorem n44_P302_e {s : ℝ} (hs : 0 ≤ s) :
    (z8_U s).re ≤ π ^ 2 / 60 ∧ (z8_U s).re ≤ s * Real.log 2 ∧
    (z8_U s).re ≤ π ^ 2 / 12 - s ^ 2 / 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have := z8_re_U_real_le s
    nlinarith [sq_nonneg (s - z8_Xs)]
  · set g : ℝ → ℝ := fun u ↦ (z8_U u).re - u * Real.log 2
    have hd : ∀ u : ℝ, HasDerivAt g (Real.log (1 + Real.exp (-u)) - u - Real.log 2) u := fun u ↦ by
      have := (z8_hasDerivAt_h u).fun_sub ((hasDerivAt_pow 2 u).div_const 2) |>.fun_sub
        ((hasDerivAt_id u).mul_const (Real.log 2))
      convert this using 1
      · funext v; simp only [g, id]; ring
      · simp
    have := z10_mvt_le hs (fun x _ ↦ hd x) fun c hc ↦ by
      have : Real.log (1 + Real.exp (-c)) ≤ Real.log 2 := by
        refine Real.log_le_log (by positivity) ?_
        have : Real.exp (-c) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hc.1])
        linarith
      linarith [hc.1]
    simp only [g, z8_U_zero, ofReal_zero, zero_re, zero_mul, sub_zero] at this
    linarith
  · rcases hs.lt_or_eq with hlt | heq
    · have hx1 : -1 < -Real.exp (-s) := by
        have : Real.exp (-s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
        linarith
      have hx0 : -Real.exp (-s) ≤ 0 := by linarith [Real.exp_pos (-s)]
      have hn : ‖((-Real.exp (-s) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> linarith
      have hne : ((-Real.exp (-s) : ℝ) : ℂ) ≠ 1 := by
        intro h; have := congrArg Complex.re h
        rw [ofReal_re, one_re] at this; linarith [Real.exp_pos (-s)]
      have e : -cexp (-(s : ℂ)) = ((-Real.exp (-s) : ℝ) : ℂ) := by push_cast; rfl
      rw [z8_U, e, Li2c_eq_Li2 hn hne, z8_Li2_ofReal]
      have := n44_Li2R_nonpos hx1 hx0
      have h2 : ((s : ℂ) ^ 2 / 2).re = s ^ 2 / 2 := by
        rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
      have h3 : ((π : ℂ) ^ 2 / 12).re = π ^ 2 / 12 := by
        rw [← ofReal_pow, ← ofReal_ofNat, ← ofReal_div, ofReal_re]
      simp only [add_re, neg_div, neg_re, h2, h3, ofReal_re]
      linarith
    · subst heq
      simp only [ofReal_zero, z8_U_zero, zero_re]
      have := Real.pi_pos; nlinarith

/-- **Lemma P302** of v231, all five parts: (a) `n44_P302_a`, (b) `n44_P302_b`, (c) `n44_P302_c`,
(d) `n44_P302_d`, (e) `n44_P302_e`.

[formalises: v231 Lemma P302]

Scope: as in the five parts; (a) for `0 ≤ α < ½` and at `α = ½` with `w = e^{−2πi/3}`, (b) with
`Φ*` the function `n44_Phi` on `[0, ½]`, (c), (d) for every real `α`. -/
theorem n44_P302 :
    (∀ α : ℝ, 0 ≤ α → α < 1 / 2 →
      (∃! w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) ∧ ‖w‖ < 1) ∧
      ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) → ‖w‖ < 1 →
        0 < (z10_Xs w).re ∧ 0 ≤ (z10_Xs w).im ∧ (z10_Xs w).im < 2 * π / 3 ∧
        (0 < α → 0 < (z10_Xs w).im) ∧ HasDerivAt (z10_V α) 0 (z10_Xs w) ∧
        HasDerivAt (fun X ↦ 2 * π * I * α + z8_U1 X) (-((1 + 2 * w) / (1 + w))) (z10_Xs w)) ∧
    (∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * ((0 : ℝ) : ℂ))) → ‖w‖ < 1 →
      w = ((Real.goldenRatio⁻¹ : ℝ) : ℂ) ∧ z10_Xs w = ((Real.log Real.goldenRatio : ℝ) : ℂ)) ∧
    z10_Xs (cexp (-n44_Xh)) = n44_Xh ∧ HasDerivAt (z10_V (1 / 2)) 0 n44_Xh ∧
    (ContinuousOn n44_Phi (Icc 0 (1 / 2)) ∧ StrictAntiOn n44_Phi (Icc 0 (1 / 2)) ∧
      n44_Phi 0 = π ^ 2 / 60 ∧ n44_Phi (1 / 2) = -(π ^ 2 / 3) ∧
      (∃! a₀ : ℝ, a₀ ∈ Ioo 0 (1 / 2) ∧ n44_Phi a₀ = 0) ∧
      Tendsto z10_wα (𝓝[<] (1 / 2)) (𝓝 (cexp (-n44_Xh))) ∧
      (∀ α : ℝ, 0 ≤ α → α < 1 / 2 → ∀ w : ℂ, w ^ 2 + w = cexp (-(2 * π * I * α)) → ‖w‖ < 1 →
        n44_Phi α = (z10_V α (z10_Xs w)).re) ∧
      n44_Phi (1 / 2) = (z10_V (1 / 2) n44_Xh).re) ∧
    (∀ α s y : ℝ, 0 ≤ s → |y| ≤ 2 * π / 3 →
      HasDerivAt (fun u : ℝ ↦ (z10_V α ((u : ℂ) + y * I)).re)
        ((2 * π * I * α + z8_U1 ((s : ℂ) + y * I)).re) s ∧
      HasDerivAt (fun u : ℝ ↦ (2 * π * I * α + z8_U1 ((u : ℂ) + y * I)).re)
        (z8_U2 ((s : ℂ) + y * I)).re s ∧
      (z8_U2 ((s : ℂ) + y * I)).re ≤ -2 + 2 / √3 ∧ -2 + 2 / √3 < -(4 / 5)) ∧
    (∀ α s y : ℝ, 0 ≤ s → |y| < π →
      (z10_V α ((s : ℂ) + y * I)).re ≤ (z8_U s).re - 2 * π * α * y + 3 * y ^ 2 / 4 ∧
      (z10_V α (((0 : ℝ) : ℂ) + y * I)).re =
        (z8_U ((0 : ℝ) : ℂ)).re - 2 * π * α * y + 3 * y ^ 2 / 4 ∧ z8_U 0 = 0) ∧
    (∀ s : ℝ, 0 ≤ s → (z8_U s).re ≤ π ^ 2 / 60 ∧ (z8_U s).re ≤ s * Real.log 2 ∧
      (z8_U s).re ≤ π ^ 2 / 12 - s ^ 2 / 2) :=
  ⟨n44_P302_a.1, n44_P302_a.2.1, n44_P302_a.2.2.1, n44_P302_a.2.2.2, n44_P302_b,
    fun α _ _ hs hy ↦ n44_P302_c α hs hy, fun α _ _ hs hy ↦ n44_P302_d α hs hy,
    fun _ hs ↦ n44_P302_e hs⟩

end MockTheta.N44
