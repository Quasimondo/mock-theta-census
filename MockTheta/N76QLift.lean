module

public import MockTheta.N76QPts
import Mathlib.Tactic

/-!
# v229 Lemma P296 (a): the distances of the lifts from the two lines

The text reads the distance `≥ ℓ₀ = 0.004` from `e^{iψ₀}ℝ` off statement (K) of Lemma P285 (d) of
v225 (a grid of 41.5M pairs). Here a one-parameter certificate replaces it: on the segment
`û = (t − ic)ω`, `c = 3/64`, `−0.05 ≤ t ≤ 1.32` (the points of `Ḡ′` with `d(û) = c`),
`e^{−iψ₀}f(u)` is never a number in `[0, 0.39]` (`n76_q_segOK`, ten balls). A lift point has
`e^{−iψ₀}f = y²/2 ∈ [0, 0.39]` and starts at `d(x̂₀) = (π/3)sin ψ₀ > c`; by the intermediate value
theorem it never reaches `d = c` (`n76_q_lift_d`). The distance from `2π + e^{iψ₀}ℝ` is at least
`3` on all of `G′` (`n76_q_d_le`).
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 QSeries.Ball
  QSeries.Ball.CBall

/-! ### The segment `d(û) = 3/64` -/

/-- `−ic`, `c = 3/64`, as a ball. -/
def n76_q_icB : CBall := ⟨0, -864691128455135232, 0⟩

lemma n76_q_mem_ic : Mem (-((3 / 64 : ℝ) : ℂ) * I) n76_q_icB := by
  unfold Mem
  have : -((3 / 64 : ℝ) : ℂ) * I - n76_q_icB.c = 0 := by
    apply Complex.ext <;> simp [n76_q_icB, c, S]; norm_num
  rw [this, norm_zero]; simp [n76_q_icB]

/-- The leaf check on `t ∈ [A/D, B/D]`: `e^{−iψ₀}f(u)` has `Im < 0`, or `Re < 0`, or `Re > 0.39`. -/
def n76_q_segOK (D : ℤ) (A B : ℤ) (p : ℤ × ℕ) : Bool :=
  match n76_q_fcB (add (mulH (add (n52_cb_ivB A B D) n76_q_icB) n76_q_omB) (neg n76_kk_hpB))
      p.1 p.2 with
  | some F => decide ((mulH n76_q_omcB F).im + (mulH n76_q_omcB F).rad < 0) ||
      decide ((mulH n76_q_omcB F).re + (mulH n76_q_omcB F).rad < 0) ||
      decide (39 * S < 100 * ((mulH n76_q_omcB F).re - (mulH n76_q_omcB F).rad))
  | none => false

/-- The property of a point of the segment. -/
def n76_q_SegP (t : ℝ) : Prop :=
  ¬ ((cexp (-((n76_nl_psi : ℂ) * I)) *
      n76_o_fc ((t - (3 / 64 : ℝ) * I) * n76_nl_om - π / 2)).im = 0 ∧
    0 ≤ (cexp (-((n76_nl_psi : ℂ) * I)) *
      n76_o_fc ((t - (3 / 64 : ℝ) * I) * n76_nl_om - π / 2)).re ∧
    (cexp (-((n76_nl_psi : ℂ) * I)) *
      n76_o_fc ((t - (3 / 64 : ℝ) * I) * n76_nl_om - π / 2)).re ≤ 0.39)

lemma n76_q_segOK_sound {D : ℤ} (hD : 0 < D) {A B : ℤ} {p : ℤ × ℕ}
    (h : n76_q_segOK D A B p = true) (t : ℝ) (h1 : (A : ℝ) / D ≤ t) (h2 : t ≤ (B : ℝ) / D) :
    n76_q_SegP t := by
  unfold n76_q_segOK at h
  split at h
  · next F hF =>
    have mt := n52_cb_mem_ivB hD h1 h2
    have mu : Mem ((t - (3 / 64 : ℝ) * I) * n76_nl_om - π / 2)
        (add (mulH (add (n52_cb_ivB A B D) n76_q_icB) n76_q_omB) (neg n76_kk_hpB)) := by
      have := mem_add (mem_mulH (mem_add mt n76_q_mem_ic) n76_q_mem_om) (mem_neg n76_kk_mem_hp)
      convert this using 1; ring
    have hm := mem_mulH n76_q_mem_omc (n76_q_mem_fcB mu hF)
    set z := cexp (-((n76_nl_psi : ℂ) * I)) *
      n76_o_fc ((t - (3 / 64 : ℝ) * I) * n76_nl_om - π / 2)
    obtain ⟨-, r2, -, i2⟩ := n71_c_re_im_bounds hm
    have r1 := n76_gp_re_ge hm
    have hS := S_pos
    rintro ⟨hi, hr0, hr1⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with (h | h) | h
    · have : (((mulH n76_q_omcB F).im + (mulH n76_q_omcB F).rad : ℤ) : ℝ) < 0 := by
        exact_mod_cast h
      have := i2.trans_lt (div_neg_of_neg_of_pos this hS)
      linarith
    · have : (((mulH n76_q_omcB F).re + (mulH n76_q_omcB F).rad : ℤ) : ℝ) < 0 := by
        exact_mod_cast h
      have := r2.trans_lt (div_neg_of_neg_of_pos this hS)
      linarith
    · have h' : ((39 * S : ℤ) : ℝ) < ((100 * ((mulH n76_q_omcB F).re -
          (mulH n76_q_omcB F).rad) : ℤ) : ℝ) := by exact_mod_cast h
      push_cast at h' r1
      have : (0.39 : ℝ) < (((mulH n76_q_omcB F).re : ℝ) - (mulH n76_q_omcB F).rad) / S := by
        rw [lt_div_iff₀ hS]; linarith
      linarith
  · cases h

/-- The intervals of `t ∈ [−0.05, 1.32]` with the parameters of `li2eB`. -/
def n76_q_LS : List (ℤ × ℤ × ℕ) := [
    (-19661, 0, 400), (13107, 0, 400), (29491, 0, 400), (62259, 0, 400), (127795, 0, 400),
    (258867, 16842092854096594944, 382), (521011, 15066354471871416320, 169),
    (783155, 11945383725942294528, 78), (1045299, 9470916978512377856, 51),
    (1384120, 7529452652013118464, 38)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
-- a kernel evaluation of the ball arithmetic
lemma n76_q_certS : n76_q_chain (n76_q_segOK n76_q_DR) (-52429) n76_q_LS = true := by
  decide +kernel

lemma n76_q_lastS : n76_q_last (-52429) n76_q_LS = 1384120 := by decide +kernel

lemma n76_q_seg {t : ℝ} (h1 : -0.05 ≤ t) (h2 : t ≤ 1.3199) : n76_q_SegP t := by
  have hD : (0 : ℤ) < n76_q_DR := by norm_num [n76_q_DR]
  have hDr : ((n76_q_DR : ℤ) : ℝ) = 1048576 := by norm_num [n76_q_DR]
  have hc := n76_q_chain_sound' (P := n76_q_SegP) (fun a b d hh ↦ n76_q_segOK_sound hD hh)
    (L := n76_q_LS) (by simp [n76_q_LS]) n76_q_certS (x := t)
  rw [n76_q_lastS, hDr] at hc
  exact hc (by push_cast; linarith) (by push_cast; linarith)

/-! ### The lifts -/

lemma n76_q_d_cont : ContinuousOn (fun y ↦ n76_o_d (n76_o_lift y + π / 2))
    (Icc (-n76_o_r0) n76_o_r0) := by
  unfold n76_o_d
  have h := n76_q_lift_cont
  have h1 : ContinuousOn (fun y ↦ (n76_o_lift y + π / 2).re) (Icc (-n76_o_r0) n76_o_r0) :=
    Complex.continuous_re.comp_continuousOn (h.add continuousOn_const)
  have h2 : ContinuousOn (fun y ↦ (n76_o_lift y + π / 2).im) (Icc (-n76_o_r0) n76_o_r0) :=
    Complex.continuous_im.comp_continuousOn (h.add continuousOn_const)
  exact (h1.mul continuousOn_const).sub (h2.mul continuousOn_const)

lemma n76_q_d_zero : 0.97 ≤ n76_o_d (n76_o_lift 0 + π / 2) := by
  have e : n76_o_lift 0 + π / 2 = ((π / 3 : ℝ) : ℂ) := by
    simp only [n76_o_lift, ofReal_zero, zero_mul, n75_c2_U_zero, n71_b_x0]; push_cast; ring
  rw [e, n76_o_d]
  simp only [ofReal_re, ofReal_im, zero_mul, sub_zero]
  obtain ⟨-, -, s1, -⟩ := n76_q_cs_bounds
  have := Real.pi_gt_d2
  nlinarith

/-- `d(û) ≤ 2.68` on `G′`, so the distance from `2π + e^{iψ₀}ℝ` is at least `3`. -/
lemma n76_q_d_le {u : ℂ} (hu : u ∈ n75_c2_G) :
    3 ≤ 2 * π * Real.sin n76_nl_psi - n76_o_d (u + π / 2) := by
  simp only [n75_c2_G, mem_ofPred_eq] at hu
  obtain ⟨c1, c2, s1, s2⟩ := n76_q_cs_bounds
  have := Real.pi_gt_d2
  have := Real.pi_lt_d2
  simp only [n76_o_d, add_re, add_im, div_ofNat_re, div_ofNat_im, ofReal_re, ofReal_im]
  nlinarith [hu.1, hu.2.1, hu.2.2.1, hu.2.2.2]

/-- **Lemma P296 (a)**, the distance from `e^{iψ₀}ℝ`: every lift point has `d(û) ≥ 3/64`. -/
theorem n76_q_lift_d {y : ℝ} (hy : |y| ≤ n76_o_r0) : 3 / 64 ≤ n76_o_d (n76_o_lift y + π / 2) := by
  by_contra hlt
  rw [not_le] at hlt
  set h := fun y ↦ n76_o_d (n76_o_lift y + π / 2)
  have hz := n76_q_d_zero
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  have h0 := n76_o_r0_pos
  -- a point `s` between `0` and `y` with `d = 3/64`
  obtain ⟨s, hs, hsd⟩ : ∃ s, |s| ≤ n76_o_r0 ∧ h s = 3 / 64 := by
    rcases le_total 0 y with hy0 | hy0
    · obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc' hy0
        (n76_q_d_cont.mono (Icc_subset_Icc (by linarith) hy2)) ⟨hlt.le, by linarith⟩
      exact ⟨s, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, hs'⟩
    · obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc hy0
        (n76_q_d_cont.mono (Icc_subset_Icc hy1 (by linarith))) ⟨hlt.le, by linarith⟩
      exact ⟨s, abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩, hs'⟩
  set u := n76_o_lift s
  set w := u + π / 2
  have hG := (n76_q_lift_E hs).1
  have hG' := hG
  simp only [n75_c2_G, mem_ofPred_eq] at hG'
  have hd : w.re * Real.sin n76_nl_psi - w.im * Real.cos n76_nl_psi = 3 / 64 := hsd
  set t := w.re * Real.cos n76_nl_psi + w.im * Real.sin n76_nl_psi
  have hsc := Real.sin_sq_add_cos_sq n76_nl_psi
  have hw' : w = ((t : ℂ) - ((w.re * Real.sin n76_nl_psi - w.im * Real.cos n76_nl_psi : ℝ) : ℂ)
      * I) * ((Real.cos n76_nl_psi : ℂ) + (Real.sin n76_nl_psi : ℂ) * I) := by
    apply Complex.ext
    · simp only [t, mul_re, sub_re, ofReal_re, mul_im, I_re, I_im, sub_im, ofReal_im, add_re,
        add_im]
      linear_combination (-w.re) * hsc
    · simp only [t, mul_re, sub_re, ofReal_re, mul_im, I_re, I_im, sub_im, ofReal_im, add_re,
        add_im]
      linear_combination (-w.im) * hsc
  have hw : w = (t - (3 / 64 : ℝ) * I) * n76_nl_om := by
    rw [hw', hd, n76_nl_om, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin]
  have hwre : w.re = u.re + π / 2 := by simp [w]
  have hwim : w.im = u.im := by simp [w]
  obtain ⟨c1, c2, s1, s2⟩ := n76_q_cs_bounds
  have hpi := Real.pi_gt_d2
  have hpi' := Real.pi_lt_d2
  -- `t ∈ [−0.05, 1.32]`
  have ht1 : -0.05 ≤ t := by
    have e : t * Real.cos n76_nl_psi = w.re - 3 / 64 * Real.sin n76_nl_psi := by
      simp only [t]; rw [← hd]; nlinarith [hsc]
    nlinarith [hG'.1]
  have ht2 : t ≤ 1.3199 := by
    have e : t * Real.sin n76_nl_psi = w.im + 3 / 64 * Real.cos n76_nl_psi := by
      simp only [t]; rw [← hd]; nlinarith [hsc]
    nlinarith [hG'.2.2.2]
  apply n76_q_seg ht1 ht2
  have hu : (t - (3 / 64 : ℝ) * I) * n76_nl_om - π / 2 = u := by rw [← hw]; simp [w]
  rw [hu, n76_o_fc_eq (n76_o_lift_W hs), n76_o_f_lift hs, mul_left_comm, n76_q_conj_mul_om,
    mul_one, ofReal_re, ofReal_im]
  refine ⟨rfl, by positivity, ?_⟩
  have : s ^ 2 ≤ n76_o_r0 ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  have := n76_o_r0_sq
  linarith

end MockTheta.N76
