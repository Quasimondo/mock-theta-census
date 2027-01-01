module

public import MockTheta.N76QReal
import Mathlib.Tactic

/-!
# v229 Lemma P296 (b): the points `P_± = u(±r₀ε)`

* `n76_q_lift_im`: the lift `u(yε)` has `Im > 0` for `0 < y ≤ r₀` and `Im < 0` for `−r₀ ≤ y < 0`
  (`n76_q_real`: it is not real off `y = 0`; the direction `c⁻¹ε` at `y = 0`; the intermediate
  value theorem);
* `n76_q_ident`: a solution `w ∈ G′` of `f(w) = v₀` is `P₊` or `P₋` (`𝗌(w) = ±r₀ε` and `u ∘ 𝗌 = id`
  on `E`), so it is `P₊` if `Im w > 0` and `P₋` if `Im w < 0`;
* `n76_q_rootOK`: a solution in `|w − c| ≤ r` from `f(c)`, `f(c + r) − f(c)` and a bound for `f″`
  on the disc in ball arithmetic (`QSeries.Analytic.exists_root_of_ball`); `n76_q_Pp_mem`,
  `n76_q_Pm_mem`: `|P_± − c_±| ≤ 2³¹/2⁶⁴ < 1.17·10⁻¹⁰` for explicit centres `c_±`.
-/

@[expose] public section

open Complex Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N76

open MockTheta.V189 MockTheta.N69 MockTheta.N71 MockTheta.N75 MockTheta.N52 QSeries.Ball
  QSeries.Ball.CBall

/-! ### The lifts -/

lemma n76_q_abs_le {y : ℝ} (hy : y ∈ Icc (-n76_o_r0) n76_o_r0) : |y| ≤ n76_o_r0 :=
  abs_le.2 hy

lemma n76_q_lift_cont : ContinuousOn n76_o_lift (Icc (-n76_o_r0) n76_o_r0) := by
  have h1 : ContinuousOn (fun y : ℝ ↦ (y : ℂ) * n76_o_eps) (Icc (-n76_o_r0) n76_o_r0) := by
    fun_prop
  exact n75_c2_U_diff.continuousOn.comp h1 fun y hy ↦ n76_o_mem_ball (n76_q_abs_le hy)

lemma n76_q_lift_E {y : ℝ} (hy : |y| ≤ n76_o_r0) : n76_o_lift y ∈ n75_c2_E :=
  n75_c2_U_E (n76_o_mem_ball hy)

lemma n76_q_eps_ne : n76_o_eps ≠ 0 := Complex.exp_ne_zero _

lemma n76_q_conj_mul_om : cexp (-((n76_nl_psi : ℂ) * I)) * n76_nl_om = 1 := by
  rw [n76_nl_om, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

/-- Off `y = 0` the lift is not real. -/
lemma n76_q_lift_ne_real {y : ℝ} (hy : |y| ≤ n76_o_r0) (hy0 : y ≠ 0) : (n76_o_lift y).im ≠ 0 := by
  intro him
  set x := (n76_o_lift y).re
  have hx : n76_o_lift y = (x : ℂ) := Complex.ext (by simp [x]) (by simp [him])
  have hG := (n76_q_lift_E hy).1
  have hG' := hG
  simp only [n75_c2_G, mem_ofPred_eq] at hG'
  have hf := n76_o_f_lift hy
  have hconj : (cexp (-((n76_nl_psi : ℂ) * I)) * n71_fi (n76_o_lift y)).im = 0 := by
    rw [hf, mul_left_comm, n76_q_conj_mul_om, mul_one, ofReal_im]
  by_cases hx0 : x = -(π / 6)
  · have hl : n76_o_lift y = n71_b_x0 := by rw [hx, hx0, n71_b_x0]
    have h1 := n75_c2_sg_U (n76_o_mem_ball hy)
    rw [← n76_o_lift, hl, n75_c2_sg_x0] at h1
    exact mul_ne_zero (ofReal_ne_zero.2 hy0) n76_q_eps_ne h1.symm
  · have := n76_q_real (x := x) (by simp only [x]; linarith [hG'.1])
      (by simp only [x]; linarith [hG'.2.1]) hx0
    rw [← hx, hconj] at this
    exact lt_irrefl _ this

lemma n76_q_psi_gt : π / 4 < n76_nl_psi := by
  rw [n76_nl_psi, ← Real.arctan_one]; exact Real.arctan_strictMono (by norm_num)

/-- The direction of the lift at `x₀`: `c⁻¹ε`, with `Im(c⁻¹ε) > 0`. -/
lemma n76_q_dir_im : 0 < (V211.cc⁻¹ * n76_o_eps).im := by
  rw [n75_c2_cc_inv, n76_o_eps, mul_assoc, ← Complex.exp_add,
    show -(((π / 12 : ℝ) : ℂ) * I) + (((n76_nl_psi / 2 : ℝ) : ℂ) * I) =
      (((n76_nl_psi / 2 - π / 12) : ℝ) : ℂ) * I by push_cast; ring,
    im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hp := n76_q_psi_gt
  have hp2 := n76_nl_psi_lt
  refine mul_pos (Real.sqrt_pos.2 (div_pos two_pos (Real.sqrt_pos.2 (by norm_num)))) ?_
  exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])

lemma n76_q_hasDerivAt_lift : HasDerivAt (fun y : ℝ ↦ (n76_o_lift y).im)
    (V211.cc⁻¹ * n76_o_eps).im 0 := by
  have h0 : HasDerivAt (fun s : ℂ ↦ s * n76_o_eps) n76_o_eps ((0 : ℝ) : ℂ) := by
    simpa using (hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const n76_o_eps
  have hU : HasDerivAt n75_c2_U V211.cc⁻¹ (((0 : ℝ) : ℂ) * n76_o_eps) := by
    rw [ofReal_zero, zero_mul]; exact n75_c2_U_hasDerivAt
  have h := (hU.comp ((0 : ℝ) : ℂ) h0).comp_ofReal
  have := (Complex.imCLM.hasFDerivAt).comp_hasDerivAt (0 : ℝ) h
  simpa [Function.comp_def, n76_o_lift] using this

/-- Near `y = 0` the sign of `Im u(yε)` is that of `y`. -/
lemma n76_q_lift_local : ∃ δ > 0, ∀ y : ℝ, y ≠ 0 → |y| < δ → 0 < (n76_o_lift y).im / y := by
  have h := hasDerivAt_iff_tendsto_slope.1 n76_q_hasDerivAt_lift
  have hev := h.eventually (lt_mem_nhds n76_q_dir_im)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (eventually_nhdsWithin_iff.1 hev)
  refine ⟨δ, hδ, fun y hy0 hyδ ↦ ?_⟩
  have hb : y ∈ ball (0 : ℝ) δ := by rw [mem_ball, Real.dist_0_eq_abs]; exact hyδ
  have := hball y hb hy0
  have e0 : (n76_o_lift 0).im = 0 := by
    simp [n76_o_lift, n75_c2_U_zero, n71_b_x0]
  rw [slope_def_field, e0, sub_zero, sub_zero] at this
  exact this

/-- **The branches of the lifts**: `Im u(yε) > 0` for `0 < y ≤ r₀`, `< 0` for `−r₀ ≤ y < 0`. -/
theorem n76_q_lift_im {y : ℝ} (hy : |y| ≤ n76_o_r0) (hy0 : y ≠ 0) :
    0 < (n76_o_lift y).im / y := by
  obtain ⟨δ, hδ, hloc⟩ := n76_q_lift_local
  by_contra hneg
  rw [not_lt] at hneg
  have hne := n76_q_lift_ne_real hy hy0
  set q := fun t : ℝ ↦ (n76_o_lift t).im
  have hqc : ContinuousOn q (Icc (-n76_o_r0) n76_o_r0) :=
    Complex.continuous_im.comp_continuousOn n76_q_lift_cont
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  set t := y / 2 * min 1 (δ / (2 * |y|))
  have hya : 0 < |y| := abs_pos.2 hy0
  have hm0 : 0 < min 1 (δ / (2 * |y|)) := lt_min one_pos (by positivity)
  have hm1 : min 1 (δ / (2 * |y|)) ≤ 1 := min_le_left _ _
  have hm2 : min 1 (δ / (2 * |y|)) ≤ δ / (2 * |y|) := min_le_right _ _
  have ht0 : t ≠ 0 := mul_ne_zero (div_ne_zero hy0 two_ne_zero) hm0.ne'
  have htabs : |t| ≤ |y| / 2 := by
    rw [abs_mul, abs_div, abs_two, abs_of_pos hm0]
    nlinarith [abs_nonneg y]
  have htδ : |t| < δ := by
    rw [abs_mul, abs_div, abs_two, abs_of_pos hm0]
    have : |y| / 2 * min 1 (δ / (2 * |y|)) ≤ |y| / 2 * (δ / (2 * |y|)) :=
      mul_le_mul_of_nonneg_left hm2 (by positivity)
    have e : |y| / 2 * (δ / (2 * |y|)) = δ / 4 := by field_simp; ring
    linarith
  have hqt := hloc t ht0 htδ
  have et : q t = q t / t * t := by field_simp
  have ey : q y = q y / y * y := by field_simp
  have hsub : ∀ a b : ℝ, -n76_o_r0 ≤ a → b ≤ n76_o_r0 → Icc a b ⊆ Icc (-n76_o_r0) n76_o_r0 :=
    fun a b ha hb ↦ Icc_subset_Icc ha hb
  rcases lt_or_gt_of_ne hy0 with hyn | hyp
  · have htn : t < 0 := mul_neg_of_neg_of_pos (by linarith) hm0
    have hty : y ≤ t := by
      rw [abs_of_neg htn, abs_of_neg hyn] at htabs; linarith
    have hqt' : q t < 0 := by rw [et]; exact mul_neg_of_pos_of_neg hqt htn
    have hqy : 0 < q y := by
      have : 0 ≤ q y := by rw [ey]; exact mul_nonneg_of_nonpos_of_nonpos hneg hyn.le
      exact lt_of_le_of_ne this (Ne.symm hne)
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hty (hqc.mono (hsub y t hy1 (by linarith)))
      ⟨hqt'.le, hqy.le⟩
    have hsn : s < 0 := lt_of_le_of_lt hs.2 htn
    exact n76_q_lift_ne_real (abs_le.2 ⟨by linarith [hs.1], by linarith⟩) hsn.ne hs0
  · have htp : 0 < t := mul_pos (by linarith) hm0
    have hty : t ≤ y := by
      rw [abs_of_pos htp, abs_of_pos hyp] at htabs; linarith
    have hqt' : 0 < q t := by rw [et]; exact mul_pos hqt htp
    have hqy : q y < 0 := by
      have : q y ≤ 0 := by rw [ey]; exact mul_nonpos_of_nonpos_of_nonneg hneg hyp.le
      exact lt_of_le_of_ne this hne
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc' hty (hqc.mono (hsub t y (by linarith) hy2))
      ⟨hqy.le, hqt'.le⟩
    have hsp : 0 < s := lt_of_lt_of_le htp hs.1
    exact n76_q_lift_ne_real (abs_le.2 ⟨by linarith, by linarith [hs.2]⟩) hsp.ne' hs0

lemma n76_q_Pp_im : 0 < n76_o_Pp.im := by
  have h := n76_q_lift_im (y := n76_o_r0) (abs_of_pos n76_o_r0_pos).le n76_o_r0_pos.ne'
  rw [n76_o_Pp]
  exact (div_pos_iff_of_pos_right n76_o_r0_pos).1 h

lemma n76_q_Pm_im : n76_o_Pm.im < 0 := by
  have h := n76_q_lift_im (y := -n76_o_r0) (by rw [abs_neg, abs_of_pos n76_o_r0_pos])
    (neg_ne_zero.2 n76_o_r0_pos.ne')
  rw [n76_o_Pm]
  have h0 := n76_o_r0_pos
  rcases div_pos_iff.1 h with h' | h'
  · exact absurd h'.2 (not_lt.2 (by linarith))
  · exact h'.1

/-! ### The solutions of `f(w) = v₀` in `G′` -/

lemma n76_q_v0_norm : ‖n76_o_v0‖ = 0.39 := by
  rw [n76_o_v0, norm_mul, n76_nl_norm_om, mul_one]; norm_num

lemma n76_q_r0eps_sq : ((n76_o_r0 : ℂ) * n76_o_eps) ^ 2 = 2 * n76_o_v0 := by
  rw [mul_pow, n76_o_eps_sq, n76_o_v0, ← ofReal_pow]
  have : n76_o_r0 ^ 2 = 2 * 0.39 := by have := n76_o_r0_sq; linarith
  rw [this]; push_cast; ring

/-- A solution `w ∈ G′` of `f(w) = v₀` is one of `P₊`, `P₋`. -/
theorem n76_q_ident {w : ℂ} (hw : w ∈ n75_c2_G) (hf : n71_fi w = n76_o_v0) :
    w = n76_o_Pp ∨ w = n76_o_Pm := by
  have hE : w ∈ n75_c2_E := by
    refine ⟨hw, ?_⟩
    simp only [mem_preimage, mem_Iio, hf, n76_q_v0_norm, n75_c2_rho]; norm_num
  have hsq : n75_c2_sg w ^ 2 = ((n76_o_r0 : ℂ) * n76_o_eps) ^ 2 := by
    rw [n75_c2_sg_sq, hf, n76_q_r0eps_sq]
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hsq with h | h
  · left
    rw [← n75_c2_U_sg hE, h, n76_o_Pp, n76_o_lift]
  · right
    rw [← n75_c2_U_sg hE, h, n76_o_Pm, n76_o_lift]; push_cast; ring_nf

lemma n76_q_ident_p {w : ℂ} (hw : w ∈ n75_c2_G) (hf : n71_fi w = n76_o_v0) (him : 0 < w.im) :
    w = n76_o_Pp := by
  rcases n76_q_ident hw hf with h | h
  · exact h
  · rw [h] at him; exact absurd him (not_lt.2 n76_q_Pm_im.le)

lemma n76_q_ident_m {w : ℂ} (hw : w ∈ n75_c2_G) (hf : n71_fi w = n76_o_v0) (him : w.im < 0) :
    w = n76_o_Pm := by
  rcases n76_q_ident hw hf with h | h
  · rw [h] at him; exact absurd him (not_lt.2 n76_q_Pp_im.le)
  · exact h

/-! ### A solution near a given centre -/

/-- `f″ = 1 + ie^{iu}/(2(1 − ie^{iu}))` (the derivative of `n71_b_fD`). -/
def n76_q_f2 (u : ℂ) : ℂ := 1 + I * cexp (I * u) / (2 * (1 - I * cexp (I * u)))

lemma n76_q_f2_eq (u : ℂ) : n76_q_f2 u = 1 - n69_f_S (u + π / 2) / 2 := by
  rw [n76_q_f2, n69_f_S, V211.I_mul_cexp, div_mul_eq_div_div]; ring

/-- The check for a solution of `f(w) = v₀` in `|w − c| ≤ rS/S`, `c = (re + im·i)/S`. -/
def n76_q_rootOK (re im rS ρ0 : ℤ) (N0 : ℕ) (ρ1 : ℤ) (N1 : ℕ) : Bool :=
  match n76_q_fcB ⟨re, im, 0⟩ ρ0 N0, n76_q_fcB ⟨re + rS, im, 0⟩ ρ1 N1,
      n76_q_f2B (add ⟨re, im, rS⟩ n76_kk_hpB) with
  | some F0, some F1, some F2 =>
    decide (2 * (normHi (add n76_q_v0B (neg F0)) + (add n76_q_v0B (neg F0)).rad) * S * S <
      (normLo (add F1 (neg F0)) - (add F1 (neg F0)).rad) * S * S -
        2 * (normHi F2 + F2.rad) * rS * rS)
  | _, _, _ => false

lemma n76_q_rootOK_sound {re im rS ρ0 ρ1 : ℤ} {N0 N1 : ℕ} (hr : 0 < rS)
    (h : n76_q_rootOK re im rS ρ0 N0 ρ1 N1 = true)
    (hst : ∀ z ∈ closedBall (CBall.c ⟨re, im, 0⟩) ((rS : ℝ) / S), z ∈ n71_b_strip) :
    ∃ w ∈ closedBall (CBall.c ⟨re, im, 0⟩) ((rS : ℝ) / S), n71_fi w = n76_o_v0 := by
  have hS := S_pos
  set c0 := CBall.c ⟨re, im, 0⟩
  set r : ℝ := (rS : ℝ) / S
  have hr' : 0 < r := div_pos (by exact_mod_cast hr) hS
  unfold n76_q_rootOK at h
  split at h
  · next F0 F1 F2 h0 h1 h2 =>
    simp only [decide_eq_true_eq] at h
    have hW : ∀ z ∈ closedBall c0 r, z + π / 2 ∈ n76_W := fun z hz ↦ by
      have := hst z hz
      simp only [n71_b_strip, mem_ofPred_eq] at this
      simp only [n76_W, mem_ofPred_eq, add_re, div_ofNat_re, ofReal_re, abs_lt]
      constructor <;> linarith [this.1, this.2]
    have hc0 : c0 ∈ closedBall c0 r := mem_closedBall_self hr'.le
    have hcr : c0 + (r : ℂ) ∈ closedBall c0 r := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr'.le]
    have m0 : Mem c0 ⟨re, im, 0⟩ := by simp [Mem, c0]
    have m1 : Mem (c0 + (r : ℂ)) ⟨re + rS, im, 0⟩ := by
      unfold Mem; simp only [c0, c, r]
      rw [show ((⟨((re : ℤ) : ℝ) / S, ((im : ℤ) : ℝ) / S⟩ : ℂ) + (((rS : ℝ) / S : ℝ) : ℂ)) -
        ⟨((re + rS : ℤ) : ℝ) / S, ((im : ℤ) : ℝ) / S⟩ = 0 by
          apply Complex.ext <;> simp [add_div]]
      simp
    have F0m := n76_q_mem_fcB m0 h0
    have F1m := n76_q_mem_fcB m1 h1
    rw [n76_o_fc_eq (hW _ hc0)] at F0m
    rw [n76_o_fc_eq (hW _ hcr)] at F1m
    have hY0 := n76_q_norm_le (mem_add n76_q_mem_v0 (mem_neg F0m))
    have hY1 := n76_q_norm_ge (mem_add F1m (mem_neg F0m))
    set K0 := normHi (add n76_q_v0B (neg F0)) + (add n76_q_v0B (neg F0)).rad
    set K1 := normLo (add F1 (neg F0)) - (add F1 (neg F0)).rad
    set K2 := normHi F2 + F2.rad
    have hM : ∀ z ∈ closedBall c0 r, ‖n76_q_f2 z‖ ≤ (K2 : ℝ) / S := fun z hz ↦ by
      have mz : Mem (z + π / 2) (add ⟨re, im, rS⟩ n76_kk_hpB) := by
        refine mem_add ?_ n76_kk_mem_hp
        unfold Mem; simp only [c]
        have := mem_closedBall.1 hz
        rw [dist_eq_norm] at this
        simpa [c0, c] using this
      rw [n76_q_f2_eq]
      exact n76_q_norm_le (n76_q_mem_f2B mz h2)
    refine QSeries.Analytic.exists_root_of_ball (f1 := n71_b_fD) (f2 := n76_q_f2)
      (M := (K2 : ℝ) / S) (A := (K1 : ℝ) / S) hr'
      (fun z hz ↦ n71_b_hasDerivAt_fi (hst z hz)) (fun z hz ↦ n71_b_hasDerivAt_fD (hst z hz))
      hM hY1 ?_
    have hh : ((2 * K0 * S * S : ℤ) : ℝ) < ((K1 * S * S - 2 * K2 * rS * rS : ℤ) : ℝ) := by
      exact_mod_cast h
    push_cast at hh
    have : 2 * ‖n76_o_v0 - n71_fi c0‖ ≤ 2 * ((K0 : ℝ) / S) := by
      have := hY0; rw [sub_eq_add_neg]; linarith
    calc 2 * ‖n76_o_v0 - n71_fi c0‖ ≤ 2 * ((K0 : ℝ) / S) := this
      _ < (K1 : ℝ) / S - 2 * ((K2 : ℝ) / S) * r ^ 2 := by
        simp only [r]
        rw [show 2 * ((K0 : ℝ) / S) = 2 * K0 * S * S / (S * S * S) by field_simp,
          show (K1 : ℝ) / S - 2 * ((K2 : ℝ) / S) * ((rS : ℝ) / S) ^ 2 =
            (K1 * S * S - 2 * K2 * rS * rS) / (S * S * S) by field_simp]
        exact div_lt_div_of_pos_right hh (by positivity)
  · cases h

end MockTheta.N76
