module

public import MockTheta.N77P9Q3
public import MockTheta.N77P9EL2
public import MockTheta.N77P9T314
import Mathlib.Tactic

/-!
# v279 Theorem 314, piece (1): `a ∈ [a₀, 0.14]` on the five-piece contour, and the whole theorem

* `n77_p9_qp`: the vertices `U = −π tan ε + 2πi`, `iπ`, `w_top`, `w₀ ± s₀d`, `w_bot` of the
  contour `C_{a,ε}` of Lemma P383 (with the two rays `U − r`, `w_bot + r`);
* `n77_p9_goodC`: every point of `C_{a,ε}`, `ε = arg x`, is good for `n77_p9_engine2` (from
  `n77_p9_P383_pt` and Lemma P383 (1));
* `n77_p9_thm314_lo`: Theorem 314 for `a ∈ [a₀, 0.14]`, `0 ≤ arg x ≤ ε_max` (real `x` by v22
  Theorem 13, as in `N76.n76_h_with_real`);
* `n77_p9_thm314`: the whole Theorem 314.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 MockTheta.N54 MockTheta.N62 MockTheta.N67 MockTheta.N76

/-- The vertices of the contour `C_{a,ε}` (Lemma P383) with the core `w₀ ± s₀d`. -/
def n77_p9_qp (a ε s₀ : ℝ) : ℕ → ℂ
  | 0 => n53_vc_vt (-(π * Real.tan ε)) (2 * π)
  | 1 => n53_vc_vt 0 π
  | 2 => n77_p9_lp a (2 * (π - n46_eta0 a))
  | 3 => n77_p9_lp a s₀
  | 4 => n77_p9_lp a (-s₀)
  | _ => n77_p9_lp a (-(2 * n46_eta0 a))

lemma n77_p9_lp_top (a : ℝ) :
    n77_p9_lp a (2 * (π - n46_eta0 a)) = n53_vc_vt (n77_p9_rtop a) π := by
  apply Complex.ext
  · rw [n77_p9_lp_re, n53_vc_vt_re, n77_p9_rtop]; ring
  · rw [n77_p9_lp_im, n53_vc_vt_im]; ring

lemma n77_p9_lp_bot (a : ℝ) :
    n77_p9_lp a (-(2 * n46_eta0 a)) = ((n77_p9_rbot a : ℝ) : ℂ) := by
  apply Complex.ext
  · rw [n77_p9_lp_re, Complex.ofReal_re, n77_p9_rbot]; ring
  · rw [n77_p9_lp_im, Complex.ofReal_im]; ring

lemma n77_p9_lp_seg (a s s' τ : ℝ) :
    n77_p9_lp a s + (τ : ℂ) * (n77_p9_lp a s' - n77_p9_lp a s) =
      n77_p9_lp a (s + τ * (s' - s)) := by
  unfold n77_p9_lp; push_cast; ring

lemma n77_p9_dist_im (w z : ℂ) : |w.im - z.im| ≤ ‖w - z‖ := by
  have := abs_im_le_norm (w - z); rwa [sub_im] at this

lemma n77_p9_segA {ε τ : ℝ} (hε1 : ε < π / 2) (hε0 : 0 ≤ ε) :
    n53_vc_vt (-(π * Real.tan ε)) (2 * π) +
        (τ : ℂ) * (n53_vc_vt 0 π - n53_vc_vt (-(π * Real.tan ε)) (2 * π)) =
      I * π + (((1 - τ) * (π / Real.cos ε) : ℝ) : ℂ) * I * cexp (ε * I) := by
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hε1⟩
  rw [n77_p9_ray_eq]
  apply Complex.ext
  · simp only [add_re, mul_re, ofReal_re, ofReal_im, sub_re, n53_vc_vt_re, n53_vc_vt_im, sub_im,
      zero_mul, sub_zero, Real.tan_eq_sin_div_cos]
    field_simp
    ring
  · simp only [add_im, mul_im, ofReal_re, ofReal_im, sub_im, sub_re, n53_vc_vt_re, n53_vc_vt_im,
      zero_mul, add_zero]
    field_simp
    ring

/-- The segments and rays of `n77_p9_qp` lie on `C_{a,ε}` and keep distance `s₀` from `w₀`
outside the core. -/
lemma n77_p9_qp_props {a ε s₀ : ℝ} (h0 : 0 < a) (h1 : a ≤ 7 / 50) (hε0 : 0 ≤ ε)
    (hε1 : ε < π / 2) (hs0 : 0 < s₀) (hs1 : s₀ ≤ π - n46_eta0 a) (hs2 : s₀ ≤ n46_eta0 a) :
    (∀ i < 5, ∀ τ ∈ Icc (0 : ℝ) 1, n77_p9_qp a ε s₀ i +
        τ * (n77_p9_qp a ε s₀ (i + 1) - n77_p9_qp a ε s₀ i) ∈ n77_p9_C383 a ε) ∧
    (∀ r : ℝ, 0 ≤ r → n77_p9_qp a ε s₀ 0 - r ∈ n77_p9_C383 a ε ∧
      n77_p9_qp a ε s₀ 5 + r ∈ n77_p9_C383 a ε) ∧
    (∀ i < 5, i ≠ 3 → ∀ τ ∈ Icc (0 : ℝ) 1, s₀ ≤ ‖n77_p9_qp a ε s₀ i +
        τ * (n77_p9_qp a ε s₀ (i + 1) - n77_p9_qp a ε s₀ i) - n53_w0 a‖) ∧
    (∀ r : ℝ, 0 ≤ r → s₀ ≤ ‖n77_p9_qp a ε s₀ 0 - r - n53_w0 a‖ ∧
      s₀ ≤ ‖n77_p9_qp a ε s₀ 5 + r - n53_w0 a‖) := by
  have hpi := Real.pi_gt_three
  obtain ⟨htop, hbot, he1, he2, -, -⟩ := n77_p9_small_facts h0 h1
  have hc : 0 < Real.cos ε := Real.cos_pos_of_mem_Ioo ⟨by linarith, hε1⟩
  have hw0im : (n53_w0 a).im = n46_eta0 a := n53_vv_w0_im a
  have q0 : n77_p9_qp a ε s₀ 0 = n53_vc_vt (-(π * Real.tan ε)) (2 * π) := rfl
  have q1 : n77_p9_qp a ε s₀ 1 = n53_vc_vt 0 π := rfl
  have q2 : n77_p9_qp a ε s₀ 2 = n77_p9_lp a (2 * (π - n46_eta0 a)) := rfl
  have q3 : n77_p9_qp a ε s₀ 3 = n77_p9_lp a s₀ := rfl
  have q4 : n77_p9_qp a ε s₀ 4 = n77_p9_lp a (-s₀) := rfl
  have q5 : n77_p9_qp a ε s₀ 5 = n77_p9_lp a (-(2 * n46_eta0 a)) := rfl
  -- membership in the five pieces
  have mA : ∀ τ ∈ Icc (0 : ℝ) 1, n53_vc_vt (-(π * Real.tan ε)) (2 * π) +
      (τ : ℂ) * (n53_vc_vt 0 π - n53_vc_vt (-(π * Real.tan ε)) (2 * π)) ∈ n77_p9_C383 a ε := by
    intro τ hτ
    refine Or.inl (Or.inl (Or.inl (Or.inr ⟨(1 - τ) * (π / Real.cos ε), ⟨?_, ?_⟩,
      n77_p9_segA hε1 hε0⟩)))
    · exact mul_nonneg (by linarith [hτ.2]) (by positivity)
    · have : 0 ≤ π / Real.cos ε := by positivity
      nlinarith [hτ.1]
  have mD : ∀ s ∈ Icc (-(2 * n46_eta0 a)) (2 * (π - n46_eta0 a)),
      n77_p9_lp a s ∈ n77_p9_C383 a ε := fun s hs ↦ Or.inl (Or.inr ⟨s, hs, rfl⟩)
  have dD : ∀ s, s₀ ≤ |s| → s₀ ≤ ‖n77_p9_lp a s - n53_w0 a‖ := fun s hs ↦ by
    rw [n77_p9_lp_dist]; exact hs
  have dI : ∀ w : ℂ, π ≤ w.im → s₀ ≤ ‖w - n53_w0 a‖ := fun w hw ↦ by
    refine le_trans ?_ (n77_p9_dist_im w _)
    rw [hw0im, abs_of_nonneg (by linarith)]; linarith
  have e1 : ∀ τ : ℝ, n53_vc_vt 0 π + (τ : ℂ) * (n77_p9_lp a (2 * (π - n46_eta0 a)) -
      n53_vc_vt 0 π) = n53_vc_vt (τ * n77_p9_rtop a) π := fun τ ↦ by
    rw [n77_p9_lp_top]; unfold n53_vc_vt; push_cast; ring
  refine ⟨fun i hi τ hτ ↦ ?_, fun r hr ↦ ⟨?_, ?_⟩, fun i hi hi3 τ hτ ↦ ?_, fun r hr ↦ ⟨?_, ?_⟩⟩
  · interval_cases i
    · rw [q0, zero_add, q1]; exact mA τ hτ
    · rw [q1, show (1 : ℕ) + 1 = 2 from rfl, q2, e1]
      exact Or.inl (Or.inl (Or.inr ⟨τ * n77_p9_rtop a, ⟨mul_nonneg hτ.1 htop.le,
        by nlinarith [hτ.2]⟩, rfl⟩))
    · rw [q2, show (2 : ℕ) + 1 = 3 from rfl, q3, n77_p9_lp_seg]
      refine mD _ ⟨?_, ?_⟩ <;> nlinarith [hτ.1, hτ.2]
    · rw [q3, show (3 : ℕ) + 1 = 4 from rfl, q4, n77_p9_lp_seg]
      refine mD _ ⟨?_, ?_⟩ <;> nlinarith [hτ.1, hτ.2]
    · rw [q4, show (4 : ℕ) + 1 = 5 from rfl, q5, n77_p9_lp_seg]
      refine mD _ ⟨?_, ?_⟩ <;> nlinarith [hτ.1, hτ.2]
  · rw [q0]
    refine Or.inl (Or.inl (Or.inl (Or.inl ⟨-(π * Real.tan ε) - r, by linarith, ?_⟩)))
    unfold n53_vc_vt; push_cast; ring
  · rw [q5, n77_p9_lp_bot]
    exact Or.inr ⟨n77_p9_rbot a + r, by linarith, by push_cast; ring⟩
  · interval_cases i
    · rw [q0, zero_add, q1]
      refine dI _ ?_
      simp only [add_im, mul_im, ofReal_re, ofReal_im, sub_im, sub_re, n53_vc_vt_im,
        n53_vc_vt_re, zero_mul, add_zero]
      nlinarith [hτ.2]
    · rw [q1, show (1 : ℕ) + 1 = 2 from rfl, q2, e1]
      exact dI _ (by rw [n53_vc_vt_im])
    · rw [q2, show (2 : ℕ) + 1 = 3 from rfl, q3, n77_p9_lp_seg]
      refine dD _ ?_
      rw [abs_of_nonneg (by nlinarith [hτ.1, hτ.2])]; nlinarith [hτ.1, hτ.2]
    · exact absurd rfl hi3
    · rw [q4, show (4 : ℕ) + 1 = 5 from rfl, q5, n77_p9_lp_seg]
      refine dD _ ?_
      rw [abs_of_nonpos (by nlinarith [hτ.1, hτ.2])]; nlinarith [hτ.1, hτ.2]
  · rw [q0]
    refine dI _ ?_
    simp only [sub_im, n53_vc_vt_im, ofReal_im, sub_zero]; linarith
  · rw [q5, n77_p9_lp_bot]
    refine le_trans ?_ (n77_p9_dist_im _ _)
    rw [hw0im]
    simp only [add_im, ofReal_im, add_zero]
    rw [zero_sub, abs_neg, abs_of_pos (by linarith)]; exact hs2

/-- `Re(z/x) = Re(e^{−i arg x} z)/|x|`. -/
lemma n77_p9_div_re {x : ℂ} (hx0 : x ≠ 0) (z : ℂ) :
    (z / x).re = (cexp (-((arg x : ℂ) * I)) * z).re / ‖x‖ := by
  have hx := norm_mul_exp_arg_mul_I x
  have hn : ((‖x‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (norm_pos_iff.2 hx0).ne'
  have key : cexp (-((arg x : ℂ) * I)) * x = ‖x‖ := by
    nth_rw 2 [← hx]
    rw [mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  have e : z / x = (cexp (-((arg x : ℂ) * I)) * z) / ((‖x‖ : ℝ) : ℂ) := by
    rw [div_eq_div_iff hx0 hn, ← key]; ring
  rw [e, Complex.div_ofReal_re]

/-- Every point of `C_{a, arg x}` is good for `n77_p9_engine2`. -/
lemma n77_p9_goodC {a a0 : ℝ} (ha0 : 0 < a0) (ha1 : a0 ≤ a) (ha2 : a ≤ 7 / 50) {x : ℂ}
    (hx0 : x ≠ 0) (hε0 : 0 ≤ arg x) (hε1 : arg x < π / 2) {w : ℂ}
    (hw : w ∈ n77_p9_C383 a (arg x)) :
    n77_p9_good a (min ((π - n46_eta0 a0) ^ 2) (π * a0) / 8) x (Complex.log (n46_W a)) w := by
  have h0 : 0 < a := by linarith
  obtain ⟨-, -, hC, hR⟩ := (n77_p9_lemmaP383.1 a h0 ha2 (arg x) hε0 hε1)
  have hpi := Real.pi_pos
  refine ⟨by linarith [(hC w hw).1], by linarith [(hC w hw).2], fun h ↦ ?_, ?_⟩
  · rw [n77_p9_div_re hx0]
    exact div_nonpos_of_nonpos_of_nonneg (hR w hw h) (norm_nonneg _)
  · rw [n76_h_kt hx0, mul_comm, n76_E_eq, n76_h_gV_eq, neg_le_neg_iff]
    exact n77_p9_P383_pt ha0 ha1 ha2 hε0 hε1 hw

/-- The engine on `C_{a,ε}`: `I((a − 1)/b) = M(1 + O(|x|))` for `a ∈ [a₀, 0.14]`, `Im x > 0`,
`arg x ≤ ε_max`. -/
theorem n77_p9_thm314_lo_up {a0 εm : ℝ} (ha0 : 0 < a0) (ha1 : a0 ≤ 7 / 50) (hεm0 : 0 ≤ εm)
    (hεm : εm < π / 2) :
    ∃ x₁ K : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a0 (7 / 50), ∀ x : ℂ, 0 < x.im → arg x ≤ εm →
      ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        K * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ := by
  have hpi := Real.pi_gt_three
  have he0 := n53_vv_eta0_lt ha0 (by linarith)
  have he0' := n53_vv_eta0_pos ha0 (by linarith)
  set e0 := n46_eta0 a0 with he0d
  set c := min ((π - e0) ^ 2) (π * a0) / 8 with hcd
  have hc : 0 < c := by
    have : 0 < (π - e0) ^ 2 := by nlinarith
    have : 0 < π * a0 := by positivity
    positivity
  have htan : 0 ≤ Real.tan εm := by
    rw [Real.tan_eq_sin_div_cos]
    exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hεm0 (by linarith))
      (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hεm.le⟩)
  obtain ⟨x₁, K, hx₁, hK⟩ := n77_p9_engine2 (εm := εm) hεm0 hεm (c := c) (ρ := (π - e0) / 2)
    (B := π * Real.tan εm + 20) (s₀ := (π - e0) / 4) 5 hc (by linarith) (by linarith)
    (by positivity) (by linarith) (by linarith)
  refine ⟨x₁, K, hx₁, fun a ha x hxi hε hxx δ hδ hδ3 ↦ ?_⟩
  have h0 : 0 < a := by linarith [ha.1]
  have h1 : a < 1 := by linarith [ha.2]
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hε0 : 0 ≤ arg x := arg_nonneg_iff.2 hxi.le
  have harg : |arg x| ≤ εm := by rw [abs_of_nonneg hε0]; exact hε
  obtain ⟨f1, f2, f3, f4, f5⟩ := n76_h_W_facts h0 h1
  obtain ⟨htop, hbot, he1, he2, -, hr0⟩ := n77_p9_small_facts h0 ha.2
  obtain ⟨-, hr2, -⟩ := n77_p9_w0_small h0 ha.2
  have hea : n46_eta0 a ≤ e0 :=
    n46_lemmaP342_1b.2.2.2.1.antitoneOn ⟨ha0, by linarith⟩ ⟨h0, h1⟩ ha.1
  have him : (Complex.log (n46_W a)).im = n46_eta0 a := by simp [n46_eta0, Complex.log_im]
  have hlog : Complex.log (n46_W a) = n53_w0 a := rfl
  have hεx : arg x < π / 2 := by linarith
  obtain ⟨pseg, pray, psegd, prayd⟩ := n77_p9_qp_props (s₀ := (π - e0) / 4) h0 ha.2 hε0 hεx
    (by linarith) (by linarith) (by linarith)
  have hgood := fun w (hw : w ∈ n77_p9_C383 a (arg x)) ↦ n77_p9_goodC ha0 ha.1 ha.2 hx0 hε0 hεx hw
  have hBlog : ‖Complex.log (n46_W a)‖ ≤ 10 := n77_p9_logW_le (n46_norm_W_mul a)
  -- the vertices lie within `B`
  have hB : ∀ i ≤ 5, ‖n77_p9_qp a (arg x) ((π - e0) / 4) i - Complex.log (n46_W a)‖ ≤
      π * Real.tan εm + 20 := by
    have htx : Real.tan (arg x) ≤ Real.tan εm :=
      Real.strictMonoOn_tan.monotoneOn ⟨by linarith, hεx⟩ ⟨by linarith, hεm⟩ hε
    have htx0 : 0 ≤ Real.tan (arg x) := by
      rw [Real.tan_eq_sin_div_cos]
      exact div_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hε0 (by linarith))
        (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hεx.le⟩)
    have hlp : ∀ s, |s| ≤ 2 * π → ‖n77_p9_lp a s - Complex.log (n46_W a)‖ ≤
        π * Real.tan εm + 20 := fun s hs ↦ by
      rw [hlog, n77_p9_lp_dist]
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ π) htan
      linarith [Real.pi_lt_d2]
    have hw0 : |(n53_w0 a).re| ≤ 1 := by
      rw [n53_vv_w0_re, abs_le]; constructor <;> linarith
    intro i hi
    interval_cases i
    · change ‖n53_vc_vt (-(π * Real.tan (arg x))) (2 * π) - Complex.log (n46_W a)‖ ≤ _
      rw [hlog]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [sub_re, sub_im, n53_vc_vt_re, n53_vc_vt_im, n53_vv_w0_im]
      have a1 : |-(π * Real.tan (arg x)) - (n53_w0 a).re| ≤ π * Real.tan (arg x) + 1 := by
        rw [abs_le] at hw0 ⊢
        have := mul_nonneg (by linarith : (0 : ℝ) ≤ π) htx0
        constructor <;> linarith
      have a2 : |2 * π - n46_eta0 a| ≤ 2 * π := by
        rw [abs_le]; constructor <;> linarith
      have := mul_le_mul_of_nonneg_left htx (by linarith : (0 : ℝ) ≤ π)
      linarith [Real.pi_lt_d2]
    · change ‖n53_vc_vt 0 π - Complex.log (n46_W a)‖ ≤ _
      rw [hlog]
      refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
      rw [sub_re, sub_im, n53_vc_vt_re, n53_vc_vt_im, n53_vv_w0_im]
      have a1 : |0 - (n53_w0 a).re| ≤ 1 := by rw [zero_sub, abs_neg]; exact hw0
      have a2 : |π - n46_eta0 a| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ π) htan
      linarith
    · exact hlp _ (by rw [abs_le]; constructor <;> linarith)
    · exact hlp _ (by rw [abs_le]; constructor <;> linarith)
    · exact hlp _ (by rw [abs_le]; constructor <;> linarith)
    · exact hlp _ (by rw [abs_le]; constructor <;> linarith)
  have hpath : n77_p9_f_path a c x (π * Real.tan εm + 20) ((π - e0) / 4) 5 (n46_W a)
      n77_p9_dd := by
    refine ⟨5, 3, n77_p9_qp a (arg x) ((π - e0) / 4), le_rfl, by norm_num, rfl, ?_, ?_, ?_, hB,
      fun i hi τ hτ ↦ hgood _ (pseg i hi τ hτ),
      fun r hr ↦ ⟨hgood _ (pray r hr).1, hgood _ (pray r hr).2⟩,
      fun i hi hi3 τ hτ ↦ psegd i hi hi3 τ hτ, prayd⟩
    · change n77_p9_lp a (-((π - e0) / 4)) = _
      unfold n77_p9_lp; rw [hlog]; push_cast; ring
    · change 0 ≤ (n53_vc_vt (-(π * Real.tan (arg x))) (2 * π)).im
      rw [n53_vc_vt_im]; linarith
    · change (n77_p9_lp a (-(2 * n46_eta0 a))).im < π
      rw [n77_p9_lp_bot, Complex.ofReal_im]; linarith
  have hd1 := n77_p9_dd_norm
  exact hK a h0.le h1.le (n46_W a) n77_p9_dd x δ hxi harg hxx hδ hδ3 f1 f2 f3 f4 f5
    (hBlog.trans (by nlinarith)) (by rw [him, abs_of_pos (by linarith)]; linarith) hd1
    (by simp [n77_p9_dd]; positivity) (by simp [n77_p9_dd]) hpath

/-- **Theorem 314 for `a ∈ [a₀, 0.14]`** (piece (1) of the proof), both forms. -/
theorem n77_p9_thm314_lo {a0 εm : ℝ} (ha0 : 0 < a0) (ha1 : a0 ≤ 7 / 50) (hεm1 : π / 3 ≤ εm)
    (hεm : εm < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a0 (7 / 50), ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ εm → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n46_W a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n46_W a) x‖ := by
  have hpi := Real.pi_pos
  obtain ⟨x1, K1, hx1, h1⟩ := n77_p9_thm314_lo_up (εm := π / 3) ha0 ha1 (by positivity)
    (by linarith)
  obtain ⟨C2, x2, hx2, h2⟩ := n76_h_with_real ha0 (a₂ := 7 / 50) (by norm_num) (fun _ ↦ π / 3)
    ⟨x1, K1, hx1, fun a ha x hxi hε hxx δ hδ hδ3 ↦ h1 a ha x hxi hε hxx δ hδ (by linarith)⟩
    (fun _ ↦ le_rfl)
  obtain ⟨x3, K3, hx3, h3⟩ := n77_p9_thm314_lo_up ha0 ha1 (by linarith) hεm
  set K := max C2 K3
  refine ⟨max K (2 * |K| + 3), min (min x2 x3) (1 / 4), lt_min (lt_min hx2 hx3) (by norm_num),
    fun a ha x hx0 h0 hε hxx δ hδ hδ3 ↦ ?_⟩
  have hxa := hxx.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hxb := hxx.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hxc := hxx.trans (min_le_right _ _)
  have hn := norm_nonneg (n67_u_M a (n46_W a) x)
  have hfirst : ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n46_W a) x‖ ≤
      K * ‖x‖ * ‖n67_u_M a (n46_W a) x‖ := by
    rcases le_or_gt (arg x) (π / 3) with hx | hx
    · refine (h2 a ha x hx0 h0 hx hxa δ hδ (by linarith)).trans ?_
      gcongr; exact le_max_left _ _
    · have hxi : 0 < x.im := by
        have hs : 0 < Real.sin (arg x) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Complex.sin_arg] at hs
        exact (div_pos_iff_of_pos_right (norm_pos_iff.2 hx0)).1 hs
      refine (h3 a ha x hxi hε hxb δ hδ hδ3).trans ?_
      gcongr; exact le_max_right _ _
  have h0a : 0 < a := by linarith [ha.1]
  have h1a : a < 1 := by linarith [ha.2]
  refine ⟨hfirst.trans ?_, (n77_kk_first (n77_kk_good_W h0a h1a) hx0 h0 (by linarith) hxc
    hfirst).trans ?_⟩
  · gcongr; exact le_max_left _ _
  · gcongr; exact le_max_right _ _

/-- **Theorem 314** of v279. For every `a₀ > 0` and `ε_max < 90°`: uniformly for `a ∈ [a₀, 1]`,
`0 ≤ arg x ≤ ε_max`, `0 < |x| ≤ x₁`: `|G/T_grow − 1| ≤ C|x|` (including `z = 1`), and the second
form `I((a − 1)/b) = M(1 + O(|x|))`.

Scope: `G = −i·P·e^{−πia}·I((a−1)/b)` with `P = n33_P x`, `I = n29_FI δ x` for every line angle
`0 < δ < 90° − ε_max/2` (the text does not restrict `δ`), `T_grow = n77_kk_Tgrow a W₀ x` with
`W₀ = n77_p9_W0 a` (`= n46_W a` for `a < 1`, `= φ⁻¹` at `a = 1`), stated for `60° ≤ ε_max`
(smaller sectors are contained, with `δ < 60°`). Piece (1), `a ∈ [a₀, 0.14]`, is
`n77_p9_thm314_lo`: `n77_p9_engine2` (the sector engine allowing the top edge `Im w = π`) on the
contour `C_{a,ε}` of Lemma P383 (`n77_p9_lemmaP383`), real `x` by v22 Theorem 13; pieces (2) and
(3), `a ≥ 0.14`, are `n77_p9_thm314_a` (Theorems 299–302 and Lemma P384).
[formalises: v279 Theorem 314] -/
theorem n77_p9_thm314 {a0 εm : ℝ} (ha0 : 0 < a0) (hεm1 : π / 3 ≤ εm) (hεm : εm < π / 2) :
    ∃ C x₁ : ℝ, 0 < x₁ ∧ ∀ a ∈ Icc a0 1, ∀ x : ℂ, x ≠ 0 → 0 ≤ arg x →
      arg x ≤ εm → ‖x‖ ≤ x₁ → ∀ δ : ℝ, 0 < δ → δ < π / 2 - εm / 2 →
      ‖n29_FI δ x ((a - 1) / z9_b x) - n67_u_M a (n77_p9_W0 a) x‖ ≤
        C * ‖x‖ * ‖n67_u_M a (n77_p9_W0 a) x‖ ∧
      ‖-(I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x ((a - 1) / z9_b x)) -
          n77_kk_Tgrow a (n77_p9_W0 a) x‖ ≤ C * ‖x‖ * ‖n77_kk_Tgrow a (n77_p9_W0 a) x‖ := by
  obtain ⟨C1, y1, hy1, h1⟩ := n77_p9_thm314_lo (a0 := min a0 (7 / 50)) (lt_min ha0 (by norm_num))
    (min_le_right _ _) hεm1 hεm
  obtain ⟨C2, y2, hy2, h2⟩ := n77_p9_thm314_a hεm1 hεm
  refine ⟨max C1 C2, min y1 y2, lt_min hy1 hy2, fun a ha x hx0 h0 hε hxx δ hδ hδ3 ↦ ?_⟩
  have mono : ∀ {C C' : ℝ}, C ≤ C' → ∀ {A B : ℝ}, 0 ≤ B → A ≤ C * ‖x‖ * B →
      A ≤ C' * ‖x‖ * B := fun hC _ _ hB h ↦ h.trans (by gcongr)
  rcases le_or_gt a (7 / 50) with ha1 | ha1
  · have hW : n77_p9_W0 a = n46_W a := by simp [n77_p9_W0, show a < 1 by linarith]
    rw [hW]
    obtain ⟨e1, e2⟩ := h1 a ⟨(min_le_left _ _).trans ha.1, ha1⟩ x hx0 h0 hε
      (hxx.trans (min_le_left _ _)) δ hδ hδ3
    exact ⟨mono (le_max_left _ _) (norm_nonneg _) e1, mono (le_max_left _ _) (norm_nonneg _) e2⟩
  · obtain ⟨e1, e2⟩ := h2 a ⟨ha1.le, ha.2⟩ x hx0 h0 hε (hxx.trans (min_le_right _ _)) δ hδ hδ3
    exact ⟨mono (le_max_right _ _) (norm_nonneg _) e1,
      mono (le_max_right _ _) (norm_nonneg _) e2⟩

end MockTheta.N77
