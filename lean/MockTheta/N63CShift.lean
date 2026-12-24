module

public import MockTheta.N63CBound
public import QSeries.Analytic.LineRotate45
public import MockTheta.N53VLi2
import Mathlib.Tactic

/-!
# v252 Theorem 279, Step 2: moving `L = e^{−iδ}ℝ` onto the `−45°` line `L₄₅(w₀)`

Real `0 < x ≤ ¼`, `b = √x`, `β = 2πb`, `t = −2πix`, `G = n51_gE x (α/b)` the integrand of
`I(α/b) = n29_FI δ x (α/b)` in the variable `w = 2πby`, `d = (1 − i)/√2 = e^{−iπ/4}`
(`n63_c_d`), `L₄₅(w₀) = w₀ + ℝd`.

* `n63_c_re_div`: `Re(z/t) = −Im z/(2πx)`;
* `n63_c_im_VL`, `n63_c_im_VR`: the imaginary parts of `V_L`, `V_R`;
* `n63_c_gauss`: the Gaussian bound `|G(w)| ≤ C·e^{C|w| + Re w·Im w/(2πx)}` on the region
  `lr45_R (−π + c₀)` at the points with `Re w·Im w ≤ 0` (from `n63_c_left`, `n63_c_right`);
* `n63_c_shift`: **the contour shift** (v252 Step 2, first paragraph): for `|α| ≤ 2`,
  `0 < δ < π/4`, `0 < c₀ < π` and `−π + c₀ ≤ Re w₀ + Im w₀ < 0`,
  `I(α/b) = (1/β)·∫ G(w₀ + sd)·d ds` (absolutely convergent). Both lines pass above the pole
  ray `−i[π, ∞)`; `QSeries.Analytic.lr45_rotate`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N43 MockTheta.N46 MockTheta.N49
  MockTheta.N51 MockTheta.N53 QSeries.Analytic

/-- The direction `d = (1 − i)/√2` of the `−45°` lines. -/
def n63_c_d : ℂ := ((Real.sqrt 2 / 2 : ℝ) : ℂ) * (1 - I)

lemma n63_c_d_re : n63_c_d.re = Real.sqrt 2 / 2 := by simp [n63_c_d]

lemma n63_c_d_im : n63_c_d.im = -(Real.sqrt 2 / 2) := by simp [n63_c_d]

lemma n63_c_d_sq : n63_c_d ^ 2 = -I := by
  rw [n63_c_d, mul_pow, ← ofReal_pow, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  ring_nf; rw [I_sq]; push_cast; ring

lemma n63_c_d_norm : ‖n63_c_d‖ = 1 := by
  rw [n63_c_d, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : ‖(1 : ℂ) - I‖ = Real.sqrt 2 := by
    rw [Complex.norm_def, Complex.normSq_apply]; congr 1; simp; norm_num
  rw [this, div_mul_eq_mul_div, Real.mul_self_sqrt (by norm_num)]; norm_num

lemma n63_c_re_div {x : ℝ} (hx : 0 < x) (z : ℂ) :
    (z / (-2 * π * I * x)).re = -(z.im / (2 * π * x)) := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have e : z / (-2 * π * I * x) = z * I / ((2 * π * x : ℝ) : ℂ) := by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring
  rw [e, Complex.div_ofReal_re]
  simp [neg_div]

lemma n63_c_im_VL (α : ℝ) (w : ℂ) :
    (n53_Va α w).im = -(w.re * w.im) - 2 * π * α * w.re + (Li2c (-cexp w)).im := by
  simp [n53_Va, sq]; ring

lemma n63_c_im_VR (α : ℝ) (w : ℂ) :
    (n63_c_VR α w).im = -(2 * (w.re * w.im)) - 2 * π * α * w.re - (Li2c (-cexp (-w))).im := by
  simp [n63_c_VR, sq]; ring

/-- `2^n ≤ e^{|w| + 1}` for `n = (n29_N w).toNat`. -/
lemma n63_c_two_pow_le (w : ℂ) : (2 : ℝ) ^ (n29_N w).toNat ≤ Real.exp (‖w‖ + 1) := by
  have hpi := Real.pi_pos
  have h1 : ((n29_N w).toNat : ℝ) ≤ ‖w‖ + 1 := by
    rcases le_total 0 (n29_N w) with h | h
    · have : ((n29_N w).toNat : ℝ) = (n29_N w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      rw [this]
      have := n63_c_N_le w
      have : ‖w‖ / (2 * π) ≤ ‖w‖ := div_le_self (norm_nonneg w) (by nlinarith [Real.pi_gt_three])
      linarith
    · rw [Int.toNat_eq_zero.2 h]; simp; positivity
  calc (2 : ℝ) ^ (n29_N w).toNat ≤ Real.exp 1 ^ (n29_N w).toNat := by
        gcongr; linarith [Real.add_one_le_exp (1 : ℝ)]
    _ = Real.exp ((n29_N w).toNat * 1) := by rw [← Real.exp_nat_mul]
    _ ≤ Real.exp (‖w‖ + 1) := Real.exp_le_exp.2 (by linarith)

/-- `κ^{−n} ≤ e^{L(|w| + 1)}` for `n = (n29_N w).toNat`, `L = −log κ`, `0 < κ ≤ 1`. -/
lemma n63_c_inv_pow_le {κ : ℝ} (hκ : 0 < κ) (hκ1 : κ ≤ 1) (w : ℂ) :
    (κ ^ (n29_N w).toNat)⁻¹ ≤ Real.exp (-Real.log κ * (‖w‖ + 1)) := by
  have hpi := Real.pi_pos
  have hL : 0 ≤ -Real.log κ := by have := Real.log_nonpos hκ.le hκ1; linarith
  have h1 : ((n29_N w).toNat : ℝ) ≤ ‖w‖ + 1 := by
    rcases le_total 0 (n29_N w) with h | h
    · have : ((n29_N w).toNat : ℝ) = (n29_N w : ℝ) := by exact_mod_cast Int.toNat_of_nonneg h
      rw [this]
      have := n63_c_N_le w
      have : ‖w‖ / (2 * π) ≤ ‖w‖ := div_le_self (norm_nonneg w) (by nlinarith [Real.pi_gt_three])
      linarith
    · rw [Int.toNat_eq_zero.2 h]; simp; positivity
  have e : κ ^ (n29_N w).toNat = Real.exp ((n29_N w).toNat * Real.log κ) := by
    rw [← Real.log_pow, Real.exp_log (pow_pos hκ _)]
  rw [e, ← Real.exp_neg]
  exact Real.exp_le_exp.2 (by nlinarith)

/-- **The Gaussian bound on `R(−π + c₀)`.** -/
theorem n63_c_gauss {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) {α : ℝ} (hα : |α| ≤ 2) {c₀ : ℝ}
    (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w ∈ lr45_R (-π + c₀), w.re * w.im ≤ 0 →
      ‖n51_gE x ((α : ℂ) / z9_b x) w‖ ≤
        C * Real.exp (C * ‖w‖ + 1 / (2 * π * x) * (w.re * w.im)) := by
  have hpi := Real.pi_pos
  set κ := 1 - Real.exp (-c₀) with hκ
  have hκ0 : 0 < κ := by
    have : Real.exp (-c₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hκ1 : κ ≤ 1 := by have := Real.exp_pos (-c₀); linarith
  set L := -Real.log κ with hL
  have hL0 : 0 ≤ L := by have := Real.log_nonpos hκ0.le hκ1; linarith
  set C := Real.exp (5 * π + 1 + L + 1 / (π * x)) + 1 + L + 2 / x with hC
  have hC1 : Real.exp (5 * π + 1 + L + 1 / (π * x)) ≤ C := by
    have : 0 ≤ 2 / x := by positivity
    linarith
  have hC2 : 1 + L + 2 / x ≤ C := by have := Real.exp_pos (5 * π + 1 + L + 1 / (π * x)); linarith
  have hC0 : 0 ≤ C := by have := Real.exp_pos (5 * π + 1 + L + 1 / (π * x)); positivity
  have hxx : 0 < 2 * π * x := by positivity
  -- `Re(V/t)` bounds
  have hLi : ∀ z : ℂ, ‖z‖ ≤ 1 → |(Li2c z).im| ≤ 2 := fun z hz ↦
    (abs_im_le_norm _).trans ((n53_vl_norm_le hz).trans (by nlinarith [Real.pi_lt_d2]))
  have hα' : ∀ w : ℂ, |2 * π * α * w.re| ≤ 4 * π * ‖w‖ := by
    intro w
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    have h1 := abs_re_le_norm w
    have h2 := abs_nonneg w.re
    have h3 : |α| * |w.re| ≤ 2 * ‖w‖ := mul_le_mul hα h1 h2 (by norm_num)
    nlinarith
  refine ⟨C, hC0, fun w hw hri ↦ ?_⟩
  have key : ∀ (A K : ℝ), 0 ≤ K → K ≤ L + 1 → A ≤ ‖w‖ →
      Real.exp (5 * π) * Real.exp (K * (‖w‖ + 1)) *
        Real.exp ((w.re * w.im + 4 * π * ‖w‖ + 2) / (2 * π * x)) ≤
      C * Real.exp (C * ‖w‖ + 1 / (2 * π * x) * (w.re * w.im)) := by
    intro A K hK hKL _
    rw [← Real.exp_add, ← Real.exp_add]
    have e : 5 * π + K * (‖w‖ + 1) + (w.re * w.im + 4 * π * ‖w‖ + 2) / (2 * π * x) =
        (5 * π + K + 1 / (π * x)) + ((K + 2 / x) * ‖w‖ + 1 / (2 * π * x) * (w.re * w.im)) := by
      field_simp; ring
    rw [e, Real.exp_add]
    have hw0 := norm_nonneg w
    refine mul_le_mul (hC1.trans' (Real.exp_le_exp.2 (by linarith))) (Real.exp_le_exp.2 ?_)
      (Real.exp_pos _).le hC0
    have : (K + 2 / x) * ‖w‖ ≤ C * ‖w‖ := mul_le_mul_of_nonneg_right (by linarith) hw0
    linarith
  rcases le_or_gt w.re 0 with hre | hre
  · -- left
    have him : -π ≤ w.im := by
      rcases hw with h | h
      · linarith [h.2]
      · have := h.1; have : w.re = 0 := le_antisymm hre this; linarith [h.2]
    refine (n63_c_left hx hx4 α hre him).trans ?_
    have h2 := (n63_c_two_pow_le w).trans (by
      rw [show ‖w‖ + 1 = 1 * (‖w‖ + 1) by ring])
    have hE : ‖cexp (n53_Va α w / (-2 * π * I * x))‖ ≤
        Real.exp ((w.re * w.im + 4 * π * ‖w‖ + 2) / (2 * π * x)) := by
      rw [Complex.norm_exp, n63_c_re_div hx, n63_c_im_VL]
      refine Real.exp_le_exp.2 ?_
      rw [← neg_div, div_le_div_iff_of_pos_right hxx]
      have h1 : ‖-cexp w‖ ≤ 1 := by
        rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
      have := hLi _ h1
      have := hα' w
      have := le_abs_self (2 * π * α * w.re)
      have := neg_le_abs (Li2c (-cexp w)).im
      linarith
    calc Real.exp (5 * π) * 2 ^ (n29_N w).toNat * ‖cexp (n53_Va α w / (-2 * π * I * x))‖ ≤
        Real.exp (5 * π) * Real.exp (1 * (‖w‖ + 1)) *
          Real.exp ((w.re * w.im + 4 * π * ‖w‖ + 2) / (2 * π * x)) := by
          gcongr
      _ ≤ _ := key 0 1 zero_le_one (by linarith) (norm_nonneg w)
  · -- right
    have him : w.im ≤ 0 := by
      by_contra h; push Not at h; nlinarith
    have hs : -π + c₀ ≤ w.re + w.im := by
      rcases hw with h | h
      · linarith [h.1]
      · exact h.2
    refine (n63_c_right hx hx4 α hc₀ hre (by linarith) hs).trans ?_
    have h2 := n63_c_inv_pow_le hκ0 hκ1 (-w)
    rw [norm_neg] at h2
    have hE : ‖cexp (n63_c_VR α w / (-2 * π * I * x))‖ ≤
        Real.exp ((w.re * w.im + 4 * π * ‖w‖ + 2) / (2 * π * x)) := by
      rw [Complex.norm_exp, n63_c_re_div hx, n63_c_im_VR]
      refine Real.exp_le_exp.2 ?_
      rw [← neg_div, div_le_div_iff_of_pos_right hxx]
      have h1 : ‖-cexp (-w)‖ ≤ 1 := by
        rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 (by simp; linarith)
      have := hLi _ h1
      have := hα' w
      have := le_abs_self (2 * π * α * w.re)
      have := le_abs_self (Li2c (-cexp (-w))).im
      linarith
    calc Real.exp (5 * π) * ((1 - Real.exp (-c₀)) ^ (n29_N (-w)).toNat)⁻¹ *
          ‖cexp (n63_c_VR α w / (-2 * π * I * x))‖ ≤
        Real.exp (5 * π) * Real.exp (L * (‖w‖ + 1)) *
          Real.exp ((w.re * w.im + 4 * π * ‖w‖ + 2) / (2 * π * x)) := by
          gcongr
      _ ≤ _ := key 0 L hL0 (by linarith) (norm_nonneg w)

set_option maxHeartbeats 1000000 in
-- the contour identity with the rotation lemma and the parametrisation of `L`
/-- **Moving `L` onto `L₄₅(w₀)`.** -/
theorem n63_c_shift {x δ : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (hδ : 0 < δ) (hδ4 : δ < π / 4)
    {α : ℝ} (hα : |α| ≤ 2) {c₀ : ℝ} (hc₀ : 0 < c₀) (hc₀π : c₀ ≤ π) {w₀ : ℂ}
    (hη : -π + c₀ ≤ w₀.re + w₀.im) (hη0 : w₀.re + w₀.im < 0) :
    Integrable (fun s : ℝ ↦ n51_gE x ((α : ℂ) / z9_b x) (w₀ + s * n63_c_d) * n63_c_d) ∧
    n29_FI δ x ((α : ℂ) / z9_b x) = 1 / (2 * π * z9_b x) *
      ∫ s : ℝ, n51_gE x ((α : ℂ) / z9_b x) (w₀ + s * n63_c_d) * n63_c_d := by
  have hpi := Real.pi_pos
  have hb : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
  set β := 2 * π * Real.sqrt x with hβdef
  have hβ : 0 < β := by positivity
  have hcos : 0 < Real.cos δ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hsin : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδ (by linarith)
  have hsc : Real.sin δ < Real.cos δ := by
    rw [← Real.cos_pi_div_two_sub]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi_div_two hδ.le (by linarith) (by linarith)
  set G := n51_gE x ((α : ℂ) / z9_b x) with hG
  set v := n51_gc_v x δ with hv
  have hv0 : 0 < v.re := by
    have := n51_gc_v_re x δ 1; simp only [ofReal_one, one_mul] at this
    rw [this]; positivity
  have hv1 : v.im < 0 := by
    have := n51_gc_v_im x δ 1; simp only [ofReal_one, one_mul] at this
    rw [this]; have : 0 < 1 * (2 * π * Real.sqrt x) * Real.sin δ := by positivity
    linarith
  have hv2 : 0 < v.re + v.im := by
    have h1 := n51_gc_v_re x δ 1; have h2 := n51_gc_v_im x δ 1
    simp only [ofReal_one, one_mul] at h1 h2
    rw [h1, h2]; nlinarith [mul_pos (by positivity : (0 : ℝ) < 2 * π * Real.sqrt x)
      (sub_pos.2 hsc)]
  have hd0 : 0 < n63_c_d.re := by rw [n63_c_d_re]; positivity
  have hd1 : n63_c_d.im = -n63_c_d.re := by rw [n63_c_d_re, n63_c_d_im]
  obtain ⟨C, hC0, hbnd⟩ := n63_c_gauss hx hx4 hα hc₀
  have hdiff : ∀ w ∈ lr45_R (-π + c₀), DifferentiableAt ℂ G w := by
    intro w hw
    refine n51_gc_diff hx _ ?_
    rcases hw with h | h
    · right; linarith [h.2]
    · rcases h.1.lt_or_eq with h1 | h1
      · left; exact h1
      · right; rw [← h1] at h; linarith [h.2]
  obtain ⟨i1, i2, heq⟩ := lr45_rotate (G := G) hv0 hv1 hv2 hd0 hd1 (by linarith) hη hη0 hC0
    (by positivity : (0 : ℝ) < 1 / (2 * π * x)) hdiff hbnd
  refine ⟨i2, ?_⟩
  -- `β·I(u)` as the line integral of `G`
  have EFI : ((β : ℝ) : ℂ) * n29_FI δ x ((α : ℂ) / z9_b x) = ∫ r : ℝ, G (r * v) * v := by
    unfold n29_FI
    simp only [ofReal_im, lt_irrefl, ite_false]
    rw [← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
    have hy : (r : ℂ) * v / (2 * π * z9_b x) = r * cexp (-(δ * I)) := by
      have : ((β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
      rw [n51_gc_bb hx, ← hβdef, hv, n51_gc_v, ← hβdef]; field_simp
    simp only [hG, n51_gE, n29_gI]
    rw [hy]
    simp only [hv, n51_gc_v]
    ring
  have : ((β : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 hβ.ne'
  rw [n51_gc_bb hx, ← hβdef, ← heq, ← EFI]
  field_simp

end MockTheta.N63
