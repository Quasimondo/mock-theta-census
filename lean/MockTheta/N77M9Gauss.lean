module

public import MockTheta.N77M9Kern
public import MockTheta.N77M9Cert
import Mathlib.Tactic

/-!
# A Gaussian bound for the exponent on any admissible contour (for v276 Lemma P377 (3))

For `|α| ≤ α_max < 90°` the segment integral `ℓ = ∫₀¹ log(1 + e^{−λρe^{iα}}) dλ` is `O(1/ρ)`
(`n77_m9_ell_small`): the integrand is `≤ G·e^{−u cos α_max}` at `u = λρ` (Lemma P377 (1) for
small `u`, `|log(1 + z)| ≤ (3/2)|z|` for large `u`). Hence the exponents of `|H_a|` satisfy
`E_L, E_R ≤ 2A − (ρ²/2)·sin 2δ + 2π|c|ρ` (`n77_m9_EL_gauss`, `n77_m9_ER_gauss`), with no margin
conditions. This is what makes the integrals over intermediate contours converge (the agreement
of the blocks) and gives the local bounds for their holomorphy.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.N49

/-- The constant `G` of the pointwise bound. -/
def n77_m9_Gc (αm : ℝ) : ℝ :=
  2 * (Real.log 2 + (n77_m9_MA αm + 1) * (Real.log 2 / Real.cos αm)) + 2

/-- The constant `A = G/cos α_max` of `|ρℓ| ≤ A`. -/
def n77_m9_Ac (αm : ℝ) : ℝ := n77_m9_Gc αm / Real.cos αm

lemma n77_m9_MA_nonneg (α : ℝ) : 0 ≤ n77_m9_MA α := by
  unfold n77_m9_MA; have := Real.pi_pos; positivity

/-- The pointwise bound `|log(1 + e^{−ue^{iα}})| ≤ G·e^{−u cos α_max}`. -/
lemma n77_m9_log_pt {α αm u : ℝ} (hαm0 : 0 < αm) (hαm : αm < π / 2) (hα : |α| ≤ αm)
    (hu : 0 ≤ u) :
    ‖Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))‖ ≤
      n77_m9_Gc αm * Real.exp (-(u * Real.cos αm)) := by
  have hpi := Real.pi_pos
  have hc : 0 < Real.cos αm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαm⟩
  have hα' : |α| < π / 2 := lt_of_le_of_lt hα hαm
  have hcα : Real.cos αm ≤ Real.cos α := by
    rw [← Real.cos_abs α]; exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith) hα
  have hM := n77_m9_M_mono hαm0 hα hαm
  have hM0 := n77_m9_MA_nonneg αm
  have hl2 := Real.log_pos (one_lt_two (α := ℝ))
  set u1 := Real.log 2 / Real.cos αm with hu1
  have hG0 : 0 ≤ n77_m9_Gc αm := by unfold n77_m9_Gc; positivity
  rcases le_total u u1 with h | h
  · -- small `u`: Lemma P377 (1)
    obtain ⟨hi1, hi2, hre, hre2⟩ := n77_m9_lemP377_one hα' hu
    set z := Complex.log (1 + cexp (-((u : ℂ) * cexp (α * I))))
    have hs : |Real.sin α| ≤ 1 := Real.abs_sin_le_one α
    have htau := n77_m9_tau_le_sin hα'
    have him : |z.im| ≤ u := by
      rw [abs_le]; constructor
      · rcases le_total α 0 with ha | ha
        · have := (hi1 ha).1; nlinarith [abs_nonneg (Real.sin α)]
        · have := (hi2 ha).1; have := le_abs_self (Real.sin α); nlinarith
      · rcases le_total α 0 with ha | ha
        · have := (hi1 ha).2; nlinarith
        · have := (hi2 ha).2; nlinarith [abs_nonneg (Real.sin α)]
    have hre' : |z.re| ≤ Real.log 2 + n77_m9_MA αm * u := by
      have h1 := le_of_max_le_left hre
      rw [abs_le]; constructor <;> nlinarith
    have hz : ‖z‖ ≤ Real.log 2 + (n77_m9_MA αm + 1) * u1 := by
      refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
      have : n77_m9_MA αm * u + u ≤ (n77_m9_MA αm + 1) * u1 := by nlinarith
      linarith
    have he : 1 / 2 ≤ Real.exp (-(u * Real.cos αm)) := by
      have : u * Real.cos αm ≤ Real.log 2 := by
        have := mul_le_mul_of_nonneg_right h hc.le
        rwa [hu1, div_mul_cancel₀ _ hc.ne'] at this
      have h2 := Real.exp_le_exp.2 (neg_le_neg this)
      rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at h2
      linarith
    unfold n77_m9_Gc
    have h0 : 0 ≤ Real.log 2 + (n77_m9_MA αm + 1) * u1 := by positivity
    nlinarith
  · -- large `u`: `|z| ≤ 1/2`
    set w := cexp (-((u : ℂ) * cexp (α * I)))
    have hw : ‖w‖ = Real.exp (-(u * Real.cos α)) := by
      rw [Complex.norm_exp]; congr 1
      rw [neg_re, re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hw2 : ‖w‖ ≤ Real.exp (-(u * Real.cos αm)) := by
      rw [hw]; exact Real.exp_le_exp.2 (by nlinarith)
    have hw1 : Real.exp (-(u * Real.cos αm)) ≤ 1 / 2 := by
      have : Real.log 2 ≤ u * Real.cos αm := by
        have := mul_le_mul_of_nonneg_right h hc.le
        rwa [hu1, div_mul_cancel₀ _ hc.ne'] at this
      have h2 := Real.exp_le_exp.2 (neg_le_neg this)
      rw [Real.exp_neg (Real.log 2), Real.exp_log two_pos] at h2
      linarith
    have := Complex.norm_log_one_add_half_le_self (hw2.trans hw1)
    have hE := (Real.exp_pos (-(u * Real.cos αm))).le
    have : 3 / 2 ≤ n77_m9_Gc αm := by
      unfold n77_m9_Gc; have : 0 ≤ (n77_m9_MA αm + 1) * u1 := by positivity
      linarith
    nlinarith

lemma n77_m9_int_exp {k : ℝ} (hk : 0 < k) :
    ∫ x in (0 : ℝ)..1, Real.exp (-(k * x)) ≤ 1 / k := by
  have hd : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x ↦ -Real.exp (-(k * x)) / k)
      (Real.exp (-(k * x))) x := fun x _ ↦ by
    have h := (((hasDerivAt_id x).const_mul k).neg.exp).neg.div_const k
    exact h.congr_deriv (by simp only [id, mul_one, Pi.neg_apply]; field_simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (by exact (by fun_prop : Continuous fun x ↦ Real.exp (-(k * x))).intervalIntegrable _ _)]
  simp only [mul_zero, neg_zero, Real.exp_zero, mul_one]
  have := (Real.exp_pos (-k)).le
  rw [div_sub_div_same, div_le_div_iff_of_pos_right hk]; linarith

/-- **`ℓ = O(1/ρ)`**: `ρ·|ℓ| ≤ A` for `|α| ≤ α_max < 90°`. -/
theorem n77_m9_ell_small {ρ α αm : ℝ} (hαm0 : 0 < αm) (hαm : αm < π / 2) (hα : |α| ≤ αm)
    (hρ : 0 ≤ ρ) : ρ * ‖n49_ellL (n49_wL ρ α)‖ ≤ n77_m9_Ac αm := by
  have hc : 0 < Real.cos αm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hαm⟩
  have hG0 : 0 ≤ n77_m9_Gc αm := by
    unfold n77_m9_Gc; have := n77_m9_MA_nonneg αm; have := Real.log_pos one_lt_two
    have : 0 ≤ Real.log 2 / Real.cos αm := by positivity
    positivity
  have hA0 : 0 ≤ n77_m9_Ac αm := by unfold n77_m9_Ac; positivity
  rcases hρ.eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul]; exact hA0
  have hb : ‖n49_ellL (n49_wL ρ α)‖ ≤
      ∫ x in (0 : ℝ)..1, n77_m9_Gc αm * Real.exp (-((ρ * Real.cos αm) * x)) := by
    unfold n49_ellL
    refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Eventually.of_forall fun x hx ↦ ?_)
      ((by fun_prop : Continuous fun x : ℝ ↦
        n77_m9_Gc αm * Real.exp (-((ρ * Real.cos αm) * x))).intervalIntegrable _ _)
    rw [n77_m9_line_eq]
    have := n77_m9_log_pt hαm0 hαm hα (mul_nonneg hx.1.le hρ)
    refine this.trans_eq ?_
    congr 2; ring
  rw [intervalIntegral.integral_const_mul] at hb
  have hi := n77_m9_int_exp (mul_pos hpos hc)
  calc ρ * ‖n49_ellL (n49_wL ρ α)‖ ≤ ρ * (n77_m9_Gc αm * (1 / (ρ * Real.cos αm))) := by
        gcongr; exact hb.trans (mul_le_mul_of_nonneg_left hi hG0)
    _ = n77_m9_Ac αm := by unfold n77_m9_Ac; field_simp

/-- **Gaussian bound, left half**: `E_L ≤ 2A − (ρ²/2)·sin 2δ + 2π|c|ρ`. -/
theorem n77_m9_EL_gauss {β δ ρ αm : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) (hαm0 : 0 < αm)
    (hαm : αm < π / 2) (hα : |β - δ| ≤ αm) (c : ℝ) :
    n77_m9_EL β δ ρ c ≤ 2 * n77_m9_Ac αm - ρ ^ 2 / 2 * Real.sin (2 * δ) + 2 * π * |c| * ρ := by
  obtain ⟨-, hψ⟩ := n49_prop1_i_left h hρ
  have hl := n77_m9_ell_small hαm0 hαm hα hρ
  unfold n77_m9_EL
  rw [hψ]
  set ℓ := n49_ellL (n49_wL ρ (β - δ))
  have hcγ := (n49_cos_pos h).2
  have h1 : |ρ * (-ℓ.im * Real.cos (β + δ) + ℓ.re * Real.sin (β + δ))| ≤ 2 * n77_m9_Ac αm := by
    rw [abs_mul, abs_of_nonneg hρ]
    have := abs_add_le (-ℓ.im * Real.cos (β + δ)) (ℓ.re * Real.sin (β + δ))
    have a1 : |-ℓ.im * Real.cos (β + δ)| ≤ ‖ℓ‖ := by
      rw [abs_mul, abs_neg]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Complex.abs_im_le_norm ℓ)
    have a2 : |ℓ.re * Real.sin (β + δ)| ≤ ‖ℓ‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (Complex.abs_re_le_norm ℓ)
    nlinarith
  have h2 : -(2 * π * c * ρ * Real.cos (β + δ)) ≤ 2 * π * |c| * ρ := by
    have := Real.pi_pos
    have : -(c * Real.cos (β + δ)) ≤ |c| := by
      have := abs_mul c (Real.cos (β + δ))
      have := neg_abs_le (c * Real.cos (β + δ))
      have := mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one (β + δ))
      linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * π * ρ)
    linarith
  have := (abs_le.1 h1).2
  nlinarith

/-- **Gaussian bound, right half**: `E_R ≤ 2A − (ρ²/2)·sin 2δ + 2π|c|ρ`. -/
theorem n77_m9_ER_gauss {β δ ρ αm : ℝ} (h : n49_adm β δ) (hρ : 0 ≤ ρ) (hαm0 : 0 < αm)
    (hαm : αm < π / 2) (hα : |β - δ| ≤ αm) (c : ℝ) :
    n77_m9_ER β δ ρ c ≤ 2 * n77_m9_Ac αm - ρ ^ 2 / 2 * Real.sin (2 * δ) + 2 * π * |c| * ρ := by
  obtain ⟨-, hψ⟩ := n49_prop1_i_right h hρ
  have hl := n77_m9_ell_small hαm0 hαm hα hρ
  unfold n77_m9_ER
  rw [hψ, n49_ellR_eq]
  set ℓ := n49_ellL (n49_wL ρ (β - δ))
  have hs : 0 ≤ Real.sin (2 * δ) := by
    obtain ⟨hδ, hb⟩ := h
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [abs_nonneg β, Real.pi_pos])
  have h1 : |ρ * (ℓ.im * Real.cos (β + δ) - ℓ.re * Real.sin (β + δ))| ≤ 2 * n77_m9_Ac αm := by
    rw [abs_mul, abs_of_nonneg hρ]
    have := abs_sub (ℓ.im * Real.cos (β + δ)) (ℓ.re * Real.sin (β + δ))
    have a1 : |ℓ.im * Real.cos (β + δ)| ≤ ‖ℓ‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)).trans
        (Complex.abs_im_le_norm ℓ)
    have a2 : |ℓ.re * Real.sin (β + δ)| ≤ ‖ℓ‖ := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)).trans
        (Complex.abs_re_le_norm ℓ)
    nlinarith
  have h2 : -(2 * π * c * ρ * Real.cos (β + δ)) ≤ 2 * π * |c| * ρ := by
    have := Real.pi_pos
    have : -(c * Real.cos (β + δ)) ≤ |c| := by
      have := abs_mul c (Real.cos (β + δ))
      have := neg_abs_le (c * Real.cos (β + δ))
      have := mul_le_of_le_one_right (abs_nonneg c) (Real.abs_cos_le_one (β + δ))
      linarith
    have := mul_le_mul_of_nonneg_left this (by positivity : (0 : ℝ) ≤ 2 * π * ρ)
    linarith
  have := (abs_le.1 h1).2
  have : 0 ≤ ρ ^ 2 / 2 * Real.sin (2 * δ) := by positivity
  nlinarith

end MockTheta.N77
