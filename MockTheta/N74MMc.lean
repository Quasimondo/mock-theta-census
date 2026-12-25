module

public import MockTheta.N74MLeft
import Mathlib.Tactic

/-!
# v121 Lemma P102 (ii): the bound for `M_c`, uniformly for `−0.2/|t| ≤ c ≤ 0`

Notation of `MockTheta.N74FC122`: `t = −2πix`, `M_c = cM x c`, the modified integrand
`e^{−cw*}F̂ = n74_f_fc x c` on the contour of Theorem 122 (the line `w* + s`, `s ≤ 2`, and the
ray `w* + 2 + (s − 2)·x/|x|`), `M* = |e^{V(w*)/t}|`.

* `n74_m_fc_line`, `n74_m_fc_ray`: the bounds of Step 4 of Theorem 122 with the factor
  `|e^{cs}|` kept, resp. `≤ 1` for `c ≤ 0` on the ray;
* `n74_m_fc_le`: `|e^{−cw*}F̂(s)| ≤ K₀·M*·e^{0.04/|t|}·e^{−0.3|s|}` for `−0.2/|t| ≤ c ≤ 0`
  (the left half-line by `n74_m_phiL_left`);
* `n74_m_Mc_le`: **`|M_c| ≤ C·|t|^{−1/2}·e^{0.04/|t|}·|exp(i·Cl₂/t)|`** uniformly for
  `0 < arg x ≤ arctan ½`, `|x|` small and `−0.2/|t| ≤ c ≤ 0`.
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N74

open MockTheta.V189 MockTheta.Z9 MockTheta.Z7 MockTheta.V118C

variable {x : ℂ}

/-- On the line: `|e^{−cw*}F̂(s)| ≤ 3·e^{cs}·|e^{V(w* + s)/t}|`. -/
lemma n74_m_fc_line (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (hcone : ‖x‖ ≤ 2 * x.re)
    {CS : ℝ} (hCS : ∀ r : ℝ, ‖fadInt x (n74_f_ws + r) (1 / 2) +
      Li2c (-cexp (n74_f_ws + r)) / (-2 * π * I * x)‖ ≤ CS * ‖-2 * π * I * x‖)
    (htC : CS * ‖-2 * π * I * x‖ ≤ 1) (c : ℝ) {s : ℝ} (hs : s ≤ 2) :
    ‖n74_f_fc x c s‖ ≤ 3 * Real.exp (c * s) * ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
  have hg : ‖cexp (c * s)‖ = Real.exp (c * s) := by
    rw [show (c : ℂ) * s = ((c * s : ℝ) : ℂ) by push_cast; ring, Complex.norm_exp_ofReal]
  have hE0 : 0 ≤ ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := norm_nonneg _
  have hexp0 := Real.exp_pos (c * s)
  by_cases hD : fadD x (n74_f_ws + s) = 0
  · have hfc : n74_f_fc x c s = cexp (n74_f_Vc x s / (-2 * π * I * x)) * cexp (c * s) := by
      simp only [n74_f_fc, n74_f_Vc, hs, hD, and_self, ↓reduceIte]
    rw [hfc, norm_mul, hg]
    nlinarith
  · rw [n74_f_fc_line hxi hx4 hcone c hs hD]
    set δ := fadInt x (n74_f_ws + s) (1 / 2) + Li2c (-cexp (n74_f_ws + s)) / (-2 * π * I * x)
    have hδ1 : ‖δ‖ ≤ 1 := (hCS s).trans htC
    have h1 : ‖cexp δ‖ ≤ 3 := by
      refine (Complex.norm_exp_le_exp_norm δ).trans ?_
      calc Real.exp ‖δ‖ ≤ Real.exp 1 := Real.exp_le_exp.2 hδ1
        _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
    rw [norm_mul, norm_mul, hg]
    calc ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * ‖cexp δ‖ * Real.exp (c * s)
        ≤ ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ * 3 * Real.exp (c * s) := by gcongr
      _ = _ := by ring

/-- On the ray, for `c ≤ 0`: `|e^{−cw*}F̂(s)| ≤ e^{21π+4}·e^{s}·|e^{V₊/t}|`. -/
lemma n74_m_fc_ray (hxi : 0 < x.im) (hx4 : ‖x‖ ≤ 1 / 4) (h89 : 0.89 * ‖x‖ ≤ x.re)
    (harg : |arg x| ≤ π / 3) {c : ℝ} (hc : c ≤ 0) {s : ℝ} (hs : 2 < s) :
    ‖n74_f_fc x c s‖ ≤ Real.exp (21 * π + 4) * Real.exp s *
      ‖cexp (n74_f_Vc x s / (-2 * π * I * x))‖ := by
  have hx0 := z9_ne_zero hxi
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hxr : 0 < x.re := by nlinarith
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_four
  have hs' : ¬ s ≤ 2 := not_le.2 hs
  have hm : max s 2 = s := max_eq_left hs.le
  simp only [n74_f_fc, n74_f_Vc, n74_f_Fhat, hs', false_and, ↓reduceIte, hm]
  obtain ⟨hre, him⟩ := n74_f_e_re_im hx0
  have ha1 : x.re / ‖x‖ ≤ 1 := (div_le_one hxn).2 ((le_abs_self _).trans (abs_re_le_norm x))
  have hb1 : x.im / ‖x‖ ≤ 1 := (div_le_one hxn).2 ((le_abs_self _).trans (abs_im_le_norm x))
  have ha0 : 0 ≤ x.re / ‖x‖ := by positivity
  have hb0 : 0 ≤ x.im / ‖x‖ := by positivity
  set e := n74_f_e x with he_def
  set w := n74_f_ws + 2 + ((s - 2 : ℝ) : ℂ) * e with hw
  have he : ‖e‖ = 1 := by
    rw [he_def, n74_f_e, norm_div, Complex.norm_real, Real.norm_of_nonneg hxn.le,
      div_self hxn.ne']
  have hwre : w.re = 2 + (s - 2) * (x.re / ‖x‖) := by
    simp [hw, n74_f_ws_re, hre]
  have hwim : w.im = 2 * π / 3 + (s - 2) * (x.im / ‖x‖) := by
    simp [hw, n74_f_ws_im, him]
  have hP := n74_f_P_ray_le hxi hx4 h89 harg (w := w) (by rw [hwre]; nlinarith)
    (by rw [hwim]; nlinarith)
  rw [n74_f_F_eq hxi]
  have hcomb : ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖ *
      ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ =
      ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
    have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
    rw [← norm_mul, ← Complex.exp_add, n74_f_Vp]
    congr 2
    field_simp
    ring
  have hE2 : ‖cexp (-(c * n74_f_ws))‖ * ‖cexp (c * w)‖ ≤ 1 := by
    rw [← norm_mul, ← Complex.exp_add, Complex.norm_exp, Real.exp_le_one_iff]
    have : (-(c * n74_f_ws) + c * w).re = c * (2 + (s - 2) * (x.re / ‖x‖)) := by
      rw [← hwre]; simp [n74_f_ws_re]
    rw [this]
    have hX0 : 0 ≤ 2 + (s - 2) * (x.re / ‖x‖) := by nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg hc hX0
  have hwim3 : w.im ≤ 3 + s := by rw [hwim]; nlinarith
  calc ‖cexp (-(c * n74_f_ws)) * (n74_f_P x w * cexp (-(w ^ 2 / (4 * (-2 * π * I * x)))) *
        cexp (c * w) * e)‖
      = ‖n74_f_P x w‖ * ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ *
          (‖cexp (-(c * n74_f_ws))‖ * ‖cexp (c * w)‖) := by
        simp only [norm_mul, he]; ring
    _ ≤ (Real.exp (21 * π + 1) * Real.exp w.im *
          ‖cexp ((w ^ 2 / 2 + (π : ℂ) ^ 2 / 6 + Li2c (-cexp (-w))) / (-2 * π * I * x))‖) *
          ‖cexp (-(w ^ 2 / (4 * (-2 * π * I * x))))‖ * 1 := by
        gcongr
    _ = Real.exp (21 * π + 1 + w.im) * ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
        rw [mul_one, mul_assoc (Real.exp (21 * π + 1) * Real.exp w.im), hcomb,
          Real.exp_add (21 * π + 1)]
    _ ≤ Real.exp (21 * π + 4 + s) * ‖cexp (n74_f_Vp w / (-2 * π * I * x))‖ := by
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ?_) (norm_nonneg _)
        linarith
    _ = _ := by rw [Real.exp_add]

/-- `|e^{V/t}| = |e^{V*/t}|·e^{Re((V − V*)·|t|/t)/|t|}`. -/
lemma n74_m_norm_exp_V (hx0 : x ≠ 0) (V W : ℂ) :
    ‖cexp (V / (-2 * π * I * x))‖ = ‖cexp (W / (-2 * π * I * x))‖ *
      Real.exp (((V - W) * (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re /
        ‖-2 * π * I * x‖) := by
  have ht : (-2 * π * I * x) ≠ 0 := by simp [hx0, Real.pi_ne_zero]
  have hT : (‖-2 * π * I * x‖ : ℝ) ≠ 0 := norm_ne_zero_iff.2 ht
  rw [Complex.norm_exp, Complex.norm_exp, ← Real.exp_add]
  congr 1
  rw [← Complex.div_ofReal_re]
  set Tc : ℂ := ((‖-2 * π * I * x‖ : ℝ) : ℂ) with hTc
  have hTc0 : Tc ≠ 0 := by rw [hTc]; exact_mod_cast hT
  have : (V - W) * (Tc / (-2 * π * I * x)) / Tc =
      V / (-2 * π * I * x) - W / (-2 * π * I * x) := by
    field_simp
    ring
  rw [this, sub_re]; ring

/-- **The integrand on the whole contour**, for `−0.2/|t| ≤ c ≤ 0` and `|t| ≤ 1/66`. -/
lemma n74_m_fc_le (hx0 : x ≠ 0) (h0 : 0 < arg x) (h1 : arg x ≤ Real.arctan (1 / 2))
    (hx4 : ‖x‖ ≤ 1 / 4)
    {CS : ℝ} (hCS : ∀ r : ℝ, ‖fadInt x (n74_f_ws + r) (1 / 2) +
      Li2c (-cexp (n74_f_ws + r)) / (-2 * π * I * x)‖ ≤ CS * ‖-2 * π * I * x‖)
    (htC : CS * ‖-2 * π * I * x‖ ≤ 1) (hT : ‖-2 * π * I * x‖ ≤ 1 / 66)
    {c : ℝ} (hc : c ≤ 0) (hcT : -c * ‖-2 * π * I * x‖ ≤ 0.2) (s : ℝ) :
    ‖n74_f_fc x c s‖ ≤ (3 * Real.exp 0.6 + Real.exp (21 * π + 4)) *
      ‖cexp (n74_f_V n74_f_ws / (-2 * π * I * x))‖ *
      Real.exp (0.04 / ‖-2 * π * I * x‖) * Real.exp (-(0.3 * |s|)) := by
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  set T := ‖-2 * π * I * x‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 (by simp [hx0, Real.pi_ne_zero])
  set M := ‖cexp (n74_f_V n74_f_ws / (-2 * π * I * x))‖
  have hM0 : 0 ≤ M := norm_nonneg _
  have hK1 : 1 ≤ Real.exp (0.04 / T) := Real.one_le_exp (by positivity)
  have hE1 := Real.exp_pos (21 * π + 4)
  have hE6 := Real.exp_pos 0.6
  have hL1 := n74_f_L1 hx0 ha hb.le hba hab s
  have hnV := n74_m_norm_exp_V hx0 (n74_f_Vc x s) (n74_f_V n74_f_ws)
  set φ := ((n74_f_Vc x s - n74_f_V n74_f_ws) *
    (((‖-2 * π * I * x‖ : ℝ) : ℂ) / (-2 * π * I * x))).re
  rcases le_or_gt s 0 with hs0 | hs0
  · -- the left half-line
    have hl := n74_m_fc_line hxi hx4 hcone hCS htC c (by linarith : s ≤ 2)
    have hφ : φ ≤ 0.04 + 0.2 * s + 0.3 * min (s + 1) 0 := by
      have h := n74_m_phiL_left ha hb.le hs0
      have e : φ = n74_f_phiL (x.re / ‖x‖) (x.im / ‖x‖) s := by
        simp only [φ, n74_f_phiL, n74_f_t_ratio hx0, n74_f_Vc, (by linarith : s ≤ 2),
          ↓reduceIte]
      rw [e]; exact h
    have hcs : c * s ≤ 0.2 * (-s) / T := by
      rw [le_div_iff₀ hT0]; nlinarith
    have hmin : min (s + 1) 0 ≤ 0 := min_le_right _ _
    have hmin' : min (s + 1) 0 ≤ s + 1 := min_le_left _ _
    have hexp : c * s + φ / T ≤ 0.04 / T + (0.3 - 0.3 * |s|) := by
      rw [abs_of_nonpos hs0]
      have h3 : 0.3 * min (s + 1) 0 / T ≤ 0.3 * min (s + 1) 0 := by
        rw [div_le_iff₀ hT0]
        have : T ≤ 1 := by linarith
        nlinarith
      have e : c * s + φ / T ≤ 0.2 * (-s) / T + (0.04 + 0.2 * s + 0.3 * min (s + 1) 0) / T :=
        add_le_add hcs (div_le_div_of_nonneg_right hφ hT0.le)
      have e2 : 0.2 * (-s) / T + (0.04 + 0.2 * s + 0.3 * min (s + 1) 0) / T =
          0.04 / T + 0.3 * min (s + 1) 0 / T := by ring
      linarith
    calc ‖n74_f_fc x c s‖ ≤ 3 * Real.exp (c * s) * (M * Real.exp (φ / T)) := by rwa [← hnV]
      _ = 3 * M * Real.exp (c * s + φ / T) := by rw [Real.exp_add]; ring
      _ ≤ 3 * M * Real.exp (0.04 / T + (0.3 - 0.3 * |s|)) := by gcongr
      _ = 3 * Real.exp 0.3 * M * Real.exp (0.04 / T) * Real.exp (-(0.3 * |s|)) := by
          have e : Real.exp (0.04 / T + (0.3 - 0.3 * |s|)) =
              Real.exp 0.3 * Real.exp (0.04 / T) * Real.exp (-(0.3 * |s|)) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [e]; ring
      _ ≤ _ := by
          have : 3 * Real.exp 0.3 ≤ 3 * Real.exp 0.6 + Real.exp (21 * π + 4) := by
            have := Real.exp_le_exp.2 (show (0.3 : ℝ) ≤ 0.6 by norm_num); linarith
          gcongr
  rcases le_or_gt s 2 with hs2 | hs2
  · -- the segment `0 < s ≤ 2`
    have hl := n74_m_fc_line hxi hx4 hcone hCS htC c hs2
    have hcs : Real.exp (c * s) ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
    have hφ : φ ≤ 0 := by
      have := le_min (sq_nonneg s) (abs_nonneg s); linarith
    have hφ' : Real.exp (φ / T) ≤ 1 := Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hφ
      hT0.le)
    have h6 : 1 ≤ Real.exp 0.6 * Real.exp (-(0.3 * |s|)) := by
      rw [← Real.exp_add, abs_of_pos hs0]; exact Real.one_le_exp (by linarith)
    calc ‖n74_f_fc x c s‖ ≤ 3 * Real.exp (c * s) * (M * Real.exp (φ / T)) := by rwa [← hnV]
      _ ≤ 3 * 1 * (M * 1) := by gcongr
      _ = 3 * M * 1 * 1 := by ring
      _ ≤ 3 * M * Real.exp (0.04 / T) * (Real.exp 0.6 * Real.exp (-(0.3 * |s|))) := by gcongr
      _ = 3 * Real.exp 0.6 * M * Real.exp (0.04 / T) * Real.exp (-(0.3 * |s|)) := by ring
      _ ≤ _ := by gcongr; linarith
  · -- the ray
    have hr := n74_m_fc_ray hxi hx4 h89 harg hc hs2
    have hm : min (s ^ 2) |s| = s := by
      rw [abs_of_pos hs0]; exact min_eq_right (by nlinarith)
    rw [hm] at hL1
    have hexp : s + φ / T ≤ -(0.3 * |s|) := by
      rw [abs_of_pos hs0]
      have : φ / T ≤ -(1 / 22 * s) / T := div_le_div_of_nonneg_right hL1 hT0.le
      have h66 : -(1 / 22 * s) / T ≤ -(3 * s) := by
        rw [div_le_iff₀ hT0]; nlinarith
      linarith
    calc ‖n74_f_fc x c s‖ ≤ Real.exp (21 * π + 4) * Real.exp s * (M * Real.exp (φ / T)) := by
          rwa [← hnV]
      _ = Real.exp (21 * π + 4) * M * Real.exp (s + φ / T) := by rw [Real.exp_add s]; ring
      _ ≤ Real.exp (21 * π + 4) * M * Real.exp (-(0.3 * |s|)) := by gcongr
      _ = Real.exp (21 * π + 4) * M * 1 * Real.exp (-(0.3 * |s|)) := by ring
      _ ≤ Real.exp (21 * π + 4) * M * Real.exp (0.04 / T) * Real.exp (-(0.3 * |s|)) := by
          gcongr
      _ ≤ _ := by gcongr; nlinarith

/-- **v121 Lemma P102 (ii), the bound for `M_c`**: uniformly for `0 < arg x ≤ arctan ½`,
`|x| ≤ ρ₀` and real `c` with `−0.2/|t| ≤ c ≤ 0`,
`|M_c| ≤ C·|t|^{−1/2}·e^{0.04/|t|}·|exp(i·Cl₂/t)|`. -/
theorem n74_m_Mc_le : ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ x : ℂ, x ≠ 0 → 0 < arg x →
    arg x ≤ Real.arctan (1 / 2) → ‖x‖ ≤ ρ₀ → ∀ c : ℝ, c ≤ 0 → -c * ‖n74_d_t x‖ ≤ 0.2 →
    ‖cM x c‖ ≤ C / √‖n74_d_t x‖ * Real.exp (0.04 / ‖n74_d_t x‖) * ‖n74_d_eC x‖ := by
  have hpi := Real.pi_pos
  have hκ := n74_d_κ_pos
  obtain ⟨CS, hCS0, hCS⟩ := n74_f_fad_line
  set K₀ := 3 * Real.exp 0.6 + Real.exp (21 * π + 4)
  have hK₀ : 0 ≤ K₀ := by positivity
  set ρ : ℝ := min (1 / 66) (1 / (CS + 1)) with hρ
  have hρ0 : 0 < ρ := lt_min (by norm_num) (by positivity)
  refine ⟨3 * K₀ * (2 / 0.3) * √(2 * π) / (2 * π), ρ / (2 * π), by positivity, by positivity,
    fun x hx0 h0 h1 hxρ c hc hcT ↦ ?_⟩
  obtain ⟨hxi, hxr, ha, hb, hba, hab, harg, h89, hcone⟩ := n74_f_sector hx0 h0 h1
  have htn : ‖-2 * π * I * x‖ = 2 * π * ‖x‖ := n74_d_t_norm x
  set T := ‖-2 * π * I * x‖ with hTdef
  have hT0 : 0 < T := norm_pos_iff.2 (by simp [hx0, Real.pi_ne_zero])
  have hTρ : T ≤ ρ := by
    rw [htn]; rwa [le_div_iff₀ (by positivity), mul_comm] at hxρ
  have hT66 : T ≤ 1 / 66 := hTρ.trans (min_le_left _ _)
  have hTCS : T ≤ 1 / (CS + 1) := hTρ.trans (min_le_right _ _)
  have hx4 : ‖x‖ ≤ 1 / 4 := by
    rw [htn] at hT66; have := Real.pi_gt_three; nlinarith [norm_nonneg x]
  have htC : CS * T ≤ 1 := by
    rw [le_div_iff₀ (by positivity)] at hTCS; nlinarith
  have hcT' : -c * T ≤ 0.2 := hcT
  have hCSx := hCS x hx0 hx4 harg
  set M := ‖cexp (n74_f_V n74_f_ws / (-2 * π * I * x))‖
  -- measurability of the integrand (as in Theorem 122)
  have hfae : AEStronglyMeasurable (n74_f_fc x c) := by
    refine Measurable.aestronglyMeasurable ?_
    unfold n74_f_fc
    refine Measurable.ite ?_ ?_ ?_
    · refine measurableSet_Iic.inter (isClosed_eq ?_ continuous_const).measurableSet
      rw [show (fun s : ℝ ↦ fadD x (n74_f_ws + s)) = fun s : ℝ ↦ n74_f_D x (n74_f_ws + s) by
        funext s; rw [n74_f_D_eq hxi]]
      unfold n74_f_D
      exact (z9_differentiable_D hxi).continuous.comp (by fun_prop)
    · refine Measurable.mul ?_ (by fun_prop)
      refine Measurable.cexp (Measurable.div_const ?_ _)
      refine (Continuous.measurable (continuous_iff_continuousAt.2 fun s ↦ ?_))
      have h := (n74_f_hasDerivAt_V (n74_f_strip_line (s : ℂ) (ofReal_im s))).continuousAt
      exact ContinuousAt.comp (g := n74_f_V) (f := fun s : ℝ ↦ n74_f_ws + (s : ℂ)) h
        (by fun_prop)
    · exact (n74_f_measurable_Fhat hxi _).const_mul _
  have hpt := n74_m_fc_le hx0 h0 h1 hx4 hCSx htC hT66 hc hcT'
  obtain ⟨hAi, hA⟩ := n74_m_expabs (k := 0.3) (by norm_num)
  set g := fun s : ℝ ↦ K₀ * M * Real.exp (0.04 / T) * Real.exp (-(0.3 * |s|))
  have hgi : Integrable g := hAi.const_mul _
  have hfi : Integrable (n74_f_fc x c) := hgi.mono' hfae (Eventually.of_forall hpt)
  have hint : ‖∫ s, n74_f_fc x c s‖ ≤ K₀ * M * Real.exp (0.04 / T) * (2 / 0.3) := by
    refine (norm_integral_le_of_norm_le hgi (Eventually.of_forall hpt)).trans (le_of_eq ?_)
    simp only [g]; rw [integral_const_mul, hA]
  -- the prefactor (as in Theorem 122)
  have hcM := n74_f_cM_eq hxi hxr c hfi
  have hmain := n74_f_main_term hxi c
  set Q := cexp (-(π ^ 2 / (12 * z7_t x) + I * π * c - z7_t x * (1 / 48 + c / 2))) *
    (2 * π * z9_b x)⁻¹ * cexp (c * n74_f_ws) with hQ
  set Mm := ((2 * π * n74_d_κ : ℝ) : ℂ) * z9_b x * cexp (n74_f_V n74_f_ws / (-2 * π * I * x))
  set q : ℂ := 1 / 48 + c / 2 with hq
  have hqn : ‖-2 * π * I * x * q‖ ≤ 1 := by
    rw [norm_mul]
    have : ‖q‖ ≤ 1 / 48 + -c / 2 := by
      refine (norm_add_le _ _).trans (le_of_eq ?_)
      rw [norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos hc]
      norm_num
    calc T * ‖q‖ ≤ T * (1 / 48 + -c / 2) := by gcongr
      _ ≤ 1 := by nlinarith
  have hE1 : ‖cexp (-2 * π * I * x * q)‖ ≤ 3 :=
    (Complex.norm_exp_le_exp_norm _).trans
      ((Real.exp_le_exp.2 hqn).trans (by linarith [Real.exp_one_lt_d9]))
  have hQM : ‖Q‖ * ‖Mm‖ ≤ 3 * (n74_d_κ * ‖n74_d_eC x‖) := by
    rw [← norm_mul, hmain, norm_mul]
    have : ‖n74_d_κ * cexp (-(π * I * c / 3)) * n74_d_eC x‖ = n74_d_κ * ‖n74_d_eC x‖ := by
      have h1 : ‖cexp (-(π * I * c / 3))‖ = 1 := by rw [Complex.norm_exp]; simp
      rw [norm_mul, norm_mul, h1, Complex.norm_real, Real.norm_of_nonneg hκ.le, mul_one]
    rw [this]
    have := mul_le_mul_of_nonneg_left hE1 (mul_nonneg hκ.le (norm_nonneg (n74_d_eC x)))
    linarith
  have hB0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 (z9_b_ne_zero hxi)
  have hbsq : ‖z9_b x‖ ^ 2 = ‖x‖ := n74_f_norm_b_sq hxi
  have hMm : ‖Mm‖ = 2 * π * n74_d_κ * ‖z9_b x‖ * M := by
    simp only [Mm, M, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity :
      (0 : ℝ) ≤ 2 * π * n74_d_κ)]
  have hsqT : √T = √(2 * π) * ‖z9_b x‖ := by
    rw [htn, ← hbsq, Real.sqrt_mul (by positivity), Real.sqrt_sq hB0.le]
  have hQM' : ‖Q‖ * M ≤ 3 * ‖n74_d_eC x‖ / (2 * π * ‖z9_b x‖) := by
    rw [le_div_iff₀ (by positivity)]
    rw [hMm] at hQM
    have : ‖Q‖ * M * (2 * π * ‖z9_b x‖) * n74_d_κ ≤ 3 * ‖n74_d_eC x‖ * n74_d_κ := by
      nlinarith
    exact le_of_mul_le_mul_right this hκ
  rw [hcM, norm_mul]
  have hE := norm_nonneg (n74_d_eC x)
  have hexp := Real.exp_pos (0.04 / T)
  calc ‖Q‖ * ‖∫ s, n74_f_fc x c s‖ ≤ ‖Q‖ * (K₀ * M * Real.exp (0.04 / T) * (2 / 0.3)) := by
        gcongr
    _ = (‖Q‖ * M) * (K₀ * Real.exp (0.04 / T) * (2 / 0.3)) := by ring
    _ ≤ 3 * ‖n74_d_eC x‖ / (2 * π * ‖z9_b x‖) * (K₀ * Real.exp (0.04 / T) * (2 / 0.3)) := by
        gcongr
    _ = 3 * K₀ * (2 / 0.3) * √(2 * π) / (2 * π) / √T * Real.exp (0.04 / T) *
          ‖n74_d_eC x‖ := by
        rw [hsqT]
        have : 0 < √(2 * π) := by positivity
        field_simp
    _ = _ := by rw [n74_d_t]

end MockTheta.N74
