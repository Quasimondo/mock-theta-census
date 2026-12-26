module

public import MockTheta.N76DP359
public import MockTheta.N77P9B
import Mathlib.Tactic

/-!
# v279 Lemma P382 (3) (iv): v265 Lemma P359 on every sector `0 ≤ arg x ≤ ε_max < 90°`

Notation of `N76DP359`: `f_a(w) = (2πb)^{−1}·e^{−w²/(2t) + a·w/x}·Ψ(w/(2πb))` (`n76_dF x a w`),
`G₀ = n46_G0`. The proof of `N76.n76_lemmaP359` with Lemma B (i) and Lemma F on the sector
(`N77P9B`, constants `e^{(30κ+3)π}`, `κ = max(2, 1/cos ε_max)`) and with `cos ψ·cos ε ≥ ½cos ε_max`
for `0 ≤ ψ ≤ ε/2` in place of `≥ 3/8`; this needs `|x| ≤ ⅓cos ε_max` (so that the product of the
shift factors stays `≤ e`).

* `n77_p9_half_right`, `n77_p9_half_left`: the two halves on the sector `κ`;
* `n77_p9_lemmaP382_4` (tagged).
-/

@[expose] public section

open Complex Set QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N46 MockTheta.N49 MockTheta.N76

/-- The right half: `|e^Q|·|e^{−Λ(w')}|·|P| ≤ e^{63π}·|e^{G₀/t}|·(|e^{S}|·|P|)`. -/
lemma n77_p9_half_right {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re)
    {w : ℂ} (hre : 0 < w.re) :
    ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        (‖cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2))‖ * ‖n29_P x w (n29_N w)‖) ≤
      Real.exp ((30 * κ + 3) * π) * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ *
        (‖cexp ((2 * π * I * n29_N w * w + 2 * π ^ 2 * n29_N w ^ 2) / (-2 * π * I * x))‖ *
          ‖n29_P x w (n29_N w)‖) := by
  set N := n29_N w with hN
  have hspec := n29_N_spec w
  rw [← hN] at hspec
  set w' := w - 2 * π * I * N with hw'
  have hw'im : |w'.im| ≤ π := by
    rw [abs_le]; simp only [w', n29_im_shift]; constructor <;> linarith [hspec.1, hspec.2]
  have hw're : w'.re = w.re := by simp [w']
  have hB := n77_p9_B_right hx0 hκ hx hcone (by rw [hw're]; exact hre.le) hw'im
  have hG : n49_G w' = n49_G w + (2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) := by
    have hexp : cexp (-w') = cexp (-w) := by
      rw [show -w' = -w + (N : ℂ) * (2 * π * I) by simp [w']; ring, Complex.exp_add,
        Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [n49_G, n49_G, hexp, hw']
    ring_nf
    rw [I_sq]
    ring
  have hG0 : -(w ^ 2 / 2) / (-2 * π * I * x) + n49_G w / (-2 * π * I * x) =
      n46_G0 w / (-2 * π * I * x) := by
    rw [n46_G0, if_neg (not_le.2 hre), n49_G]; push_cast; ring
  have e1 : ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * ‖cexp (n49_G w' / (-2 * π * I * x))‖ =
      ‖cexp (n46_G0 w / (-2 * π * I * x))‖ *
        ‖cexp ((2 * π * I * N * w + 2 * π ^ 2 * N ^ 2) / (-2 * π * I * x))‖ := by
    rw [← norm_mul, ← norm_mul, ← Complex.exp_add, ← Complex.exp_add, hG, add_div, ← add_assoc,
      hG0]
  calc ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * (‖cexp (-fadInt x w' (1 / 2))‖ *
        ‖n29_P x w N‖) ≤ ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        ((Real.exp ((30 * κ + 3) * π) * ‖cexp (n49_G w' / (-2 * π * I * x))‖) * ‖n29_P x w N‖) := by
        gcongr
    _ = Real.exp ((30 * κ + 3) * π) * (‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        ‖cexp (n49_G w' / (-2 * π * I * x))‖) * ‖n29_P x w N‖ := by ring
    _ = _ := by rw [e1]; ring

/-- The left half: `|e^Q|·|e^{−Λ(w')}|·|P| ≤ e^{63π}·|e^{G₀/t}|·|P|`. -/
lemma n77_p9_half_left {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re)
    {w : ℂ} (hre : w.re ≤ 0) :
    ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        (‖cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2))‖ * ‖n29_P x w (n29_N w)‖) ≤
      Real.exp ((30 * κ + 3) * π) * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ *
        ‖n29_P x w (n29_N w)‖ := by
  have hpi := Real.pi_pos
  set N := n29_N w with hN
  have hspec := n29_N_spec w
  rw [← hN] at hspec
  set w' := w - 2 * π * I * N with hw'
  have hw'im : |w'.im| ≤ π := by
    rw [abs_le]; simp only [w', n29_im_shift]; constructor <;> linarith [hspec.1, hspec.2]
  have hw're : w'.re = w.re := by simp [w']
  have hexpw : cexp w' = cexp w := by
    rw [hw', Complex.exp_sub, show 2 * (π : ℂ) * I * N = N * (2 * π * I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, div_one]
  have hB := n77_p9_B_left hx0 hκ hx hcone (by rw [hw're]; exact hre) hw'im
  rw [hexpw] at hB
  have hG0 : -(w ^ 2 / 2) / (-2 * π * I * x) + Li2c (-cexp w) / (-2 * π * I * x) =
      n46_G0 w / (-2 * π * I * x) := by
    have hd : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
    rw [n46_G0, if_pos hre, n49_Li2c_eq_Li2_disc hd]; ring
  have e1 : ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ =
      ‖cexp (n46_G0 w / (-2 * π * I * x))‖ := by
    rw [← norm_mul, ← Complex.exp_add, hG0]
  calc ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ * (‖cexp (-fadInt x w' (1 / 2))‖ *
        ‖n29_P x w N‖) ≤ ‖cexp (-(w ^ 2 / 2) / (-2 * π * I * x))‖ *
        ((Real.exp ((10 * κ + 1) * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) *
          ‖n29_P x w N‖) := by
        gcongr
    _ = Real.exp ((10 * κ + 1) * π) * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ * ‖n29_P x w N‖ := by
        rw [← e1]; ring
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)) (norm_nonneg _)

/-- **v279 Lemma P382 (3) (iv)** (v265 Lemma P359 on `0 ≤ arg x ≤ ε_max`): let `0 ≤ ε_max < 90°`,
`x ≠ 0`, `|x| ≤ min(¼, ⅓cos ε_max)`, `ε = arg x ∈ [0, ε_max]`, `0 < δ < 90°`, and `w = ±ρe^{iψ}`
with `ρ > 0` and `−(90° − ε − δ) ≤ ψ ≤ ε/2` (the double sector `S_δ`). Then for every real `a`:
`|f_a(w)| ≤ C_δ·|2πb|^{−1}·|e^{a·w/x}|·|e^{G₀(w)/t}|`, `C_δ = e^{(30κ+3)π}·e^{2 + 1/sin δ}`,
`κ = max(2, 1/cos ε_max)`.

Scope: `f_a = n76_dF x a`, `G₀ = n46_G0` as in `N76.n76_lemmaP359`; `0 < δ < 90°` (the text:
`δ ≤ min(5°, ½(90° − ε_max))`); the range of `|x|` is `min(¼, ⅓cos ε_max)` (the text:
`½cos ε_max`).
[formalises: v279 Lemma P382 (3, iv)] -/
theorem n77_p9_lemmaP382_4 {εm : ℝ} (hεm : εm < π / 2) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ < π / 2)
    {x : ℂ} (hx0 : x ≠ 0) (hx3 : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 3)) (harg0 : 0 ≤ arg x)
    (harg : arg x ≤ εm) {ρ ψ σ : ℝ} (hρ : 0 < ρ)
    (hψ0 : -(π / 2 - arg x - δ) ≤ ψ) (hψ1 : ψ ≤ arg x / 2) (hσ : σ = 1 ∨ σ = -1) (a : ℝ) :
    ‖n76_dF x a ((σ * ρ : ℝ) * cexp (ψ * I))‖ ≤
      Real.exp ((30 * n77_p9_kap εm + 3) * π) * Real.exp (2 + 1 / Real.sin δ) *
        ‖(2 * π * z9_b x)⁻¹‖ *
        ‖cexp (a * ((σ * ρ : ℝ) * cexp (ψ * I)) / x)‖ *
        ‖cexp (n46_G0 ((σ * ρ : ℝ) * cexp (ψ * I)) / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hp3 := Real.pi_gt_three
  set K := n77_p9_kap εm with hK
  have hc0 : 0 < Real.cos εm := Real.cos_pos_of_mem_Ioo ⟨by linarith, hεm⟩
  have hx2 : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2) :=
    le_min (hx3.trans (min_le_left _ _)) ((hx3.trans (min_le_right _ _)).trans (by linarith))
  obtain ⟨hkx, hcone⟩ := n77_p9_sector hεm (by rw [abs_of_nonneg harg0]; exact harg) hx2
  have hκ := n77_p9_kap_ge εm
  have hxr := re_pos_sector hx0 hκ hcone
  have hX0 : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hsd := Real.sin_pos_of_pos_of_lt_pi hδ0 (by linarith)
  have hxre : x.re = ‖x‖ * Real.cos (arg x) := (Complex.norm_mul_cos_arg x).symm
  have hxim : x.im = ‖x‖ * Real.sin (arg x) := (Complex.norm_mul_sin_arg x).symm
  have hse : 0 ≤ Real.sin (arg x) := Real.sin_nonneg_of_nonneg_of_le_pi harg0 (by linarith)
  have hce : Real.cos εm ≤ Real.cos (arg x) :=
    Real.cos_le_cos_of_nonneg_of_le_pi harg0 (by linarith) harg
  set w : ℂ := (σ * ρ : ℝ) * cexp (ψ * I) with hw
  have hwre : w.re = σ * ρ * Real.cos ψ := by
    rw [hw, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have hwim : w.im = σ * ρ * Real.sin ψ := by
    rw [hw, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
  have hnw : ‖w‖ = ρ := by
    rw [hw, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_of_pos hρ]
    rcases hσ with h | h <;> rw [h] <;> simp
  have hRe : (w / x).re = σ * (ρ * Real.cos (ψ - arg x) / ‖x‖) := by
    rw [n76_re_div, hxre, hxim, hwre, hwim, Real.cos_sub]; field_simp
  have hτ : x.im / ‖x‖ ^ 2 = Real.sin (arg x) / ‖x‖ := by rw [hxim]; field_simp
  have hτ0 : 0 ≤ Real.sin (arg x) / ‖x‖ := by positivity
  have hcosψ : 0 < Real.cos ψ := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hcd : ψ ≤ 0 → Real.sin δ ≤ Real.cos (ψ - arg x) := fun h ↦ by
    rw [← Real.cos_pi_div_two_sub, ← Real.cos_neg (ψ - arg x)]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith) (by linarith)
  have hcc : 0 ≤ ψ → Real.cos εm / 2 ≤ Real.cos ψ * Real.cos (arg x) := fun h ↦ by
    have h1 : Real.cos (π / 3) ≤ Real.cos ψ :=
      Real.cos_le_cos_of_nonneg_of_le_pi h (by linarith) (by linarith)
    rw [Real.cos_pi_div_three] at h1
    nlinarith
  have hX4 : ‖x‖ * 4 ≤ 1 := by linarith [hx3.trans (min_le_left _ _)]
  have hX3 : ‖x‖ * 3 ≤ Real.cos εm := by linarith [hx3.trans (min_le_right _ _)]
  -- `4ρ sin δ ≤ ρ cos(ψ − ε)/|x|` and `3ρ/2 ≤ ρ cos ψ cos ε/|x|`
  have hk1 : ψ ≤ 0 → 4 * ρ * Real.sin δ ≤ ρ * Real.cos (ψ - arg x) / ‖x‖ := fun h ↦ by
    rw [le_div_iff₀ hX0]
    have := mul_le_mul_of_nonneg_left (hcd h) hρ.le
    nlinarith [mul_nonneg hρ.le hsd.le]
  have hk2 : 0 ≤ ψ → 3 / 2 * ρ ≤ ρ * (Real.cos ψ * Real.cos (arg x)) / ‖x‖ := fun h ↦ by
    rw [le_div_iff₀ hX0]
    have := mul_le_mul_of_nonneg_left (hcc h) hρ.le
    nlinarith [mul_le_mul_of_nonneg_left hX3 hρ.le]
  -- the shift
  set N := n29_N w with hN
  have hspec := n29_N_spec w
  rw [← hN] at hspec
  have him := (Complex.abs_im_le_norm w).trans_eq hnw
  rw [abs_le] at him
  have hNle : |(N : ℝ)| ≤ 1 + ρ := by
    have hA : 2 * π * (N : ℝ) ≤ ρ + π := by linarith [hspec.1, him.2]
    have hB : -(ρ + π) ≤ 2 * π * (N : ℝ) := by linarith [hspec.2, him.1]
    have h6 : (6 : ℝ) ≤ 2 * π := by linarith
    have hp := Real.pi_lt_d2
    rw [abs_le]; constructor
    · rcases le_or_gt (N : ℝ) 0 with h | h
      · have := mul_le_mul_of_nonpos_right h6 h
        linarith
      · linarith
    · rcases le_or_gt 0 (N : ℝ) with h | h
      · have := mul_le_mul_of_nonneg_right h6 h
        linarith
      · linarith
  rw [n76_f_split hxr, norm_mul, norm_mul, norm_mul, norm_mul, ← hN]
  rw [show Real.exp ((30 * K + 3) * π) * Real.exp (2 + 1 / Real.sin δ) *
      ‖(2 * π * z9_b x)⁻¹‖ * ‖cexp (a * w / x)‖ * ‖cexp (n46_G0 w / (-2 * π * I * x))‖ =
      ‖(2 * π * z9_b x)⁻¹‖ * ‖cexp (a * w / x)‖ * (Real.exp ((30 * K + 3) * π) *
        ‖cexp (n46_G0 w / (-2 * π * I * x))‖ * Real.exp (2 + 1 / Real.sin δ)) by ring,
    mul_assoc (‖(2 * π * z9_b x)⁻¹‖ * ‖cexp (a * w / x)‖)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hE : 1 ≤ Real.exp (2 + 1 / Real.sin δ) := Real.one_le_exp (by positivity)
  have hd2 : 1 / (2 * Real.sin δ) ≤ 2 + 1 / Real.sin δ := by
    have : 1 / (2 * Real.sin δ) ≤ 1 / Real.sin δ := one_div_le_one_div_of_le hsd (by linarith)
    linarith
  have hψa : -π ≤ ψ := by linarith
  have hψb : ψ ≤ π := by linarith
  rcases hσ with hσ | hσ
  · -- right half
    have hre : 0 < w.re := by rw [hwre, hσ]; positivity
    refine (n77_p9_half_right hx0 hκ hkx hcone hre).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hσ, one_mul] at hRe
    rw [hσ, one_mul] at hwim
    exact n76_right_bound hx0 hρ hsd hψa hψb hτ hτ0 hk1 hk2 hspec hNle hE hd2 hRe hwim
  · -- left half
    have hre : w.re ≤ 0 := by
      have e : w.re = -(ρ * Real.cos ψ) := by rw [hwre, hσ]; ring
      linarith [mul_pos hρ hcosψ]
    refine (n77_p9_half_left hx0 hκ hkx hcone hre).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hσ] at hRe
    rw [hσ] at hwim
    exact n76_left_bound hx0 hρ hsd hψa hψb hτ hτ0 hk1 hk2 hspec hNle hE hd2 hRe hwim

end MockTheta.N77
