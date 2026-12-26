module

public import MockTheta.N77P9B
public import MockTheta.N62GContour
public import MockTheta.N62VBound
public import MockTheta.N75C1P255
public import MockTheta.N33PropE
public import QSeries.Analytic.PolylineShift
import Mathlib.Tactic

/-!
# v279 Theorem 313 (2): uniform exponential decay of the kernel integral up to `z = 1`

For `½ ≤ a ≤ 1`, `0 < ε = arg x ≤ ε_max < 90°`, `0 < |x| ≤ min(¼, ½cos ε_max)`:
`|K| = |i·P·e^{−πia}·I(a/b)| ≤ C(ε_max)·(|x| sin ε)^{−1/2}·e^{−(2a − 11/12)π sin ε/(2|x|)}`.

The proof of the text: the line of `I(a/b)` (in the variable `w = 2πby`) is moved down to the
lower edge `Im w = −π` of the strip (`n77_p9_shift`; no pole lies in `−π − π Re x < Im w`,
`n77_p9_good_low`), where `F = e^{Q_a/t}·e^{−Λ}` (`n77_p9_F_strip_eq`) and Lemma P382 (3) (i)
in the form with the limit from inside the strip (`n77_p9_B_left`, `n77_p9_B_right`) gives
`|F(r − iπ)| ≤ e^{(30κ+3)π}·e^{(sin ε·(−r²/2 + (5/6 − 2a)π²))/(2π|x|)}` (`n77_p9_F_low`); the
Gaussian integral and `|P| = e^{π Im x/3}·e^{π sin ε/(24|x|)}/(√2|x|^{1/2})` finish.

* `n77_p9_good_low`, `n77_p9_F_diff_low`: `F` is holomorphic on `Im w > −π − π Re x`;
* `n77_p9_Psi_negpi`, `n77_p9_F_strip_eq`: `F = e^{Q_a/t}·e^{−Λ}` on the closed strip;
* `n77_p9_F_decay_left`, `n77_p9_F_decay_right`: decay at the ends of `−π ≤ Im w ≤ 0`;
* `n77_p9_F_low`: the bound on the lower edge;
* `n77_p9_line`: `I(u) = (2πb)^{−1}∫_ℝ F` for `Re x > 0`, `Im x > 0` (`n62_g_line` without the
  cone condition);
* `n77_p9_thm313_2` (tagged).
-/

@[expose] public section

open Complex Set Filter Topology MeasureTheory QSeries.Analytic QSeries.Modular
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N29 MockTheta.Z9 MockTheta.N49 MockTheta.N54 MockTheta.N62
  MockTheta.N33 MockTheta.N34 MockTheta.N39 MockTheta.N46 MockTheta.N75 MockTheta.N21

/-- No zero of the denominators in `Im w > −π − π Re x`. -/
lemma n77_p9_good_low {x : ℂ} (hx : 0 < x.re) {w : ℂ} (hw : -π - π * x.re < w.im) :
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
  rw [him] at hw
  nlinarith [Real.pi_pos, mul_nonneg hn hx.le, mul_nonneg (mul_nonneg hn hx.le) Real.pi_pos.le,
    mul_nonneg hm Real.pi_pos.le]

lemma n77_p9_F_diff_low {x : ℂ} (hx : 0 < x.re) (u : ℂ) {w : ℂ} (hw : -π - π * x.re < w.im) :
    DifferentiableAt ℂ (n54_s_F x u) w := by
  have hslit : x ∈ slitPlane := Or.inl hx
  have hP : DifferentiableAt ℂ (fun w : ℂ ↦ n34_e_iPhi x (w / (2 * π * z9_b x))) w :=
    (n39_iPhi_diff hslit (n77_p9_good_low hx hw)).comp w
      (f := fun w : ℂ ↦ (x, w / (2 * π * z9_b x))) (by fun_prop)
  exact (by fun_prop : DifferentiableAt ℂ (fun w : ℂ ↦ cexp (-(π * I * (w / (2 * π * z9_b x)) ^ 2) +
    2 * π * u * (w / (2 * π * z9_b x)))) w).mul hP

/-- `Ψ = e^{−Λ}` on the lower edge `Im w = −π`. -/
lemma n77_p9_Psi_negpi {x : ℂ} (hx : 0 < x.re) {w : ℂ} (h : w.im = -π) :
    n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) = cexp (-fadInt x w (1 / 2)) := by
  have hb := n29_b_ne hx
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  have hw' : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
  have hN : n29_N w = 0 := by
    rw [n29_N, h, Int.floor_eq_iff]
    have : -π / (2 * π) = -(1 / 2) := by field_simp
    rw [this]; norm_num
  rw [n29_Psi, hw', hN, n29_T]
  simp [n29_P]

/-- `F(w) = e^{(−w²/2 − 2πiaw)/t}·e^{−Λ(w)}` on the closed strip `|Im w| ≤ π`. -/
lemma n77_p9_F_strip_eq {x : ℂ} (hx : 0 < x.re) (hcx : (1 / 2 : ℝ) < (x⁻¹).re) (a : ℂ) {w : ℂ}
    (h1 : -π ≤ w.im) (h2 : w.im ≤ π) :
    n54_s_F x (a / z9_b x) w = cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x)) *
      cexp (-fadInt x w (1 / 2)) := by
  have hg : -π - π * x.re < w.im := by nlinarith [Real.pi_pos]
  have e : n54_s_F x (a / z9_b x) w = cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) /
      (-2 * π * I * x)) * n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) := by
    unfold n54_s_F
    rw [n34_e_iPhi_eq_Psi hx (c := 1 / 2) (by norm_num) (by norm_num) hcx (n77_p9_good_low hx hg),
      n62_g_gauss hx]
  rw [e]
  congr 1
  rcases h1.lt_or_eq with h1 | h1
  · rcases h2.lt_or_eq with h2 | h2
    · exact n49_Psi_strip hx (abs_lt.2 ⟨h1, h2⟩)
    · exact n62_v_Psi_pi hx hcx h2
  · exact n77_p9_Psi_negpi hx h1.symm

/-- `Li₂` of a real number in `[0, 1]` is real, in `[0, π²/6]`. -/
lemma n77_p9_Li2_real {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    V210.Li2 (y : ℂ) = (Li2R y : ℂ) ∧ 0 ≤ Li2R y := by
  refine ⟨?_, tsum_nonneg fun m ↦ by positivity⟩
  simp only [V210.Li2, Li2R, Complex.ofReal_tsum]
  push_cast; rfl

variable {εm : ℝ}

/-- The pointwise bound on the strip from Lemma P382 (3) (i): `|F| ≤ e^{(30κ+3)π}·|e^{Z/t}|`
with `Z = Q_a + Li₂(−e^w)` (left) or `Z = Q_a + G(w)` (right, the limit from inside the strip). -/
lemma n77_p9_F_le_left {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) (a : ℝ) {w : ℂ} (hre : w.re ≤ 0) (h1 : -π ≤ w.im) (h2 : w.im ≤ π) :
    ‖n54_s_F x (a / z9_b x) w‖ ≤ Real.exp ((30 * κ + 3) * π) *
      Real.exp ((x.im * (-(w ^ 2 / 2) - 2 * π * I * a * w + Li2c (-cexp w)).re -
        x.re * (-(w ^ 2 / 2) - 2 * π * I * a * w + Li2c (-cexp w)).im) / (2 * π * ‖x‖ ^ 2)) := by
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hcx := half_lt_inv_re_sector hx0 hκ hx hcone
  rw [n77_p9_F_strip_eq hxr hcx a h1 h2, norm_mul]
  have hB := n77_p9_B_left hx0 hκ hx hcone hre (abs_le.2 ⟨h1, h2⟩)
  have hE : Real.exp ((10 * κ + 1) * π) ≤ Real.exp ((30 * κ + 3) * π) :=
    Real.exp_le_exp.2 (by nlinarith)
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x))‖ *
        (Real.exp ((30 * κ + 3) * π) * ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖) := by
        gcongr
        exact hB.trans (mul_le_mul_of_nonneg_right hE (norm_nonneg _))
    _ = _ := by
        rw [mul_left_comm, ← norm_mul, ← Complex.exp_add, ← add_div, Complex.norm_exp,
          n54_s_re_div _ hx0]

lemma n77_p9_F_le_right {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) (a : ℝ) {w : ℂ} (hre : 0 ≤ w.re) (h1 : -π ≤ w.im) (h2 : w.im ≤ π) :
    ‖n54_s_F x (a / z9_b x) w‖ ≤ Real.exp ((30 * κ + 3) * π) *
      Real.exp ((x.im * (-(w ^ 2 / 2) - 2 * π * I * a * w + n49_G w).re -
        x.re * (-(w ^ 2 / 2) - 2 * π * I * a * w + n49_G w).im) / (2 * π * ‖x‖ ^ 2)) := by
  have hxr := re_pos_sector hx0 hκ hcone
  have hcx := half_lt_inv_re_sector hx0 hκ hx hcone
  rw [n77_p9_F_strip_eq hxr hcx a h1 h2, norm_mul]
  have hB := n77_p9_B_right hx0 hκ hx hcone hre (abs_le.2 ⟨h1, h2⟩)
  calc _ ≤ ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * a * w) / (-2 * π * I * x))‖ *
        (Real.exp ((30 * κ + 3) * π) * ‖cexp (n49_G w / (-2 * π * I * x))‖) := by gcongr
    _ = _ := by
        rw [mul_left_comm, ← norm_mul, ← Complex.exp_add, ← add_div, Complex.norm_exp,
          n54_s_re_div _ hx0]

/-- The bound on the lower edge `w = r − iπ` for `½ ≤ a ≤ 1`. -/
lemma n77_p9_F_low {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) (hxi : 0 < x.im) {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 1) (r : ℝ) :
    ‖n54_s_F x (a / z9_b x) (r - π * I)‖ ≤ Real.exp ((30 * κ + 3) * π) *
      Real.exp (x.im * (-(r ^ 2 / 2) + (5 / 6 - 2 * a) * π ^ 2) / (2 * π * ‖x‖ ^ 2)) := by
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx0; positivity
  have hre : (r - π * I : ℂ).re = r := by simp
  have him : (r - π * I : ℂ).im = -π := by simp
  have hexp : cexp (-(π * I)) = -1 := by
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
  rcases lt_or_ge r 0 with hr | hr
  · refine (n77_p9_F_le_left hx0 hκ hx hcone a (by rw [hre]; exact hr.le) (by rw [him])
      (by rw [him]; linarith)).trans ?_
    have hy : -cexp (r - π * I) = ((Real.exp r : ℝ) : ℂ) := by
      rw [sub_eq_add_neg, Complex.exp_add, hexp, ← Complex.ofReal_exp]; ring
    have hy1 : Real.exp r < 1 := Real.exp_lt_one_iff.2 hr
    have hL := n75_c1_Li2c_ofReal (x := Real.exp r)
      (by rw [abs_of_pos (Real.exp_pos r)]; exact hy1.le) hy1.ne
    have hL0 := (n77_p9_Li2_real (Real.exp_pos r).le hy1.le).2
    have hL6 : Li2R (Real.exp r) ≤ π ^ 2 / 6 := by
      have h := n46_norm_Li2_le (z := ((Real.exp r : ℝ) : ℂ)) (by
        rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos r).le]; exact hy1.le)
      rw [(n77_p9_Li2_real (Real.exp_pos r).le hy1.le).1, Complex.norm_real,
        Real.norm_of_nonneg hL0] at h
      exact h
    rw [hy, hL]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    rw [div_le_div_iff_of_pos_right hden]
    have e1 : (-((r - π * I : ℂ) ^ 2 / 2) - 2 * π * I * a * (r - π * I) +
        (Li2R (Real.exp r) : ℂ)).re = -(r ^ 2 / 2) + π ^ 2 / 2 - 2 * π ^ 2 * a +
        Li2R (Real.exp r) := by
      simp [sq]; ring
    have e2 : (-((r - π * I : ℂ) ^ 2 / 2) - 2 * π * I * a * (r - π * I) +
        (Li2R (Real.exp r) : ℂ)).im = π * (1 - 2 * a) * r := by
      simp [sq]; ring
    rw [e1, e2]
    have : 0 ≤ x.re * (π * (1 - 2 * a) * r) := by
      apply mul_nonneg hxr.le
      have : 1 - 2 * a ≤ 0 := by linarith
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpi.le this]
    nlinarith
  · refine (n77_p9_F_le_right hx0 hκ hx hcone a (by rw [hre]; exact hr) (by rw [him])
      (by rw [him]; linarith)).trans ?_
    have hy : -cexp (-(r - π * I)) = ((Real.exp (-r) : ℝ) : ℂ) := by
      rw [neg_sub, sub_eq_add_neg, Complex.exp_add, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
        Complex.exp_pi_mul_I]
      push_cast; ring
    have hy1 : Real.exp (-r) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    obtain ⟨hM, hM0⟩ := n77_p9_Li2_real (Real.exp_pos (-r)).le hy1
    have hG : n49_G (r - π * I) = -(Li2R (Real.exp (-r)) : ℂ) - (π : ℂ) ^ 2 / 6 -
        (r - π * I) ^ 2 / 2 := by
      rw [n49_G, hy, hM]
    rw [hG]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
    rw [div_le_div_iff_of_pos_right hden]
    have hπ2 : ((π : ℂ) ^ 2 / 6) = ((π ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
    have e1 : (-((r - π * I : ℂ) ^ 2 / 2) - 2 * π * I * a * (r - π * I) +
        (-(Li2R (Real.exp (-r)) : ℂ) - (π : ℂ) ^ 2 / 6 - (r - π * I) ^ 2 / 2)).re =
        -r ^ 2 + π ^ 2 - 2 * π ^ 2 * a - Li2R (Real.exp (-r)) - π ^ 2 / 6 := by
      rw [hπ2]; simp [sq]; ring
    have e2 : (-((r - π * I : ℂ) ^ 2 / 2) - 2 * π * I * a * (r - π * I) +
        (-(Li2R (Real.exp (-r)) : ℂ) - (π : ℂ) ^ 2 / 6 - (r - π * I) ^ 2 / 2)).im =
        2 * π * (1 - a) * r := by
      rw [hπ2]; simp [sq]; ring
    rw [e1, e2]
    have : 0 ≤ x.re * (2 * π * (1 - a) * r) := by
      apply mul_nonneg hxr.le
      have : 0 ≤ 1 - a := by linarith
      positivity
    nlinarith [mul_nonneg hxi.le (sq_nonneg r)]

/-- **The state integral as a line integral in `w`** (`Im x > 0`, `Re x > 0`):
`I(u) = (1/(2πb))·∫_ℝ F(s) ds`, `F = n54_s_F x u` (`n62_g_line` without the cone condition). -/
theorem n77_p9_line {x : ℂ} (hxi : 0 < x.im) (hxr : 0 < x.re)
    (u : ℂ) {δ : ℝ} (hδ : 0 < δ) (hδ' : δ < π / 2 - |arg (z9_b x)|) :
    n29_FI δ x u = 1 / (2 * π * z9_b x) * ∫ s : ℝ, n54_s_F x u s := by
  have hpi := Real.pi_pos
  have hx0 : x ≠ 0 := fun h ↦ by rw [h] at hxi; simp at hxi
  have hslit : x ∈ slitPlane := Or.inl hxr
  have hbe' : z9_b x * cexp (-(arg (z9_b x) * I)) = ‖z9_b x‖ := by
    have h := norm_mul_exp_arg_mul_I (z9_b x)
    have : z9_b x * cexp (-(arg (z9_b x) * I)) =
        ‖z9_b x‖ * (cexp (arg (z9_b x) * I) * cexp (-(arg (z9_b x) * I))) := by
      rw [← mul_assoc, h]
    rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
  set b := z9_b x with hbdef
  have hb0 : b ≠ 0 := z9_b_ne_zero hxi
  set β := arg b with hβdef
  have hβx : β = arg x / 2 := n54_s_arg_b hx0
  have hβ0 : 0 < β := (z9_arg_b hxi).1
  have hargx : |arg x| < π / 2 := abs_arg_lt_pi_div_two_iff.2 (Or.inl hxr)
  have hβ' : β < π / 2 - |β| := by
    rw [abs_of_pos hβ0, hβx]; rw [abs_lt] at hargx; linarith
  set e : ℂ := cexp (-(β * I)) with he
  have he0 : e ≠ 0 := Complex.exp_ne_zero _
  set ρ := ‖b‖ with hρ
  have hρ0 : 0 < ρ := norm_pos_iff.2 hb0
  have hbe : b * e = ρ := hbe'
  have h1 : n29_FI δ x u = n29_FI β x u := (n33_indep hslit hδ hδ' hβ0 hβ' u).1
  have h2 : n29_FI β x u = ∫ r : ℝ, n21_g x u (r * e) * e := by
    simp only [n29_FI, ite_eq_left hxi, n21_I, e]
  set F := n54_s_F x u with hF
  have hpt : ∀ r : ℝ, (((2 * π * ρ * r : ℝ)) : ℂ) / (2 * π * b) = r * e := by
    intro r
    have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
    rw [div_eq_iff (by simp [hpi0, hb0])]; push_cast; rw [← hbe]; ring
  have h3 : ∫ r : ℝ, n21_g x u (r * e) * e = ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e := by
    refine integral_congr_ae ?_
    filter_upwards [n29_ae_N_ne_zero hxi he0] with r hr
    simp only [hF, n54_s_F, hpt, n21_g, n34_e_iPhi_upper hxi hr, div_eq_mul_inv, ← hbdef]
  have h4 : ∫ r : ℝ, F (((2 * π * ρ) * r : ℝ)) * e =
      e * (2 * π * ρ : ℝ)⁻¹ * ∫ s : ℝ, F s := by
    rw [integral_mul_const, Measure.integral_comp_mul_left (fun s : ℝ ↦ F s),
      abs_of_pos (by positivity), Complex.real_smul]
    push_cast; ring
  rw [h1, h2, h3, h4]
  congr 1
  have hpi0 : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 hpi.ne'
  have hρc : (ρ : ℂ) ≠ 0 := ofReal_ne_zero.2 hρ0.ne'
  push_cast; rw [← hbe]; field_simp

/-- Decay at the left end of the strip `−π ≤ Im w ≤ 0` (`a ≥ ½`). -/
lemma n77_p9_F_decay_left {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) (hxi : 0 < x.im) {a : ℝ} (ha0 : 1 / 2 ≤ a) {w : ℂ}
    (hre : w.re ≤ -(2 / x.im)) (h1 : -π ≤ w.im) (h2 : w.im ≤ 0) :
    ‖n54_s_F x (a / z9_b x) w‖ ≤ Real.exp ((30 * κ + 3) * π) * Real.exp (π / ‖x‖) *
      Real.exp (1 / (2 * π * ‖x‖ ^ 2) * w.re) := by
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have hxrn : x.re ≤ ‖x‖ := re_le_norm x
  have h2i : 0 < 2 / x.im := by positivity
  have hR0 : w.re ≤ 0 := by linarith
  refine (n77_p9_F_le_left hx0 hκ hx hcone a hR0 h1 (by linarith)).trans ?_
  rw [mul_assoc (Real.exp ((30 * κ + 3) * π))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.exp_add, Real.exp_le_exp]
  set L := Li2c (-cexp w)
  have hL : ‖L‖ ≤ π ^ 2 / 6 := by
    have hn1 : ‖-cexp w‖ ≤ 1 := by
      rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hR0
    simp only [L]; rw [n49_Li2c_eq_Li2_disc hn1]; exact n46_norm_Li2_le hn1
  obtain ⟨hLr, hLi⟩ := n54_s_abs_re_im_le hL
  rw [abs_le] at hLr hLi
  set R := w.re
  set v := w.im
  have e1 : (-(w ^ 2 / 2) - 2 * π * I * a * w + L).re =
      -(R ^ 2 - v ^ 2) / 2 + 2 * π * a * v + L.re := by
    rw [add_re, n54_s_Q_re]
  have e2 : (-(w ^ 2 / 2) - 2 * π * I * a * w + L).im = -(R * v) - 2 * π * a * R + L.im := by
    rw [add_im, n54_s_Q_im]
  rw [e1, e2]
  have hN : x.im * (-(R ^ 2 - v ^ 2) / 2 + 2 * π * a * v + L.re) -
      x.re * (-(R * v) - 2 * π * a * R + L.im) ≤ R + π ^ 2 * ‖x‖ := by
    have hv2 : v ^ 2 ≤ π ^ 2 := by nlinarith
    have k1 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ _ := by gcongr
    have k2 : x.im * (2 * π * a * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxi.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2)
    have k3 : x.im * L.re ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.im * L.re ≤ x.im * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have k4 : x.re * (R * (v + 2 * π * a)) ≤ 0 := by
      apply mul_nonpos_of_nonneg_of_nonpos hxr.le
      exact mul_nonpos_of_nonpos_of_nonneg hR0 (by nlinarith)
    have k5 : -(x.re * L.im) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.re * L.im) ≤ x.re * (π ^ 2 / 6) := by nlinarith
        _ ≤ _ := by gcongr
    have k6 : -R ≤ x.im * R ^ 2 / 2 := by
      have : 2 ≤ x.im * (-R) := by
        have := mul_le_mul_of_nonneg_left (show 2 / x.im ≤ -R by linarith) hxi.le
        rwa [mul_div_cancel₀ _ hxi.ne'] at this
      nlinarith
    nlinarith
  calc (x.im * (-(R ^ 2 - v ^ 2) / 2 + 2 * π * a * v + L.re) -
        x.re * (-(R * v) - 2 * π * a * R + L.im)) / (2 * π * ‖x‖ ^ 2)
      ≤ (R + π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2) := by gcongr
    _ ≤ π / ‖x‖ + 1 / (2 * π * ‖x‖ ^ 2) * R := by
      have e : (R + π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2) =
          π / (2 * ‖x‖) + 1 / (2 * π * ‖x‖ ^ 2) * R := by field_simp; ring
      rw [e]
      have : π / (2 * ‖x‖) ≤ π / ‖x‖ := div_le_div_of_nonneg_left hpi.le hn (by linarith)
      linarith

/-- Decay at the right end of the strip `−π ≤ Im w ≤ 0` (`0 ≤ a ≤ 1`). -/
lemma n77_p9_F_decay_right {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) (hxi : 0 < x.im) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) {w : ℂ}
    (hre : (1 + 2 * π) / x.im ≤ w.re) (h1 : -π ≤ w.im) (h2 : w.im ≤ 0) :
    ‖n54_s_F x (a / z9_b x) w‖ ≤ Real.exp ((30 * κ + 3) * π) * Real.exp (π / ‖x‖) *
      Real.exp (-(1 / (2 * π * ‖x‖ ^ 2) * w.re)) := by
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have hxrn : x.re ≤ ‖x‖ := re_le_norm x
  have hx1 : ‖x‖ ≤ 1 := by nlinarith
  have hR0 : 0 ≤ w.re := le_trans (by positivity) hre
  refine (n77_p9_F_le_right hx0 hκ hx hcone a hR0 h1 (by linarith)).trans ?_
  rw [mul_assoc (Real.exp ((30 * κ + 3) * π))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [← Real.exp_add, Real.exp_le_exp]
  set M := V210.Li2 (-cexp (-w))
  have hmem := n49_mem_ball_neg hR0
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hM := n46_norm_Li2_le hmem
  obtain ⟨hMr, hMi⟩ := n54_s_abs_re_im_le hM
  rw [abs_le] at hMr hMi
  set R := w.re
  set v := w.im
  have hπ2 : ((π : ℂ) ^ 2 / 6) = ((π ^ 2 / 6 : ℝ) : ℂ) := by push_cast; ring
  have e1 : (-(w ^ 2 / 2) - 2 * π * I * a * w + n49_G w).re =
      -(R ^ 2 - v ^ 2) + 2 * π * a * v - M.re - π ^ 2 / 6 := by
    rw [add_re, n54_s_Q_re, n49_G, hπ2]
    simp only [sub_re, neg_re, ofReal_re, div_re]
    simp [sq, M, R, v]; ring
  have e2 : (-(w ^ 2 / 2) - 2 * π * I * a * w + n49_G w).im =
      -(2 * R * v) - 2 * π * a * R - M.im := by
    rw [add_im, n54_s_Q_im, n49_G, hπ2]
    simp only [sub_im, neg_im, ofReal_im]
    simp [sq, M, R, v]; ring
  rw [e1, e2]
  have hN : x.im * (-(R ^ 2 - v ^ 2) + 2 * π * a * v - M.re - π ^ 2 / 6) -
      x.re * (-(2 * R * v) - 2 * π * a * R - M.im) ≤ -R + 2 * π ^ 2 * ‖x‖ := by
    have hv2 : v ^ 2 ≤ π ^ 2 := by nlinarith
    have k1 : x.im * v ^ 2 ≤ ‖x‖ * π ^ 2 := by
      calc x.im * v ^ 2 ≤ ‖x‖ * v ^ 2 := by gcongr
        _ ≤ _ := by gcongr
    have k2 : x.im * (2 * π * a * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxi.le
        (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2)
    have k3 : -(x.im * M.re) ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc -(x.im * M.re) ≤ x.im * (π ^ 2 / 6) := by nlinarith
        _ ≤ _ := by gcongr
    have k4 : x.re * (2 * R * v) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hxr.le (mul_nonpos_of_nonneg_of_nonpos (by positivity) h2)
    have k5 : x.re * (2 * π * a * R) ≤ 2 * π * R := by
      have : 2 * π * a * R ≤ 2 * π * R := by
        have := mul_le_mul_of_nonneg_right ha1 (by positivity : (0 : ℝ) ≤ 2 * π * R)
        nlinarith
      have h0 : 0 ≤ 2 * π * a * R := by positivity
      calc x.re * (2 * π * a * R) ≤ 1 * (2 * π * a * R) := by gcongr; linarith
        _ ≤ _ := by linarith
    have k6 : x.re * M.im ≤ ‖x‖ * (π ^ 2 / 6) := by
      calc x.re * M.im ≤ x.re * (π ^ 2 / 6) := by gcongr; linarith
        _ ≤ _ := by gcongr
    have k7 : (1 + 2 * π) * R ≤ x.im * R ^ 2 := by
      have := mul_le_mul_of_nonneg_left hre hxi.le
      rw [mul_div_cancel₀ _ hxi.ne'] at this
      nlinarith
    have k8 : 0 ≤ x.im * (π ^ 2 / 6) := by positivity
    nlinarith
  calc (x.im * (-(R ^ 2 - v ^ 2) + 2 * π * a * v - M.re - π ^ 2 / 6) -
        x.re * (-(2 * R * v) - 2 * π * a * R - M.im)) / (2 * π * ‖x‖ ^ 2)
      ≤ (-R + 2 * π ^ 2 * ‖x‖) / (2 * π * ‖x‖ ^ 2) := by gcongr
    _ = π / ‖x‖ + -(1 / (2 * π * ‖x‖ ^ 2) * R) := by field_simp; ring

/-- **The shift to the lower edge** and the Gaussian bound:
`|∫_ℝ F| ≤ e^{(30κ+3)π}·e^{Im x(5/6 − 2a)π²/(2π|x|²)}·2π|x|/√(Im x)`. -/
lemma n77_p9_shift {x : ℂ} {κ : ℝ} (hx0 : x ≠ 0) (hκ : 2 ≤ κ) (hx : 2 * κ * ‖x‖ ≤ 1)
    (hcone : ‖x‖ ≤ κ * x.re) (hxi : 0 < x.im) {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 1) :
    ‖∫ s : ℝ, n54_s_F x (a / z9_b x) s‖ ≤ Real.exp ((30 * κ + 3) * π) *
      Real.exp (x.im * ((5 / 6 - 2 * a) * π ^ 2) / (2 * π * ‖x‖ ^ 2)) *
      (2 * π * ‖x‖ / Real.sqrt x.im) := by
  have hpi := Real.pi_pos
  have hxr := re_pos_sector hx0 hκ hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hden : 0 < 2 * π * ‖x‖ ^ 2 := by positivity
  set F := n54_s_F x (a / z9_b x) with hF
  set E := Real.exp ((30 * κ + 3) * π)
  set A := Real.exp (x.im * ((5 / 6 - 2 * a) * π ^ 2) / (2 * π * ‖x‖ ^ 2))
  set β : ℝ := x.im / (4 * π * ‖x‖ ^ 2) with hβ
  have hβ0 : 0 < β := by positivity
  set p : ℕ → ℂ := fun _ ↦ -(π * I)
  have hp : ∀ i ≤ 0, -π - π * x.re / 2 < (p i).im := fun i _ ↦ by
    simp only [p, neg_im, mul_im, ofReal_re, ofReal_im, I_re, I_im]; nlinarith
  set X₀ : ℝ := (1 + 2 * π) / x.im + 2 / x.im
  obtain ⟨-, -, -, hpoly⟩ := integral_eq_polyline (f := F) (c := -π - π * x.re / 2)
    (by nlinarith) (fun w hw ↦ n77_p9_F_diff_low hxr _ (by nlinarith)) 0 p hp
    (C := E * Real.exp (π / ‖x‖)) (X₀ := X₀) (κ := 1 / (2 * π * ‖x‖ ^ 2)) (by positivity)
    (fun w hw hi ↦ by
      have hp0 : (p 0).im = -π := by simp [p]
      rw [hp0, uIcc_of_ge (by linarith)] at hi
      exact n77_p9_F_decay_left hx0 hκ hx hcone hxi ha0
        (by have : 0 < (1 + 2 * π) / x.im := by positivity
            linarith) hi.1 hi.2)
    (fun w hw hi ↦ by
      have hp0 : (p 0).im = -π := by simp [p]
      rw [hp0, uIcc_of_ge (by linarith)] at hi
      exact n77_p9_F_decay_right hx0 hκ hx hcone hxi (by linarith) ha1
        (by have : 0 < 2 / x.im := by positivity
            linarith) hi.1 hi.2)
  rw [hpoly, Finset.range_zero, Finset.sum_empty, add_zero]
  -- the Gaussian bound on each half line
  have hg : ∀ r : ℝ, ‖F ((r : ℂ) - π * I)‖ ≤ E * A * Real.exp (-β * r ^ 2) := by
    intro r
    refine (n77_p9_F_low hx0 hκ hx hcone hxi ha0 ha1 r).trans (le_of_eq ?_)
    have e : A * Real.exp (-β * r ^ 2) =
        Real.exp (x.im * (-(r ^ 2 / 2) + (5 / 6 - 2 * a) * π ^ 2) / (2 * π * ‖x‖ ^ 2)) := by
      simp only [A, β]; rw [← Real.exp_add]; congr 1; field_simp; ring
    rw [mul_assoc E A, e]
  have hint : IntegrableOn (fun r : ℝ ↦ E * A * Real.exp (-β * r ^ 2)) (Ioi 0) :=
    ((integrable_exp_neg_mul_sq hβ0).const_mul (E * A)).integrableOn
  have hI : ∫ r in Ioi (0 : ℝ), E * A * Real.exp (-β * r ^ 2) =
      E * A * (Real.sqrt (π / β) / 2) := by
    rw [integral_const_mul, integral_gaussian_Ioi]
  have h1 : ‖∫ r in Ioi (0 : ℝ), F (p 0 - r)‖ ≤ E * A * (Real.sqrt (π / β) / 2) := by
    rw [← hI]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun r ↦ ?_)
    have e : p 0 - (r : ℂ) = ((-r : ℝ) : ℂ) - π * I := by simp [p]; ring
    rw [e]
    refine (hg (-r)).trans (le_of_eq ?_)
    rw [neg_sq]
  have h2 : ‖∫ r in Ioi (0 : ℝ), F (p 0 + r)‖ ≤ E * A * (Real.sqrt (π / β) / 2) := by
    rw [← hI]
    refine norm_integral_le_of_norm_le hint (Eventually.of_forall fun r ↦ ?_)
    have e : p 0 + (r : ℂ) = (r : ℂ) - π * I := by simp [p]; ring
    rw [e]
    exact hg r
  have hsq : Real.sqrt (π / β) = 2 * π * ‖x‖ / Real.sqrt x.im := by
    have e : π / β = (2 * π * ‖x‖) ^ 2 / x.im := by simp only [β]; field_simp; ring
    rw [e, Real.sqrt_div' _ hxi.le, Real.sqrt_sq (by positivity)]
  calc ‖(∫ r in Ioi (0 : ℝ), F (p 0 - r)) + ∫ r in Ioi (0 : ℝ), F (p 0 + r)‖
      ≤ ‖∫ r in Ioi (0 : ℝ), F (p 0 - r)‖ + ‖∫ r in Ioi (0 : ℝ), F (p 0 + r)‖ := norm_add_le _ _
    _ ≤ E * A * (Real.sqrt (π / β) / 2) + E * A * (Real.sqrt (π / β) / 2) := add_le_add h1 h2
    _ = _ := by rw [hsq]; ring

/-- **v279 Theorem 313 (2)** (uniform exponential decay up to `z = 1`): for `0 ≤ ε_max < 90°`,
`κ = max(2, 1/cos ε_max)`, `½ ≤ a ≤ 1`, `0 < ε = arg x ≤ ε_max`, `0 < |x| ≤ min(¼, ½cos ε_max)`:
`|i·P·e^{−πia}·I(a/b)| ≤ C·(|x| sin ε)^{−1/2}·e^{−(2a − 11/12)π sin ε/(2|x|)}` with
`C = e^{π/12}·e^{(30κ+3)π}/√2`.

Scope: `K = i·P·e^{−πia}·I(a/b)` with `P = n33_P x`, `I = n29_FI δ x` for every line angle
`0 < δ < 90° − ε/2`; `x_max = min(¼, ½cos ε_max)` (the text: `½cos ε_max`); the constant is
explicit.
[formalises: v279 Theorem 313 (2)] -/
theorem n77_p9_thm313_2 {εm : ℝ} (hεm : εm < π / 2) {a : ℝ} (ha0 : 1 / 2 ≤ a) (ha1 : a ≤ 1)
    {x : ℂ} (hx0 : x ≠ 0) (harg0 : 0 < arg x) (harg : arg x ≤ εm)
    (hx : ‖x‖ ≤ min (1 / 4) (Real.cos εm / 2)) {δ : ℝ} (hδ : 0 < δ)
    (hδ' : δ < π / 2 - arg x / 2) :
    ‖I * n33_P x * cexp (-(π * I * a)) * n29_FI δ x (a / z9_b x)‖ ≤
      Real.exp (π / 12) * Real.exp ((30 * n77_p9_kap εm + 3) * π) / Real.sqrt 2 /
        Real.sqrt (‖x‖ * Real.sin (arg x)) *
        Real.exp (-((2 * a - 11 / 12) * π * Real.sin (arg x) / (2 * ‖x‖))) := by
  have hpi := Real.pi_pos
  set κ := n77_p9_kap εm
  have hκ : 2 ≤ κ := n77_p9_kap_ge εm
  obtain ⟨hx2, hcone⟩ := n77_p9_sector hεm (abs_le.2 ⟨by linarith, harg⟩) hx
  have hxr := re_pos_sector hx0 hκ hcone
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hsin : Real.sin (arg x) = x.im / ‖x‖ := Complex.sin_arg x
  have hsin0 : 0 < Real.sin (arg x) := Real.sin_pos_of_pos_of_lt_pi harg0 (by linarith)
  have hxi : 0 < x.im := by
    rw [hsin] at hsin0; exact (div_pos_iff_of_pos_right hn).1 hsin0
  have hxim : x.im = ‖x‖ * Real.sin (arg x) := by rw [hsin]; field_simp
  have hx14 : ‖x‖ ≤ 1 / 4 := hx.trans (min_le_left _ _)
  have hxin : x.im ≤ ‖x‖ := (le_abs_self _).trans (abs_im_le_norm x)
  have hb := n29_b_ne hxr
  have hbn : ‖z9_b x‖ ^ 2 = ‖x‖ := by rw [← norm_pow, n29_b_sq hxr]
  have hbn0 : 0 < ‖z9_b x‖ := norm_pos_iff.2 hb
  have hargb : |arg (z9_b x)| = arg x / 2 := by
    rw [n54_s_arg_b hx0, abs_of_pos (by linarith)]
  rw [n77_p9_line hxi hxr _ hδ (by rw [hargb]; exact hδ')]
  have hS := n77_p9_shift hx0 hκ hx2 hcone hxi ha0 ha1
  have hP : ‖n33_P x‖ = Real.exp (π * x.im / 3) *
      Real.exp (π * x.im / (24 * ‖x‖ ^ 2)) / (Real.sqrt 2 * ‖z9_b x‖) := by
    rw [n33_P, norm_div, norm_mul, norm_qOf, norm_qOf, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2)]
    congr 3
    · simp; ring
    · rw [one_div, Complex.inv_im, Complex.normSq_eq_norm_sq, norm_mul]
      simp
      field_simp
      ring
  have hea : ‖cexp (-(π * I * a))‖ = 1 := by
    rw [Complex.norm_exp]; simp
  have h2pb : ‖(1 : ℂ) / (2 * π * z9_b x)‖ = 1 / (2 * π * ‖z9_b x‖) := by
    rw [norm_div, norm_one, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg hpi.le]
  rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, hea, hP, h2pb, one_mul, mul_one]
  have hE13 : Real.exp (π * x.im / 3) ≤ Real.exp (π / 12) :=
    Real.exp_le_exp.2 (by nlinarith)
  set E := Real.exp ((30 * κ + 3) * π)
  have hsqx : Real.sqrt (‖x‖ * Real.sin (arg x)) = Real.sqrt x.im := by rw [hxim]
  rw [hsqx]
  have hsi : 0 < Real.sqrt x.im := Real.sqrt_pos.2 hxi
  calc Real.exp (π * x.im / 3) * Real.exp (π * x.im / (24 * ‖x‖ ^ 2)) /
        (Real.sqrt 2 * ‖z9_b x‖) * (1 / (2 * π * ‖z9_b x‖) *
          ‖∫ s : ℝ, n54_s_F x (a / z9_b x) s‖)
      ≤ Real.exp (π / 12) * Real.exp (π * x.im / (24 * ‖x‖ ^ 2)) /
        (Real.sqrt 2 * ‖z9_b x‖) * (1 / (2 * π * ‖z9_b x‖) *
          (E * Real.exp (x.im * ((5 / 6 - 2 * a) * π ^ 2) / (2 * π * ‖x‖ ^ 2)) *
            (2 * π * ‖x‖ / Real.sqrt x.im))) := by gcongr
    _ = Real.exp (π / 12) * E / Real.sqrt 2 / Real.sqrt x.im *
        (Real.exp (π * x.im / (24 * ‖x‖ ^ 2)) *
          Real.exp (x.im * ((5 / 6 - 2 * a) * π ^ 2) / (2 * π * ‖x‖ ^ 2))) := by
        have h2 : 0 < Real.sqrt 2 := by positivity
        rw [← hbn]
        field_simp
    _ = _ := by
        rw [← Real.exp_add (π * x.im / (24 * ‖x‖ ^ 2))]
        congr 2
        rw [hxim]
        field_simp
        ring

end MockTheta.N77
