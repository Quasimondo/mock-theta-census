module

public import MockTheta.N53P343
public import MockTheta.N53Base
public import MockTheta.N51GrowContour
public import MockTheta.N47F
public import MockTheta.N51GrowBound
import Mathlib.Tactic

/-!
# v252 Theorem 279, Step 2: global bounds for the integrand of `I(α/b)` at real `x`

Real `0 < x ≤ ¼`, `b = √x`, `t = −2πix`, `y = w/(2πb)`, `u = α/b` (`α` real), and
`G(w) = n51_gE x u w = e^{−πiy² + 2πuy}·Ψ(y)` the integrand of `I(u)` in the variable `w`
(`Ψ = n29_Psi x (n29_c x)` the continuation of `1/Φ_b`). With
`Q_α(w) = −w²/2 − 2πiαw`, `V_L = n53_Va α = Q_α + Li₂(−e^w)` and

  `V_R(w; α) = −w² − 2πiαw − Li₂(−e^{−w}) − π²/6`  (`n63_c_VR`)

(v252 Step 1, `Li₂ = Li2c`):

* `n63_c_quad`: `−πiy² + 2πuy = Q_α(w)/t`;
* `n63_c_left`: for `Re w ≤ 0`, `Im w ≥ −π`: `|G(w)| ≤ e^{5π}·2^N·|e^{V_L(w)/t}|`, `N = n29_N w ≥ 0`
  the number of factors of the functional equation (v16 Lemma F `N47.n47_lemmaF` at
  `w − 2πiN`, and `|1 + p^{2j+1}e^{w/x}| ≤ 2`);
* `n63_c_right`: for `Re w > 0`, `Im w ≤ π`, `Re w + Im w ≥ −π + c₀` (`c₀ > 0`):
  `|G(w)| ≤ e^{5π}·(1 − e^{−c₀})^{−N′}·|e^{V_R(w)/t}|`, `N′ = n29_N(−w) ≥ 0` (the inversion
  relation `N39.n39_inversion`, Lemma F at `−w − 2πiN′`, and each factor
  `|1 + p^{2j+1}e^{−w/x}| ≥ 1 − e^{−Re w/x}`, where `Re w ≥ c₀` as soon as `N′ ≥ 1`);
* `n63_c_N_le`: `n29_N w ≤ |w|/(2π) + 1`.
-/

@[expose] public section

open Complex Set Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N63

open MockTheta.V189 MockTheta.Z9 MockTheta.N29 MockTheta.N33 MockTheta.N34 MockTheta.N39
  MockTheta.N46 MockTheta.N47 MockTheta.N49 MockTheta.N51 MockTheta.N53 QSeries.Analytic

/-- `V_R(w; α) = −w² − 2πiαw − Li₂(−e^{−w}) − π²/6`. -/
def n63_c_VR (α : ℝ) (w : ℂ) : ℂ := -w ^ 2 - 2 * π * I * α * w - Li2c (-cexp (-w)) - π ^ 2 / 6

lemma n63_c_quad {x : ℝ} (hx : 0 < x) (α : ℝ) (w : ℂ) :
    -(π * I * (w / (2 * π * z9_b x)) ^ 2) + 2 * π * ((α : ℂ) / z9_b x) * (w / (2 * π * z9_b x)) =
      (-(w ^ 2 / 2) - 2 * π * I * α * w) / (-2 * π * I * x) := by
  have hb := n46_b_ne hx
  have hb2 : z9_b (x : ℂ) ^ 2 = x := n29_b_sq (by simpa using hx)
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  generalize z9_b (x : ℂ) = b at hb hb2 ⊢
  rw [← hb2]
  field_simp
  ring_nf
  rw [I_sq]
  ring

/-- `|e^{z/t}|` for purely imaginary `z/t`: `|e^{ic}| = 1`. -/
lemma n63_c_norm_exp_t24 {x : ℝ} : ‖cexp (-2 * π * I * x / 24)‖ = 1 := by
  rw [show -2 * π * I * (x : ℂ) / 24 = ((-(2 * π * x / 24)) : ℝ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

lemma n63_c_norm_exp_pi2 {x : ℝ} (hx : 0 < x) :
    ‖cexp (-(π ^ 2 / (6 * (-2 * π * I * x))))‖ = 1 := by
  have hx0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx.ne'
  have hpi : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  rw [show -(π ^ 2 / (6 * (-2 * π * I * (x : ℂ)))) = ((-(π / (12 * x))) : ℝ) * I by
    push_cast; field_simp; ring_nf; rw [I_sq]; ring, norm_exp_ofReal_mul_I]

/-- `n29_N w ≥ 0` for `Im w ≥ −π`. -/
lemma n63_c_N_nonneg {w : ℂ} (h : -π ≤ w.im) : 0 ≤ n29_N w := by
  have hpi := Real.pi_pos
  have hs := (n29_N_spec w).2
  by_contra hc
  have : (n29_N w : ℝ) ≤ -1 := by
    have : n29_N w ≤ -1 := by omega
    exact_mod_cast this
  nlinarith

/-- `n29_N w ≤ |w|/(2π) + 1`. -/
lemma n63_c_N_le (w : ℂ) : (n29_N w : ℝ) ≤ ‖w‖ / (2 * π) + 1 := by
  have hpi := Real.pi_pos
  have hs := (n29_N_spec w).1
  have him : w.im ≤ ‖w‖ := (le_abs_self _).trans (abs_im_le_norm w)
  rw [div_add_one (by positivity), le_div_iff₀ (by positivity)]
  nlinarith

/-- **The left bound**: `|G(w)| ≤ e^{5π}·2^N·|e^{V_L(w)/t}|` on `Re w ≤ 0`, `Im w ≥ −π`. -/
theorem n63_c_left {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (α : ℝ) {w : ℂ} (hre : w.re ≤ 0)
    (him : -π ≤ w.im) :
    ‖n51_gE x ((α : ℂ) / z9_b x) w‖ ≤
      Real.exp (5 * π) * 2 ^ (n29_N w).toNat * ‖cexp (n53_Va α w / (-2 * π * I * x))‖ := by
  have hc : n29_c (x : ℂ) = 1 / 2 := n51_g_c_half hx (by linarith)
  have hN0 := n63_c_N_nonneg him
  set N := n29_N w with hN
  set v := w - 2 * π * I * N with hv
  have hvre : v.re = w.re := by simp [v]
  have hvim : |v.im| ≤ π := n53_p343_im_shift w
  have hev : cexp v = cexp w := n53_p343_exp_shift w N
  have hF := n47_lemmaF hx hx4 (hvre ▸ hre) hvim
  rw [hev] at hF
  have hdisc : ‖-cexp w‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 hre
  rw [← n49_Li2c_eq_Li2_disc hdisc] at hF
  have hF5 : ‖fadInt x v (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)‖ ≤ 5 * π := by
    refine hF.trans ?_
    have : Real.exp (v.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hvre]; linarith)
    nlinarith [Real.pi_pos]
  -- the factors
  have hP : ‖n29_P x w N‖ ≤ 2 ^ N.toNat := by
    unfold n29_P
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hN0 h), norm_prod]
    calc ∏ j ∈ Finset.range N.toNat, ‖n29_f x w j‖ ≤ ∏ _j ∈ Finset.range N.toNat, (2 : ℝ) :=
          Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun j _ ↦ by
            have h1 := n53_p343_f_norm x w j
            have h2 : Real.exp (w.re / x) ≤ 1 :=
              Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg hre hx.le)
            calc ‖n29_f x w j‖ = ‖(n29_f x w j - 1) + 1‖ := by ring_nf
              _ ≤ ‖n29_f x w j - 1‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
              _ ≤ 2 := by rw [h1, norm_one]; linarith
      _ = 2 ^ N.toNat := by simp
  -- the exponential
  have hE : ‖cexp (-fadInt x v (1 / 2))‖ ≤
      ‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ * Real.exp (5 * π) := by
    have e : -fadInt x v (1 / 2) = Li2c (-cexp w) / (-2 * π * I * x) +
        -(fadInt x v (1 / 2) + Li2c (-cexp w) / (-2 * π * I * x)) := by ring
    rw [e, Complex.exp_add, norm_mul]
    gcongr
    rw [Complex.norm_exp]
    exact Real.exp_le_exp.2 ((re_le_norm _).trans (by rw [norm_neg]; exact hF5))
  unfold n51_gE
  rw [hc, n53_p343_Psi_eq hx w, n63_c_quad hx α w, ← hN, norm_mul, norm_mul]
  have e2 : n53_Va α w / (-2 * π * I * x) = (-(w ^ 2 / 2) - 2 * π * I * α * w) / (-2 * π * I * x) +
      Li2c (-cexp w) / (-2 * π * I * x) := by
    rw [n53_Va]; ring
  rw [e2, Complex.exp_add, norm_mul]
  have := norm_nonneg (cexp ((-(w ^ 2 / 2) - 2 * π * I * α * w) / (-2 * π * I * x)))
  have := norm_nonneg (cexp (Li2c (-cexp w) / (-2 * π * I * x)))
  calc ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * α * w) / (-2 * π * I * x))‖ *
        (‖cexp (-fadInt x v (1 / 2))‖ * ‖n29_P x w N‖) ≤
      ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * α * w) / (-2 * π * I * x))‖ *
        ((‖cexp (Li2c (-cexp w) / (-2 * π * I * x))‖ * Real.exp (5 * π)) * 2 ^ N.toNat) := by
        gcongr
    _ = _ := by ring

/-- **The right bound**: `|G(w)| ≤ e^{5π}·(1 − e^{−c₀})^{−N′}·|e^{V_R(w)/t}|` on `Re w > 0`,
`Im w ≤ π`, `Re w + Im w ≥ −π + c₀`. -/
theorem n63_c_right {x : ℝ} (hx : 0 < x) (hx4 : x ≤ 1 / 4) (α : ℝ) {c₀ : ℝ} (hc₀ : 0 < c₀)
    {w : ℂ} (hre : 0 < w.re) (him : w.im ≤ π) (hs : -π + c₀ ≤ w.re + w.im) :
    ‖n51_gE x ((α : ℂ) / z9_b x) w‖ ≤
      Real.exp (5 * π) * ((1 - Real.exp (-c₀)) ^ (n29_N (-w)).toNat)⁻¹ *
        ‖cexp (n63_c_VR α w / (-2 * π * I * x))‖ := by
  have hpi := Real.pi_pos
  have hc : n29_c (x : ℂ) = 1 / 2 := n51_g_c_half hx (by linarith)
  have hκ0 : 0 < 1 - Real.exp (-c₀) := by
    have : Real.exp (-c₀) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hN0 : 0 ≤ n29_N (-w) := n63_c_N_nonneg (by simp; linarith)
  set N := n29_N (-w) with hN
  set v := -w - 2 * π * I * N with hv
  have hvre : v.re = -w.re := by simp [v]
  have hvim : |v.im| ≤ π := n53_p343_im_shift (-w)
  have hev : cexp v = cexp (-w) := n53_p343_exp_shift (-w) N
  have hF := n47_lemmaF hx hx4 (by rw [hvre]; linarith) hvim
  rw [hev] at hF
  have hdisc : ‖-cexp (-w)‖ ≤ 1 := by
    rw [norm_neg, Complex.norm_exp]; exact Real.exp_le_one_iff.2 (by simp; linarith)
  rw [← n49_Li2c_eq_Li2_disc hdisc] at hF
  have hF5 : ‖fadInt x v (1 / 2) + Li2c (-cexp (-w)) / (-2 * π * I * x)‖ ≤ 5 * π := by
    refine hF.trans ?_
    have : Real.exp (v.re / 2) ≤ 1 := Real.exp_le_one_iff.2 (by rw [hvre]; linarith)
    nlinarith [Real.pi_pos]
  -- the factors, from below
  have hNre : 1 ≤ N → c₀ ≤ w.re := by
    intro h1
    have hsp := (n29_N_spec (-w)).1
    have : (1 : ℝ) ≤ N := by exact_mod_cast h1
    simp only [neg_im] at hsp
    nlinarith
  have hP : (1 - Real.exp (-c₀)) ^ N.toNat ≤ ‖n29_P x (-w) N‖ := by
    unfold n29_P
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hN0 h), norm_prod]
    rcases Nat.eq_zero_or_pos N.toNat with h0 | h0
    · rw [h0]; simp
    have hN1 : 1 ≤ N := by omega
    have hcw := hNre hN1
    calc (1 - Real.exp (-c₀)) ^ N.toNat = ∏ _j ∈ Finset.range N.toNat, (1 - Real.exp (-c₀)) := by
          simp
      _ ≤ ∏ j ∈ Finset.range N.toNat, ‖n29_f x (-w) j‖ :=
          Finset.prod_le_prod₀ (fun _ _ ↦ hκ0.le) fun j _ ↦ by
            have h1 := n53_p343_f_norm x (-w) j
            have h2 : Real.exp ((-w).re / x) ≤ Real.exp (-c₀) := by
              refine Real.exp_le_exp.2 ?_
              rw [neg_re, neg_div, neg_le_neg_iff, le_div_iff₀ hx]
              nlinarith
            have h3 : ‖(1 : ℂ)‖ ≤ ‖n29_f x (-w) j‖ + ‖n29_f x (-w) j - 1‖ := by
              calc ‖(1 : ℂ)‖ = ‖n29_f x (-w) j - (n29_f x (-w) j - 1)‖ := by ring_nf
                _ ≤ _ := norm_sub_le _ _
            rw [norm_one, h1] at h3
            linarith
  have hPpos : 0 < ‖n29_P x (-w) N‖ := lt_of_lt_of_le (by positivity) hP
  -- the exponential, from below
  have hE : ‖cexp (Li2c (-cexp (-w)) / (-2 * π * I * x))‖ * Real.exp (-(5 * π)) ≤
      ‖cexp (-fadInt x v (1 / 2))‖ := by
    have e : -fadInt x v (1 / 2) = Li2c (-cexp (-w)) / (-2 * π * I * x) +
        -(fadInt x v (1 / 2) + Li2c (-cexp (-w)) / (-2 * π * I * x)) := by ring
    rw [e, Complex.exp_add, norm_mul]
    gcongr
    rw [Complex.norm_exp]
    refine Real.exp_le_exp.2 ?_
    have h1 := abs_re_le_norm (-(fadInt x v (1 / 2) + Li2c (-cexp (-w)) / (-2 * π * I * x)))
    rw [norm_neg] at h1
    have h2 := neg_abs_le (-(fadInt x v (1 / 2) + Li2c (-cexp (-w)) / (-2 * π * I * x))).re
    linarith
  -- inversion
  set y := w / (2 * π * z9_b (x : ℂ)) with hy
  have hyn : -w / (2 * π * z9_b (x : ℂ)) = -y := by rw [hy, neg_div]
  have hb := n29_b_real hx
  have hyre : y.re ≠ 0 := by
    rw [hy, hb]
    have hs : 0 < Real.sqrt x := Real.sqrt_pos.2 hx
    rw [show (2 * (π : ℂ) * (Real.sqrt x : ℂ)) = ((2 * π * Real.sqrt x : ℝ) : ℂ) by
      push_cast; ring, Complex.div_ofReal_re]
    exact (div_pos hre (by positivity)).ne'
  have hg : n29_good x y := n46_good hx (Or.inl hyre)
  have hg' : n29_good x (-y) := n46_good hx (Or.inl (by simpa using hyre))
  have hslit : ((x : ℝ) : ℂ) ∈ slitPlane := by
    rw [mem_slitPlane_iff]; left; simpa using hx
  have hinv := n39_inversion hslit hg hg'
  have he : ∀ z, n34_e_iPhi (x : ℂ) z = n29_Psi (x : ℂ) (1 / 2) z := by
    intro z; simp [n34_e_iPhi, hc]
  rw [he, he, n39_K0] at hinv
  have hPsi : n29_Psi (x : ℂ) (1 / 2) y = (n29_Psi (x : ℂ) (1 / 2) (-y) *
      (cexp (π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12) * cexp (π * I * y ^ 2)))⁻¹ :=
    eq_inv_of_mul_eq_one_left (by rw [← mul_assoc]; exact hinv)
  have hc2 := n53_p343_inv_const hx w
  rw [← hy] at hc2
  have hK : (cexp (π * I * ((x : ℂ) + (x : ℂ)⁻¹) / 12) * cexp (π * I * y ^ 2))⁻¹ =
      cexp (-2 * π * I * x / 24 - π ^ 2 / (6 * (-2 * π * I * x)) -
        w ^ 2 / (2 * (-2 * π * I * x))) := by
    rw [← Complex.exp_add, ← Complex.exp_neg]
    congr 1
    linear_combination hc2
  have hPm : n29_Psi (x : ℂ) (1 / 2) (-y) = cexp (-fadInt x v (1 / 2)) * n29_P x (-w) N := by
    rw [← hyn, n53_p343_Psi_eq hx (-w)]
  unfold n51_gE
  rw [hc, ← hy, hPsi, mul_inv, hK, hPm, n63_c_quad hx α w]
  -- assemble the moduli
  set T := -2 * π * I * (x : ℂ)
  have eR : n63_c_VR α w / T = (-(w ^ 2 / 2) - 2 * π * I * α * w) / T +
      (-(π ^ 2 / (6 * T)) - w ^ 2 / (2 * T)) - Li2c (-cexp (-w)) / T := by
    rw [n63_c_VR]; field_simp; ring
  have eK : cexp (T / 24 - π ^ 2 / (6 * T) - w ^ 2 / (2 * T)) =
      cexp (T / 24) * cexp (-(π ^ 2 / (6 * T)) - w ^ 2 / (2 * T)) := by
    rw [← Complex.exp_add]; congr 1; ring
  have hn24 : ‖cexp (T / 24)‖ = 1 := n63_c_norm_exp_t24
  have hR : ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * α * w) / T)‖ *
      ‖cexp (-(π ^ 2 / (6 * T)) - w ^ 2 / (2 * T))‖ =
      ‖cexp (n63_c_VR α w / T)‖ * ‖cexp (Li2c (-cexp (-w)) / T)‖ := by
    rw [← norm_mul, ← norm_mul, ← Complex.exp_add, ← Complex.exp_add, eR]
    congr 2; ring
  rw [eK, norm_mul, norm_mul, norm_mul, norm_inv, norm_mul, hn24, one_mul]
  have hEp : 0 < ‖cexp (Li2c (-cexp (-w)) / T)‖ := by rw [norm_pos_iff]; exact Complex.exp_ne_zero _
  have hExp : 0 < ‖cexp (-fadInt x v (1 / 2))‖ := by rw [norm_pos_iff]; exact Complex.exp_ne_zero _
  rw [show ‖cexp ((-(w ^ 2 / 2) - 2 * π * I * α * w) / T)‖ *
      ((‖cexp (-fadInt x v (1 / 2))‖ * ‖n29_P x (-w) N‖)⁻¹ *
        ‖cexp (-(π ^ 2 / (6 * T)) - w ^ 2 / (2 * T))‖) =
      (‖cexp ((-(w ^ 2 / 2) - 2 * π * I * α * w) / T)‖ *
        ‖cexp (-(π ^ 2 / (6 * T)) - w ^ 2 / (2 * T))‖) /
        (‖cexp (-fadInt x v (1 / 2))‖ * ‖n29_P x (-w) N‖) by field_simp, hR,
    div_le_iff₀ (mul_pos hExp hPpos)]
  have h5 := Real.exp_pos (5 * π)
  have h55 : Real.exp (5 * π) * Real.exp (-(5 * π)) = 1 := by
    rw [← Real.exp_add]; simp
  have hκN : 0 < (1 - Real.exp (-c₀)) ^ N.toNat := by positivity
  set A := ‖cexp (n63_c_VR α w / T)‖
  set B := ‖cexp (Li2c (-cexp (-w)) / T)‖
  have hA := norm_nonneg (cexp (n63_c_VR α w / T))
  calc A * B = Real.exp (5 * π) * ((1 - Real.exp (-c₀)) ^ N.toNat)⁻¹ * A *
        ((B * Real.exp (-(5 * π))) * (1 - Real.exp (-c₀)) ^ N.toNat) := by
        field_simp; rw [mul_assoc, ← Real.exp_add]; simp
    _ ≤ Real.exp (5 * π) * ((1 - Real.exp (-c₀)) ^ N.toNat)⁻¹ * A *
        (‖cexp (-fadInt x v (1 / 2))‖ * ‖n29_P x (-w) N‖) := by
        gcongr

end MockTheta.N63
