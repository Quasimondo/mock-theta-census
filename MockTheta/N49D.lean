module

public import MockTheta.N29Psi
import Mathlib.Tactic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# v16 Lemma D: the continuation of `1/Φ_b` outside the strip

Notation of v16 §1 and §3: `x = b²` with `0 < |x| ≤ ¼`, `|arg x| ≤ 60°`, `β = arg x/2`,
`t = −2πix`, contour angle `δ = 10°`, `α = β − δ`; the left half of the contour is
`w = −ρe^{iα}`, `ρ ≥ 0`. `Λ(w) = fadInt x w (1/2)` in the strip; outside it `1/Φ_b(y)` is
`N29.n29_Psi x (1/2) y = e^{−Λ(w − 2πiN)}·P_N(w)` at `w = 2πby`, `N = n29_N w` the integer
nearest to `Im w/(2π)`, `P_N = n29_P x w N` the product of the factors `1 + p^{±(2j+1)}w′`.
So Lemma D's `E` is given by `P_N(w) = e^{−E}`.

* `n49_D_P_sub_one_le`: `|P_N(w) − 1| ≤ 10e^{10}·e^{−π/(40|x|)}`;
* `n49_D_N_eq_zero`: `N = 0` (so `P_N = 1`, `E = 0`) when `ρ|sin α| < π`;
* `n49_D_lemmaD`: Lemma D.
-/

@[expose] public section

open Complex QSeries.Analytic
open scoped Real

noncomputable section

namespace MockTheta.N49

open MockTheta.N29 MockTheta.Z9

/-- The real part of the exponent of the factor `f_j` at `w = −ρe^{iα}`, `x = |x|e^{iφ}`. -/
lemma n49_D_re {x : ℂ} (hx0 : x ≠ 0) (ρ α : ℝ) (j : ℤ) :
    ((-(ρ : ℂ) * cexp (α * I) - 2 * π * I * (j : ℂ) - π * I) / x).re =
      (-ρ * (Real.cos α * Real.cos (arg x) + Real.sin α * Real.sin (arg x)) -
        (2 * j + 1) * π * Real.sin (arg x)) / ‖x‖ := by
  set φ := arg x
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hx : x = (‖x‖ : ℂ) * cexp (φ * I) := (Complex.norm_mul_exp_arg_mul_I x).symm
  have e : (-(ρ : ℂ) * cexp (α * I) - 2 * π * I * (j : ℂ) - π * I) / x =
      ((-(ρ : ℂ) * cexp (α * I) - (((2 * j + 1) * π : ℝ) : ℂ) * I) * cexp (((-φ : ℝ) : ℂ) * I)) /
        (‖x‖ : ℂ) := by
    conv_lhs => rw [hx]
    have h1 := Complex.exp_ne_zero (φ * I)
    have h2 : (‖x‖ : ℂ) ≠ 0 := ofReal_ne_zero.2 hn.ne'
    rw [show ((-φ : ℝ) : ℂ) * I = -(φ * I) by push_cast; ring, Complex.exp_neg (φ * I)]
    push_cast
    field_simp
    ring
  rw [e, Complex.div_ofReal_re, Complex.exp_mul_I, Complex.exp_mul_I, ← ofReal_cos, ← ofReal_sin,
    ← ofReal_cos, ← ofReal_sin]
  congr 1
  simp only [mul_re, sub_re, neg_re, ofReal_re, ofReal_im, add_re, add_im, mul_im, I_re, I_im,
    sub_im, neg_im, Real.cos_neg, Real.sin_neg]
  ring

/-- The key inequality: for `|φ| ≤ 60°`, `α = φ/2 − 10°` and `π|m| ≤ ρ|sin α|`,
`−ρ·cos(α − φ) − mπ·sin φ ≤ −ρ/20` (the text's bracket is `≥ 0.383`; `1/20` suffices). -/
lemma n49_D_key {φ ρ : ℝ} (hφ : |φ| ≤ π / 3) (hρ : 0 ≤ ρ) {m : ℝ}
    (hm : π * |m| ≤ ρ * |Real.sin (φ / 2 - π / 18)|) :
    -ρ * (Real.cos (φ / 2 - π / 18) * Real.cos φ + Real.sin (φ / 2 - π / 18) * Real.sin φ) -
      m * π * Real.sin φ ≤ -(ρ / 20) := by
  have hpi := Real.pi_pos
  have hpi4 := Real.pi_lt_d4
  have hc : Real.cos (φ / 2 - π / 18) * Real.cos φ + Real.sin (φ / 2 - π / 18) * Real.sin φ =
      Real.cos (φ / 2 + π / 18) := by
    rw [← Real.cos_sub, show φ / 2 - π / 18 - φ = -(φ / 2 + π / 18) by ring, Real.cos_neg]
  rw [hc]
  have hcos := Real.one_sub_sq_div_two_le_cos (x := φ / 2 + π / 18)
  have hsin := Real.abs_sin_le_abs (x := φ / 2 - π / 18)
  have hs1 := Real.abs_sin_le_one φ
  have hφ' := abs_le.1 hφ
  have hg : (φ / 2 + π / 18) ^ 2 ≤ (2 * π / 9) ^ 2 := by
    exact sq_le_sq' (by linarith [hφ'.1]) (by linarith [hφ'.2])
  have ha : |φ / 2 - π / 18| ≤ 2 * π / 9 := by rw [abs_le]; constructor <;> linarith
  have h1 : -(m * π * Real.sin φ) ≤ ρ * (2 * π / 9) := by
    have : |m * π * Real.sin φ| ≤ π * |m| := by
      rw [abs_mul, abs_mul, abs_of_pos hpi]
      nlinarith [mul_le_mul_of_nonneg_left hs1 (mul_nonneg (abs_nonneg m) hpi.le)]
    have h2 : ρ * |Real.sin (φ / 2 - π / 18)| ≤ ρ * (2 * π / 9) :=
      mul_le_mul_of_nonneg_left (hsin.trans ha) hρ
    linarith [neg_abs_le (m * π * Real.sin φ)]
  have h3 : ρ * (1 - (2 * π / 9) ^ 2 / 2) ≤ ρ * Real.cos (φ / 2 + π / 18) :=
    mul_le_mul_of_nonneg_left (by linarith) hρ
  have h4 : (1 : ℝ) / 20 + 2 * π / 9 ≤ 1 - (2 * π / 9) ^ 2 / 2 := by nlinarith
  nlinarith

/-- The contour point `w = −ρe^{iα}`, `α = arg x/2 − 10°`. -/
lemma n49_D_w_im (x : ℂ) (ρ : ℝ) :
    (-(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I)).im =
      -(ρ * Real.sin (arg x / 2 - π / 18)) := by
  rw [neg_mul, neg_im, im_ofReal_mul, Complex.exp_ofReal_mul_I_im]

/-- Each factor `1 + r` of `P_N` has `|r| ≤ e^{−ρ/(20|x|)}`. -/
lemma n49_D_norm_exp {x : ℂ} (hx0 : x ≠ 0) (harg : |arg x| ≤ π / 3) {ρ : ℝ} (hρ : 0 ≤ ρ)
    {j : ℤ} (hj : π * |2 * (j : ℝ) + 1| ≤
      |(-(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I)).im|) :
    ‖cexp ((-(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I) - 2 * π * I * (j : ℂ) - π * I) /
      x)‖ ≤ Real.exp (-(ρ / (20 * ‖x‖))) := by
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  rw [Complex.norm_exp, n49_D_re hx0, Real.exp_le_exp, div_le_iff₀ hn]
  rw [n49_D_w_im, abs_neg, abs_mul, abs_of_nonneg hρ] at hj
  have h := n49_D_key harg hρ hj
  have : -(ρ / (20 * ‖x‖)) * ‖x‖ = -(ρ / 20) := by field_simp
  rw [this]
  linarith

/-- `‖∏(1 + a_k) − 1‖ ≤ (1 + ε)^n − 1` if every `‖a_k‖ ≤ ε`. -/
lemma n49_D_prod_sub_one (a : ℕ → ℂ) {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ)
    (ha : ∀ k < n, ‖a k‖ ≤ ε) : ‖∏ k ∈ Finset.range n, (1 + a k) - 1‖ ≤ (1 + ε) ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ]
    set A := ∏ k ∈ Finset.range n, (1 + a k)
    have h1 := ih fun k hk ↦ ha k (by omega)
    have h2 := ha n (by omega)
    have e : A * (1 + a n) - 1 = (A - 1) * (1 + a n) + a n := by ring
    have h3 : ‖1 + a n‖ ≤ 1 + ε := (norm_add_le _ _).trans (by rw [norm_one]; linarith)
    have hp : 1 ≤ (1 + ε) ^ n := one_le_pow₀ (by linarith)
    rw [e, pow_succ]
    calc ‖(A - 1) * (1 + a n) + a n‖ ≤ ‖A - 1‖ * ‖1 + a n‖ + ‖a n‖ := by
          refine (norm_add_le _ _).trans ?_; rw [norm_mul]
      _ ≤ ((1 + ε) ^ n - 1) * (1 + ε) + ε := by
          gcongr
      _ = (1 + ε) ^ n * (1 + ε) - 1 := by ring

/-- `(1 + ε)^n − 1 ≤ nε·e^{nε}`. -/
lemma n49_D_pow_sub_one {ε : ℝ} (hε : 0 ≤ ε) (n : ℕ) :
    (1 + ε) ^ n - 1 ≤ n * ε * Real.exp (n * ε) := by
  have h1 : (1 + ε) ^ n ≤ Real.exp (n * ε) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (by linarith [Real.add_one_le_exp ε]) n
  have h2 := Real.add_one_le_exp (-(n * ε))
  rw [Real.exp_neg] at h2
  have h3 := Real.exp_pos (n * ε)
  have h4 := mul_le_mul_of_nonneg_right h2 h3.le
  rw [inv_mul_cancel₀ h3.ne'] at h4
  nlinarith

/-- `‖(1 + r)⁻¹ − 1‖ ≤ 3‖r‖` for `‖r‖ ≤ 2/3`. -/
lemma n49_D_inv_sub_one {r : ℂ} (hr : ‖r‖ ≤ 2 / 3) : ‖(1 + r)⁻¹ - 1‖ ≤ 3 * ‖r‖ := by
  have h1 : 1 / 3 ≤ ‖1 + r‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-r)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have h0 : (1 + r) ≠ 0 := by
    intro h; rw [h, norm_zero] at h1; linarith
  rw [show (1 + r)⁻¹ - 1 = -r / (1 + r) by field_simp; ring, norm_div, norm_neg,
    div_le_iff₀ (by linarith)]
  nlinarith [norm_nonneg r]

/-- Absorbing `ρ`: `3ρ/π·e^{−ρ/(20r)} ≤ 10e^{−π/(40r)}` for `ρ ≥ π`, `0 < r ≤ ¼`. -/
lemma n49_D_rho_bound {ρ r : ℝ} (hr : 0 < r) (hr4 : r ≤ 1 / 4) (hπρ : π ≤ ρ) :
    3 * ρ / π * Real.exp (-(ρ / (20 * r))) ≤ 10 * Real.exp (-(π / 40) / r) := by
  have hpi := Real.pi_pos
  have hpi3 := Real.pi_gt_three
  have hρ : 0 < ρ := by linarith
  have e : Real.exp (-(ρ / (20 * r))) =
      Real.exp (-(ρ / (40 * r))) * Real.exp (-(ρ / (40 * r))) := by
    rw [← Real.exp_add]; congr 1; field_simp; ring
  have h1 : Real.exp (-(ρ / (40 * r))) ≤ Real.exp (-(ρ / 10)) := by
    rw [Real.exp_le_exp, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  have h2 : Real.exp (-(ρ / (40 * r))) ≤ Real.exp (-(π / 40) / r) := by
    rw [Real.exp_le_exp, neg_div, neg_le_neg_iff, div_div, mul_comm 40 r, ← div_div,
      ← div_div ρ]
    gcongr
  have h3 : ρ * Real.exp (-(ρ / 10)) ≤ 10 := by
    have := Real.add_one_le_exp (ρ / 10)
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    linarith
  rw [e, ← mul_assoc]
  have h4 : 3 * ρ / π * Real.exp (-(ρ / (40 * r))) ≤ 10 := by
    calc 3 * ρ / π * Real.exp (-(ρ / (40 * r))) ≤ 3 * ρ / π * Real.exp (-(ρ / 10)) := by gcongr
      _ = 3 / π * (ρ * Real.exp (-(ρ / 10))) := by ring
      _ ≤ 3 / π * 10 := by gcongr
      _ ≤ 10 := by rw [div_mul_eq_mul_div, div_le_iff₀ hpi]; nlinarith
  exact mul_le_mul h4 h2 (Real.exp_pos _).le (by norm_num)

/-- **Lemma D**, main estimate: on the left half `w = −ρe^{iα}` of the contour, with
`N = n29_N w`, the product `P_N(w)` in `1/Φ_b = e^{−Λ(w − 2πiN)}·P_N(w)` satisfies
`|P_N(w) − 1| ≤ 10e^{10}·e^{−π/(40|x|)}`. -/
theorem n49_D_P_sub_one_le {x : ℂ} (hx0 : x ≠ 0) (hx : ‖x‖ ≤ 1 / 4) (harg : |arg x| ≤ π / 3)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    let w := -(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I)
    ‖n29_P x w (n29_N w) - 1‖ ≤ 10 * Real.exp 10 * Real.exp (-(π / 40) / ‖x‖) := by
  intro w
  have hpi := Real.pi_pos
  have hr : 0 < ‖x‖ := norm_pos_iff.2 hx0
  have hspec := n29_N_spec w
  set N := n29_N w with hNdef
  set q := Real.exp (-(ρ / (20 * ‖x‖))) with hqdef
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  have hE0 : 0 < Real.exp (-(π / 40) / ‖x‖) := Real.exp_pos _
  rcases eq_or_ne N 0 with h0 | h0
  · rw [h0, show n29_P x w 0 = 1 by simp [n29_P], sub_self, norm_zero]; positivity
  set n := N.natAbs with hndef
  have hn1 : 1 ≤ n := Int.natAbs_pos.2 h0
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hnN : (n : ℝ) = |(N : ℝ)| := by rw [hndef, Nat.cast_natAbs, Int.cast_abs]
  have hwim : π * (2 * n - 1) ≤ |w.im| := by
    rw [hnN]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · have : (N : ℝ) < 0 := by exact_mod_cast hneg
      rw [abs_of_neg this]
      linarith [neg_le_abs w.im, hspec.2]
    · have : (0 : ℝ) < N := by exact_mod_cast hpos
      rw [abs_of_pos this]
      linarith [le_abs_self w.im, hspec.1]
  have hwim1 : |w.im| ≤ ρ := by
    simp only [w]
    rw [n49_D_w_im, abs_neg, abs_mul, abs_of_nonneg hρ]
    exact mul_le_of_le_one_right hρ (Real.abs_sin_le_one _)
  have hπρ : π * n ≤ ρ := by nlinarith
  have hfac : ∀ j : ℤ, |2 * (j : ℝ) + 1| ≤ 2 * n - 1 →
      ‖cexp ((w - 2 * π * I * (j : ℂ) - π * I) / x)‖ ≤ q := fun j hj ↦
    n49_D_norm_exp hx0 harg hρ ((mul_le_mul_of_nonneg_left hj hpi.le).trans hwim)
  have hq : q ≤ 2 / 3 := by
    have hs : 1 / 2 ≤ ρ / (20 * ‖x‖) := by
      rw [le_div_iff₀ (by positivity)]; nlinarith [Real.pi_gt_three]
    have := Real.add_one_le_exp (ρ / (20 * ‖x‖))
    rw [hqdef, Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
    linarith
  obtain ⟨a, ha, hPa⟩ : ∃ a : ℕ → ℂ, (∀ k < n, ‖a k‖ ≤ 3 * q) ∧
      n29_P x w N = ∏ k ∈ Finset.range n, (1 + a k) := by
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · refine ⟨fun k ↦ (n29_f x w (-1 - k))⁻¹ - 1, fun k hk ↦ ?_, ?_⟩
      · have hr := hfac (-1 - k) (by
          have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
          push_cast
          rw [show 2 * (-1 - (k : ℝ)) + 1 = -(2 * k + 1) by ring, abs_neg,
            abs_of_nonneg (by positivity)]
          linarith)
        refine (n49_D_inv_sub_one (hr.trans hq)).trans ?_
        linarith
      · rw [n29_P, ite_eq_right (by omega : ¬ (0 : ℤ) ≤ N), ← Finset.prod_inv_distrib,
          show (-N).toNat = n by omega]
        simp
    · refine ⟨fun k ↦ cexp ((w - 2 * π * I * ((k : ℤ) : ℂ) - π * I) / x), fun k hk ↦ ?_, ?_⟩
      · refine (hfac _ ?_).trans (by linarith)
        have hk' : (k : ℝ) + 1 ≤ n := by exact_mod_cast hk
        push_cast
        rw [abs_of_nonneg (by positivity)]
        linarith
      · rw [n29_P, ite_eq_left (by omega : (0 : ℤ) ≤ N), show N.toNat = n by omega]
        rfl
  have hy0 : 0 ≤ (n : ℝ) * (3 * q) := by positivity
  have hy : (n : ℝ) * (3 * q) ≤ 10 * Real.exp (-(π / 40) / ‖x‖) := by
    refine le_trans ?_ (n49_D_rho_bound (ρ := ρ) hr hx (by nlinarith))
    have : (n : ℝ) ≤ ρ / π := by rw [le_div_iff₀ hpi]; linarith
    calc (n : ℝ) * (3 * q) ≤ ρ / π * (3 * q) := by gcongr
      _ = 3 * ρ / π * q := by ring
  have hE1 : Real.exp (-(π / 40) / ‖x‖) ≤ 1 :=
    Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hr.le)
  rw [hPa]
  calc ‖∏ k ∈ Finset.range n, (1 + a k) - 1‖ ≤ (1 + 3 * q) ^ n - 1 :=
        n49_D_prod_sub_one a (by positivity) n ha
    _ ≤ n * (3 * q) * Real.exp (n * (3 * q)) := n49_D_pow_sub_one (by positivity) n
    _ ≤ 10 * Real.exp (-(π / 40) / ‖x‖) * Real.exp 10 := by
        gcongr
        linarith
    _ = 10 * Real.exp 10 * Real.exp (-(π / 40) / ‖x‖) := by ring

/-- `N = 0` when `ρ|sin α| < π`, i.e. when `w` lies in the open strip `|Im w| < π`. -/
lemma n49_D_N_eq_zero (x : ℂ) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (h : ρ * |Real.sin (arg x / 2 - π / 18)| < π) :
    n29_N (-(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I)) = 0 := by
  have hpi := Real.pi_pos
  set w := -(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I)
  have hw : |w.im| < π := by
    simp only [w]; rwa [n49_D_w_im, abs_neg, abs_mul, abs_of_nonneg hρ]
  rw [abs_lt] at hw
  have e : w.im / (2 * π) + 1 / 2 = (w.im + π) / (2 * π) := by field_simp
  rw [n29_N, Int.floor_eq_zero_iff, e]
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_lt_one (by positivity)]; linarith

lemma n49_D_re_pos {x : ℂ} (hx0 : x ≠ 0) (h : |arg x| ≤ π / 3) : 0 < x.re := by
  have hc : 1 / 2 ≤ Real.cos (arg x) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) h
  have e := Complex.norm_mul_cos_arg x
  have := norm_pos_iff.2 hx0
  nlinarith

/-- **Lemma D** of v16 §3. For `0 < |x| ≤ ¼`, `|arg x| ≤ 60°`, `α = arg x/2 − 10°`, on the left
half `w = −ρe^{iα}` (`ρ ≥ 0`) of the contour, with `N = n29_N w` the integer nearest to
`Im w/(2π)` (`−π ≤ Im w − 2πN < π`):

* the continuation is `1/Φ_b(w/(2πb)) = e^{−Λ(w − 2πiN)}·P_N(w)`, `P_N = n29_P x w N`;
* `|P_N(w) − 1| ≤ C·e^{−c/|x|}` with `C = 10e^{10}`, `c = π/40` (absolute constants);
* `N = 0` when `ρ|sin α| < π`, `N ≠ 0` forces `ρ|sin α| ≥ π`, and `P_N = 1` when `N = 0`.

Scope: Lemma D's error `E` in `Λ(w) = Λ(w − 2πiN) + E` is expressed through `P_N(w) = e^{−E}`
(the continuation of `e^{−Λ(w)}` is `e^{−Λ(w − 2πiN)}·P_N(w)`); the bound is stated for
`|P_N − 1|` with `|x| = |t|/(2π)` instead of `|E|`, no branch of `log P_N` is chosen. Constants
explicit (`c = π/40` against the text's `≈ 11/|t|`, i.e. `c ≈ 1.75`). The right half `w = ρe^{iα}`
is the same statement for `−w`, which lies on the left half; this is not stated separately.
[formalises: v16 Lemma D] -/
theorem n49_D_lemmaD :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ x : ℂ, x ≠ 0 → ‖x‖ ≤ 1 / 4 → |arg x| ≤ π / 3 →
      ∀ ρ : ℝ, 0 ≤ ρ →
      let w := -(ρ : ℂ) * cexp (((arg x / 2 - π / 18 : ℝ) : ℂ) * I)
      n29_Psi x (1 / 2) (w / (2 * π * z9_b x)) =
        cexp (-fadInt x (w - 2 * π * I * n29_N w) (1 / 2)) * n29_P x w (n29_N w) ∧
      ‖n29_P x w (n29_N w) - 1‖ ≤ C * Real.exp (-c / ‖x‖) ∧
      (ρ * |Real.sin (arg x / 2 - π / 18)| < π → n29_N w = 0) ∧
      (n29_N w ≠ 0 → π ≤ ρ * |Real.sin (arg x / 2 - π / 18)|) ∧
      (n29_N w = 0 → n29_P x w (n29_N w) = 1) := by
  refine ⟨10 * Real.exp 10, π / 40, by positivity, by positivity, ?_⟩
  intro x hx0 hx harg ρ hρ w
  have hb := n29_b_ne (n49_D_re_pos hx0 harg)
  have hpic : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  refine ⟨?_, ?_, n49_D_N_eq_zero x hρ, fun h ↦ ?_, fun h ↦ by rw [h]; simp [n29_P]⟩
  · have hw : n29_w x (w / (2 * π * z9_b x)) = w := by rw [n29_w]; field_simp
    rw [n29_Psi, hw, n29_T]
  · exact n49_D_P_sub_one_le hx0 hx harg hρ
  · by_contra h1
    exact h (n49_D_N_eq_zero x hρ (not_le.1 h1))

end MockTheta.N49
