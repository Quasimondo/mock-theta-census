module

public import QSeries.Modular.RogersRamanujanTheta
import Mathlib.Tactic

/-!
# The Rogers–Ramanujan functions at `i∞` and at the cusps of denominator divisible by `5`

With `g = rrG = q^{−1/60}G`, `h = rrH = q^{11/60}H` (`QSeries.Modular.RogersRamanujanTheta`):

* `thetaSgn_ten_eq_thetaChar`: `ϑ_{10,a}(w) = −i Θ_{(a/10 − 1/2, 0)}(5w)`;
* `exists_norm_rrG_ge`, `norm_rrH_le`: `|g(y)| ≥ L e^{π Im y/30}` and `|h(y)| ≤ e⁸` for
  `Im y ≥ 1`;
* `norm_rrG_cusp_le`, `norm_rrH_cusp_le`: for `5 ∣ m`, `gcd(H, m) = 1` and `0 < ε ≤ 1/m²`,
  `|g(H/m + iε)| ≤ e⁸` if `H ≡ ±2 (mod 5)` and `|h(H/m + iε)| ≤ e⁸` if `H ≡ ±1 (mod 5)`:
  at such a cusp one of the two Rogers–Ramanujan functions is recessive.

The cusp bounds come from the transformation law of the theta functions with characteristics
under all of `SL₂(ℤ)` (`exists_thetaChar_transform`, `thetaLaw_multiplier`), the law of `η`
(`eta_transform`) and the bounds at `i∞`: the characteristic `(a/10 − 1/2)·H` has distance `3/10`
from `ℤ + 1/2` in the recessive case.
-/

@[expose] public section

open Complex Matrix
open UpperHalfPlane hiding I
open scoped Real MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- `ϑ_{10,a}(w) = −i Θ_{(a/10 − 1/2, 0)}(5w)`. -/
lemma thetaSgn_ten_eq_thetaChar (a : ℤ) (w : ℂ) :
    thetaSgn 10 a w = -I * thetaChar ((a : ℂ) / 10 - 1 / 2) 0 (5 * w) := by
  rw [thetaChar, oddTheta, jacobiTheta₂, ← tsum_mul_left, ← tsum_mul_left, ← tsum_mul_left,
    thetaSgn_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [sgnTerm, neg_one_zpow_eq_cexp, jacobiTheta₂_term, neg_I_eq, ← Complex.exp_add,
    ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- `‖η(w)‖ ≤ e² e^{−π Im w/12}` for `Im w ≥ 1`. -/
lemma norm_eta_le {w : ℂ} (hw : 1 ≤ w.im) :
    ‖ModularForm.eta w‖ ≤ Real.exp 2 * Real.exp (-(π * w.im / 12)) := by
  rw [eta_eq_qPochhammerInf (by linarith), norm_mul, mul_comm (Real.exp 2)]
  have hq := norm_qOf_le_half hw
  have h1 := norm_qPochhammerInf_le_exp_two (z := qOf w) hq (by linarith)
  have h2 : ‖cexp (2 * π * I * w / 24)‖ = Real.exp (-(π * w.im / 12)) := by
    rw [Complex.norm_exp]; congr 1; simp [mul_re, mul_im]; ring
  rw [h2]
  gcongr

/-- `‖Θ_{(n/5, d)}(w)‖ ≤ e⁶ e^{−9π Im w/100}` for `n ≡ ±1 (mod 5)`, `Im w ≥ 1`. -/
lemma norm_thetaChar_fifth_le {n : ℤ} (hn : n % 5 = 1 ∨ n % 5 = 4) (d : ℝ) {w : ℂ}
    (hw : 1 ≤ w.im) :
    ‖thetaChar ((n / 5 : ℝ) : ℂ) d w‖ ≤ Real.exp 6 * Real.exp (-(π * w.im * (9 / 100))) := by
  obtain ⟨l, a, ha0, ha1, hl, hsq⟩ : ∃ (l : ℤ) (a : ℝ), 0 < a ∧ a < 1 ∧
      (n / 5 : ℝ) + l + 1 = a ∧ (a - 1 / 2) ^ 2 = 9 / 100 := by
    have h' : (n : ℝ) = 5 * ((n / 5 : ℤ) : ℝ) + ((n % 5 : ℤ) : ℝ) := by
      exact_mod_cast (Int.mul_ediv_add_emod n 5).symm
    rcases hn with h | h
    · refine ⟨-(n / 5) - 1, 1 / 5, by norm_num, by norm_num, ?_, by norm_num⟩
      rw [h] at h'
      push_cast
      linear_combination h' / 5
    · refine ⟨-(n / 5) - 1, 4 / 5, by norm_num, by norm_num, ?_, by norm_num⟩
      rw [h] at h'
      push_cast
      linear_combination h' / 5
  have hn' := norm_thetaChar_add_int (n / 5 : ℝ) d l 0 w
  rw [Int.cast_zero, add_zero] at hn'
  rw [← hn', show ((n / 5 : ℝ) : ℂ) + l = (((n / 5 : ℝ) + l : ℝ) : ℂ) by push_cast; ring,
    norm_thetaChar_eq _ _ (by linarith)]
  obtain ⟨L, -, hL⟩ := exists_norm_jtp_bounds a d ha0.le ha1 (fun h0 ↦ absurd h0 ha0.ne')
  rw [hl, show (n / 5 : ℝ) + l + 1 / 2 = a - 1 / 2 by linarith, hsq]
  gcongr
  exact (hL w hw).2

/-! ### Bounds at `i∞` -/

/-- `|g(y)| ≥ L e^{π Im y/30}` for `Im y ≥ 1`. -/
theorem exists_norm_rrG_ge :
    ∃ L > 0, ∀ y : ℂ, 1 ≤ y.im → L * Real.exp (π * y.im / 30) ≤ ‖rrG y‖ := by
  obtain ⟨L, hL0, hL⟩ := exists_norm_jtp_bounds (-2 / 5 + 1) 0 (by norm_num) (by norm_num)
    (fun h0 ↦ absurd h0 (by norm_num))
  refine ⟨L * Real.exp (-2), by positivity, fun y hy ↦ ?_⟩
  have hy0 : 0 < y.im := by linarith
  have h5 : (5 * y).im = 5 * y.im := by simp
  have h5' : 1 ≤ (5 * y).im := by rw [h5]; linarith
  have hθ : L * Real.exp (-(π * y.im / 20)) ≤ ‖thetaSgn 10 1 y‖ := by
    rw [thetaSgn_ten_eq_thetaChar, norm_mul, norm_neg, norm_I, one_mul,
      show ((1 : ℤ) : ℂ) / 10 - 1 / 2 = ((-2 / 5 : ℝ) : ℂ) by push_cast; ring,
      show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp, norm_thetaChar_eq _ _ (by linarith), h5]
    have e : -(π * (5 * y.im) * (-2 / 5 + 1 / 2 : ℝ) ^ 2) = -(π * y.im / 20) := by ring
    rw [e]
    gcongr
    exact (hL _ h5').1
  have hη := norm_eta_le hy
  have hη0 : 0 < ‖ModularForm.eta y‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero hy0)
  rw [rrG_eq hy0, norm_div, le_div_iff₀ hη0]
  calc L * Real.exp (-2) * Real.exp (π * y.im / 30) * ‖ModularForm.eta y‖
      ≤ L * Real.exp (-2) * Real.exp (π * y.im / 30) *
        (Real.exp 2 * Real.exp (-(π * y.im / 12))) := by gcongr
    _ = L * Real.exp (-(π * y.im / 20)) := by
        rw [show L * Real.exp (-2) * Real.exp (π * y.im / 30) *
          (Real.exp 2 * Real.exp (-(π * y.im / 12))) = L * (Real.exp (-2) * Real.exp 2 *
          (Real.exp (π * y.im / 30) * Real.exp (-(π * y.im / 12)))) by ring,
          ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        congr 2
        ring
    _ ≤ _ := hθ

/-- `|h(y)| ≤ e⁸` for `Im y ≥ 1`. -/
theorem norm_rrH_le {y : ℂ} (hy : 1 ≤ y.im) : ‖rrH y‖ ≤ Real.exp 8 := by
  have hy0 : 0 < y.im := by linarith
  have h5 : (5 * y).im = 5 * y.im := by simp
  have h5' : 1 ≤ (5 * y).im := by rw [h5]; linarith
  have hθ := norm_thetaChar_fifth_le (n := -1) (by decide) 0 h5'
  have hη := norm_eta_ge hy
  have hη0 : 0 < ‖ModularForm.eta y‖ := norm_pos_iff.2 (ModularForm.eta_ne_zero hy0)
  rw [rrH_eq hy0, norm_div, div_le_iff₀ hη0, thetaSgn_ten_eq_thetaChar, norm_mul, norm_neg,
    norm_I, one_mul, show ((3 : ℤ) : ℂ) / 10 - 1 / 2 = (((-1 : ℤ) / 5 : ℝ) : ℂ) by push_cast; ring,
    show (0 : ℂ) = ((0 : ℝ) : ℂ) by simp]
  refine hθ.trans ?_
  rw [h5]
  calc Real.exp 6 * Real.exp (-(π * (5 * y.im) * (9 / 100)))
      ≤ Real.exp 6 * Real.exp (-(π * y.im / 12)) := by
        gcongr
        nlinarith [Real.pi_pos]
    _ = Real.exp 8 * (Real.exp (-2) * Real.exp (-(π * y.im / 12))) := by
        rw [show Real.exp 6 = Real.exp 8 * Real.exp (-2) by rw [← Real.exp_add]; norm_num,
          mul_assoc]
    _ ≤ _ := by gcongr

/-! ### The cusps `H/m` -/

lemma im_cusp (H m : ℤ) (ε : ℝ) : ((H : ℂ) / m + ε * I).im = ε := by
  rw [show (H : ℂ) / m = ((H / m : ℝ) : ℂ) by push_cast; rfl]
  simp

/-- A point `H/M + iε` near the cusp `H/M` is `γτ` with `γ = (H ∗; M ∗) ∈ SL₂(ℤ)`,
`|Mτ + ∗| = 1/(Mε)` and `Im τ = 1/(M²ε)`. -/
lemma exists_cusp_param {H M : ℤ} (hM : 0 < M) (hc : IsCoprime H M) {ε : ℝ} (hε : 0 < ε) :
    ∃ (γ : SL(2, ℤ)) (τ : ℍ), γ 0 0 = H ∧ ((γ • τ : ℍ) : ℂ) = (H : ℂ) / M + ε * I ∧
      ‖dnm γ τ‖ = 1 / (M * ε) ∧ (τ : ℂ).im = 1 / (M ^ 2 * ε) := by
  obtain ⟨u, v, huv⟩ := hc
  have hdet : (!![H, -v; M, u] : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by
    rw [Matrix.det_fin_two_of]; linarith
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hMc : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  have hεc : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  obtain ⟨γ, g00, g01, g10, g11⟩ :
      ∃ γ : SL(2, ℤ), γ 0 0 = H ∧ γ 0 1 = -v ∧ γ 1 0 = M ∧ γ 1 1 = u :=
    ⟨⟨!![H, -v; M, u], hdet⟩, rfl, rfl, rfl, rfl⟩
  have him : (-(u : ℂ) / M + I / (M ^ 2 * ε)).im = 1 / (M ^ 2 * ε) := by
    rw [show -(u : ℂ) / M + I / (M ^ 2 * ε) =
      ((-u / M : ℝ) : ℂ) + ((1 / (M ^ 2 * ε) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
  obtain ⟨τ, hτ⟩ : ∃ τ : ℍ, (τ : ℂ) = -(u : ℂ) / M + I / (M ^ 2 * ε) :=
    ⟨⟨-(u : ℂ) / M + I / (M ^ 2 * ε), by rw [him]; positivity⟩, rfl⟩
  have hd : dnm γ τ = I / (M * ε) := by
    simp only [dnm, g10, g11, hτ]
    field_simp
    ring
  have huvc : (u : ℂ) * H + v * M = 1 := by exact_mod_cast huv
  refine ⟨γ, τ, g00, ?_, ?_, by rw [hτ, him]⟩
  · rw [coe_smul_eq, hd, g00, g01, hτ]
    push_cast
    field_simp
    linear_combination (-(ε : ℂ) * M) * huvc - (ε : ℂ) * M * I_sq
  · rw [hd, norm_div, norm_I, norm_mul, Complex.norm_intCast, Complex.norm_real,
      Real.norm_of_nonneg hε.le, abs_of_pos hM']

/-- **A theta function with recessive characteristic at a cusp of denominator divisible by
`5`**: for `5 ∣ m`, `gcd(H, m) = 1`, `c·H = n/5` with `n ≡ ±1 (mod 5)` and `0 < ε ≤ 1/m²`,
`|Θ_{(c, 0)}(5w)| ≤ e⁸ |η(w)|` at `w = H/m + iε`. -/
theorem norm_thetaChar_cusp_le {m H : ℤ} (hm : 0 < m) (h5 : 5 ∣ m) (hc : IsCoprime H m) {c : ℝ}
    {n : ℤ} (hcn : c * H = n / 5) (hn : n % 5 = 1 ∨ n % 5 = 4) {ε : ℝ} (hε : 0 < ε)
    (hε1 : ε ≤ 1 / (m : ℝ) ^ 2) :
    ‖thetaChar c 0 (5 * ((H : ℂ) / m + ε * I))‖ ≤
      Real.exp 8 * ‖ModularForm.eta ((H : ℂ) / m + ε * I)‖ := by
  obtain ⟨m₅, rfl⟩ := h5
  have hm5 : 0 < m₅ := by omega
  have hm5' : (0 : ℝ) < m₅ := by exact_mod_cast hm5
  have hm5c : (m₅ : ℂ) ≠ 0 := by exact_mod_cast hm5.ne'
  have hc5 : IsCoprime H m₅ := IsCoprime.of_mul_right_right hc
  obtain ⟨γ, τ, g00, hγτ, hd, hτ⟩ := exists_cusp_param hm5 hc5 (ε := 5 * ε) (by positivity)
  obtain ⟨γ', τ', -, hγτ', hd', hτ'⟩ := exists_cusp_param hm hc hε
  obtain ⟨J, -, hLaw, hJ⟩ := exists_thetaChar_transform γ
  obtain ⟨ζ, hζ, hJeq⟩ := thetaLaw_multiplier hLaw
  obtain ⟨κ, hκ, hη⟩ := eta_transform γ'
  have hζ1 : ‖ζ‖ = 1 := norm_eq_one_of_pow_eq_one hζ (by norm_num)
  have hκ1 : ‖κ‖ = 1 := norm_eq_one_of_pow_eq_one hκ (by norm_num)
  push_cast at hε1 hd' hτ'
  have hmε : (0 : ℝ) < m₅ ^ 2 * ε := by positivity
  have hτ1 : 1 ≤ (τ : ℂ).im := by
    rw [hτ, le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hε1
    nlinarith
  have hτ1' : 1 ≤ (τ' : ℂ).im := by
    rw [hτ', le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hε1
    nlinarith
  have hττ : (τ : ℂ).im = 5 * (τ' : ℂ).im := by
    rw [hτ, hτ']; field_simp
  -- the theta function
  have e5 : 5 * ((H : ℂ) / ((5 * m₅ : ℤ) : ℂ) + ε * I) = ((γ • τ : ℍ) : ℂ) := by
    rw [hγτ]; push_cast; field_simp
  have hch : (c : ℂ) * (H : ℂ) = ((n / 5 : ℝ) : ℂ) := by exact_mod_cast congrArg ofReal hcn
  have hθ := hJ c 0 τ
  rw [zero_mul, add_zero, zero_mul, add_zero, g00, hch,
    show (c : ℂ) * ((γ 0 1 : ℤ) : ℂ) = ((c * (γ 0 1 : ℤ) : ℝ) : ℂ) by push_cast; rfl] at hθ
  have hb := norm_thetaChar_fifth_le hn (c * (γ 0 1 : ℤ)) hτ1
  -- the multipliers
  have r1 : ‖J τ‖ ^ 2 = 1 / (m₅ * (5 * ε)) := by
    rw [hJeq, norm_mul, hζ1, one_mul, ← norm_pow, sqrt_dnm_sq, hd]
  have r2 : ‖dnm γ' τ' ^ (1 / 2 : ℂ)‖ ^ 2 = 1 / (5 * m₅ * ε) := by
    rw [← norm_pow, sqrt_dnm_sq, hd']
  have r12 : ‖J τ‖ = ‖dnm γ' τ' ^ (1 / 2 : ℂ)‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [r1, r2]; ring
  have hηw : ‖ModularForm.eta ((H : ℂ) / ((5 * m₅ : ℤ) : ℂ) + ε * I)‖ =
      ‖J τ‖ * ‖ModularForm.eta τ'‖ := by
    rw [← hγτ', hη, norm_mul, norm_mul, hκ1, one_mul, r12]
  have hηge := norm_eta_ge hτ1'
  rw [e5, hθ, norm_mul, hηw]
  calc ‖J τ‖ * ‖thetaChar ((n / 5 : ℝ) : ℂ) ((c * (γ 0 1 : ℤ) : ℝ) : ℂ) τ‖
      ≤ ‖J τ‖ * (Real.exp 6 * Real.exp (-(π * (τ : ℂ).im * (9 / 100)))) := by gcongr
    _ ≤ ‖J τ‖ * (Real.exp 6 * Real.exp (-(π * (τ' : ℂ).im / 12))) := by
        gcongr
        rw [hττ]
        nlinarith [Real.pi_pos, mul_pos Real.pi_pos (show (0 : ℝ) < (τ' : ℂ).im by linarith)]
    _ = Real.exp 8 * (‖J τ‖ * (Real.exp (-2) * Real.exp (-(π * (τ' : ℂ).im / 12)))) := by
        rw [show Real.exp 6 = Real.exp 8 * Real.exp (-2) by rw [← Real.exp_add]; norm_num]
        ring
    _ ≤ _ := by gcongr

/-- **`g` is bounded at the cusps `H/m` with `5 ∣ m`, `H ≡ ±2 (mod 5)`**:
`|g(H/m + iε)| ≤ e⁸` for `0 < ε ≤ 1/m²`. -/
theorem norm_rrG_cusp_le {m H : ℤ} (hm : 0 < m) (h5 : 5 ∣ m) (hc : IsCoprime H m)
    (hH : H % 5 = 2 ∨ H % 5 = 3) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / (m : ℝ) ^ 2) :
    ‖rrG ((H : ℂ) / m + ε * I)‖ ≤ Real.exp 8 := by
  have hw : 0 < ((H : ℂ) / m + ε * I).im := by rw [im_cusp]; exact hε
  have h := norm_thetaChar_cusp_le hm h5 hc (c := -2 / 5) (n := -2 * H)
    (by push_cast; ring) (by omega) hε hε1
  rw [rrG_eq hw, thetaSgn_ten_eq_thetaChar, norm_div, norm_mul, norm_neg, norm_I, one_mul,
    div_le_iff₀ (norm_pos_iff.2 (ModularForm.eta_ne_zero hw)),
    show ((1 : ℤ) : ℂ) / 10 - 1 / 2 = ((-2 / 5 : ℝ) : ℂ) by push_cast; ring]
  exact h

/-- **`h` is bounded at the cusps `H/m` with `5 ∣ m`, `H ≡ ±1 (mod 5)`**:
`|h(H/m + iε)| ≤ e⁸` for `0 < ε ≤ 1/m²`. -/
theorem norm_rrH_cusp_le {m H : ℤ} (hm : 0 < m) (h5 : 5 ∣ m) (hc : IsCoprime H m)
    (hH : H % 5 = 1 ∨ H % 5 = 4) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / (m : ℝ) ^ 2) :
    ‖rrH ((H : ℂ) / m + ε * I)‖ ≤ Real.exp 8 := by
  have hw : 0 < ((H : ℂ) / m + ε * I).im := by rw [im_cusp]; exact hε
  have h := norm_thetaChar_cusp_le hm h5 hc (c := -1 / 5) (n := -H)
    (by push_cast; ring) (by omega) hε hε1
  rw [rrH_eq hw, thetaSgn_ten_eq_thetaChar, norm_div, norm_mul, norm_neg, norm_I, one_mul,
    div_le_iff₀ (norm_pos_iff.2 (ModularForm.eta_ne_zero hw)),
    show ((3 : ℤ) : ℂ) / 10 - 1 / 2 = ((-1 / 5 : ℝ) : ℂ) by push_cast; ring]
  exact h

end QSeries.Modular
