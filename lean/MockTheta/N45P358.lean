module

public import MockTheta.N21B
public import QSeries.Analytic.QPochhammerHolo
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic

/-!
# v264 Lemma P358: the dual series inside the disc

For `Im x > 0`, `x = |x|e^{iε}` with `|x| ≤ sin ε`, `0 < a < 1`, `p = e^{−πi/x}`,
`T = e^{πi(2a−1)/x}`: `|p| = e^{−π sin ε/|x|} ≤ e^{−π}`, `|T||p|² = e^{−π(3−2a) sin ε/|x|}`,
`|𝒲(T; p) − 1| ≤ 2|T||p|² ≤ 2e^{−π sin ε/|x|}` and `|𝒲(p²T; p) − 1| ≤ 2|T||p|⁴`, where
`𝒲(T; p) = Σ (−T)ⁿp^{n(n+1)}(p; p²)ₙ` is `N21.n21_W`.

The general estimate (`n45_norm_W_sub_one_le`): if `|p| ≤ 1/20` and `ρ = |T||p|² ≤ 1/20`, then
the terms with `n ≥ 1` are at most `exp(|p|/(1 − |p|²))·ρⁿ ≤ 1.11·ρⁿ`, and their sum is at most
`2ρ`.
-/

@[expose] public section

open Complex QSeries.Analytic MockTheta.N21
open scoped Real QTheory

noncomputable section

namespace MockTheta.N45

lemma n45_exp_small {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1 / 10) : Real.exp y ≤ 1.11 := by
  have := Real.abs_exp_sub_one_sub_id_le (x := y) (by rw [abs_le]; constructor <;> linarith)
  rw [abs_le] at this; nlinarith

/-- If `|p| ≤ 1/20` and `|T||p|² ≤ 1/20`, then `|𝒲(T; p) − 1| ≤ 2|T||p|²`. -/
theorem n45_norm_W_sub_one_le {p T : ℂ} (hp : ‖p‖ ≤ 1 / 20) (hρ : ‖T‖ * ‖p‖ ^ 2 ≤ 1 / 20) :
    ‖n21_W p T - 1‖ ≤ 2 * (‖T‖ * ‖p‖ ^ 2) := by
  set ρ := ‖T‖ * ‖p‖ ^ 2 with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  have hp0 := norm_nonneg p
  have hp2 : ‖p ^ 2‖ < 1 := by rw [norm_pow]; nlinarith
  have hE : Real.exp (‖p‖ / (1 - ‖p ^ 2‖)) ≤ 1.11 := by
    apply n45_exp_small (div_nonneg hp0 (by linarith))
    rw [div_le_iff₀ (by linarith), norm_pow]; nlinarith
  set f : ℕ → ℂ := fun k ↦ (-T) ^ k * p ^ (k ^ 2 + k) * (p; p ^ 2)_k with hf
  have hbound : ∀ k : ℕ, ‖f k‖ ≤ 1.11 * ρ ^ k := by
    intro k
    have hq := norm_qPochhammer_le p hp2 k
    have hpk : ‖p‖ ^ (k ^ 2 + k) ≤ ‖p‖ ^ (2 * k) :=
      pow_le_pow_of_le_one hp0 (by linarith) (by nlinarith)
    simp only [hf, norm_mul, norm_pow, norm_neg]
    calc ‖T‖ ^ k * ‖p‖ ^ (k ^ 2 + k) * ‖(p; p ^ 2)_k‖ ≤ ‖T‖ ^ k * ‖p‖ ^ (2 * k) * 1.11 := by
          gcongr; exact hq.trans hE
      _ = 1.11 * ρ ^ k := by rw [hρdef, mul_pow, pow_mul]; ring
  have hgeo : Summable fun k : ℕ ↦ 1.11 * ρ ^ k :=
    (summable_geometric_of_lt_one hρ0 (by linarith)).mul_left _
  have hsum : Summable f := Summable.of_norm_bounded hgeo hbound
  have hW : n21_W p T = f 0 + ∑' k, f (k + 1) := by
    rw [n21_W, ← hsum.tsum_eq_zero_add]
  have hf0 : f 0 = 1 := by simp [hf, qPochhammer]
  rw [hW, hf0, add_sub_cancel_left]
  have hs1 : Summable fun k ↦ f (k + 1) := (summable_nat_add_iff 1).2 hsum
  have hg1 : Summable fun k : ℕ ↦ 1.11 * ρ ^ (k + 1) := (summable_nat_add_iff 1).2 hgeo
  calc ‖∑' k, f (k + 1)‖ ≤ ∑' k : ℕ, 1.11 * ρ ^ (k + 1) :=
        tsum_of_norm_bounded hg1.hasSum fun k ↦ hbound (k + 1)
    _ = 1.11 * ρ / (1 - ρ) := by
        simp_rw [pow_succ, ← mul_assoc]
        rw [tsum_mul_right, tsum_mul_left, tsum_geometric_of_lt_one hρ0 (by linarith)]
        field_simp
    _ ≤ 2 * ρ := by rw [div_le_iff₀ (by linarith)]; nlinarith

lemma n45_exp_neg_pi_le : Real.exp (-π) ≤ 1 / 20 := by
  have h := Real.exp_one_gt_d9
  have h3 : Real.exp 3 ≤ Real.exp π := Real.exp_le_exp.2 Real.pi_gt_three.le
  have h3' : Real.exp 3 = Real.exp 1 ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
  have h4 : (2.7182818283 : ℝ) ^ 3 < Real.exp 1 ^ 3 := by gcongr
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  norm_num at h4 ⊢; linarith

/-- **v264 Lemma P358.** Let `Im x > 0`, `0 < a < 1`, `p = e^{−πi/x}`, `T = e^{πi(2a−1)/x}`,
`ε = arg x`, and `|x| ≤ sin ε`. Then `|p| = e^{−π·sin ε/|x|} ≤ e^{−π}`,
`|T|·|p|² = e^{−π(3−2a)·sin ε/|x|}`, `|𝒲(T; p) − 1| ≤ 2|T||p|² ≤ 2e^{−π·sin ε/|x|}` and
`|𝒲(p²T; p) − 1| ≤ 2|T||p|⁴`.

[formalises: v264 Lemma P358 (without the remark on Theorem Z)]

Scope: `p = n21_p x`, `𝒲 = n21_W`; the closing sentence of the lemma ("hence the strip form of
Theorem Z reads as in §0 item 1") is a remark and not formalised. -/
theorem n45_lemmaP358 {x : ℂ} {a : ℝ} (hx : 0 < x.im) (ha0 : 0 < a) (ha1 : a < 1)
    (hsmall : ‖x‖ ≤ Real.sin (arg x)) :
    ‖n21_p x‖ = Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
    Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ≤ Real.exp (-π) ∧
    ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 =
      Real.exp (-(π * (3 - 2 * a) * Real.sin (arg x) / ‖x‖)) ∧
    ‖n21_W (n21_p x) (cexp (π * I * (2 * a - 1) / x)) - 1‖ ≤
      2 * (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2) ∧
    2 * (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2) ≤
      2 * Real.exp (-(π * Real.sin (arg x) / ‖x‖)) ∧
    ‖n21_W (n21_p x) (n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)) - 1‖ ≤
      2 * (‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 4) := by
  have hx0 : x ≠ 0 := fun h ↦ by simp [h] at hx
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx0
  set s := Real.sin (arg x) with hs
  have hsx : x.im = ‖x‖ * s := by rw [hs, Complex.sin_arg, mul_div_cancel₀ _ hn.ne']
  have hinv : (1 / x).im = -(s / ‖x‖) := by
    rw [one_div, Complex.inv_im, hsx, Complex.normSq_eq_norm_sq]; field_simp
  have hre : ∀ c : ℝ, (π * I * c / x).re = π * c * s / ‖x‖ := by
    intro c
    rw [div_eq_mul_inv, show (π : ℂ) * I * c * x⁻¹ = ((π * c : ℝ) : ℂ) * (I * x⁻¹) by
      push_cast; ring, Complex.re_ofReal_mul, Complex.I_mul_re, Complex.inv_im, hsx,
      Complex.normSq_eq_norm_sq]
    field_simp
  have hpn : ‖n21_p x‖ = Real.exp (-(π * s / ‖x‖)) := by
    rw [n21_p_eq, Complex.norm_exp, Complex.neg_re,
      show π * I / x = π * I * ((1 : ℝ) : ℂ) / x by push_cast; ring, hre, mul_one]
  have hTn : ‖cexp (π * I * (2 * a - 1) / x)‖ = Real.exp (π * (2 * a - 1) * s / ‖x‖) := by
    rw [Complex.norm_exp, show π * I * (2 * a - 1) / x = π * I * ((2 * a - 1 : ℝ) : ℂ) / x by
      push_cast; ring, hre]
  have hsx1 : 1 ≤ s / ‖x‖ := by rw [le_div_iff₀ hn]; linarith
  have hle : Real.exp (-(π * s / ‖x‖)) ≤ Real.exp (-π) := by
    apply Real.exp_le_exp.2
    rw [mul_div_assoc]; nlinarith [Real.pi_pos]
  have hρ : ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 =
      Real.exp (-(π * (3 - 2 * a) * s / ‖x‖)) := by
    rw [hTn, hpn, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hρle : Real.exp (-(π * (3 - 2 * a) * s / ‖x‖)) ≤ Real.exp (-(π * s / ‖x‖)) := by
    apply Real.exp_le_exp.2
    have : 0 ≤ π * s / ‖x‖ := div_nonneg (mul_nonneg Real.pi_pos.le (by linarith)) hn.le
    rw [show π * (3 - 2 * a) * s / ‖x‖ = (3 - 2 * a) * (π * s / ‖x‖) by ring]
    nlinarith
  have h20 := n45_exp_neg_pi_le
  have hp20 : ‖n21_p x‖ ≤ 1 / 20 := by rw [hpn]; linarith
  have hρ20 : ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 ≤ 1 / 20 := by
    rw [hρ]; linarith
  refine ⟨hpn, hle, hρ, n45_norm_W_sub_one_le hp20 hρ20, by rw [hρ]; linarith, ?_⟩
  have hp1 : ‖n21_p x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (n21_p x)]
  have h2 : ‖n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 =
      ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 4 := by
    rw [norm_mul, norm_pow]; ring
  have h3 : ‖n21_p x ^ 2 * cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 ≤ 1 / 20 := by
    rw [h2, show ‖n21_p x‖ ^ 4 = ‖n21_p x‖ ^ 2 * ‖n21_p x‖ ^ 2 by ring, ← mul_assoc]
    calc _ ≤ ‖cexp (π * I * (2 * a - 1) / x)‖ * ‖n21_p x‖ ^ 2 * 1 := by gcongr
      _ ≤ 1 / 20 := by rw [mul_one]; exact hρ20
  have := n45_norm_W_sub_one_le hp20 h3
  rwa [h2] at this

end MockTheta.N45
