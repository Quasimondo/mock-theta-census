module

public import MockTheta.LemmaP239
import Mathlib.Tactic

/-!
# v218 Lemma P268 (c): `ρ̂` and `E` on a tilted line

If the line `û + e^{iφ}ℝ` keeps the distance `ℓ > 0` from `2πℤ`, then every point
`ζ = û ± re^{iφ}/(πn)` of the series of `ρ̂(e^{iû}, re^{iφ})` has `|1 − e^{iζ}| ≥ m_ℓ`
(`n48_fone_sub_exp_ge`: if `|Im ζ| ≥ ℓ/2` from `|1 − e^{−Im ζ}|`, otherwise from
`|1 − e^{iζ}|² ≥ 2e^{−Im ζ}(1 − cos Re ζ)` and Jordan's inequality), so `|y(e^{iζ})| ≤ 1 + 1/m_ℓ`
and `|ρ̂| ≤ c_ℓ = (1 + 1/m_ℓ)/6`. The bound for `E` is Lemma P239 (a) of v210, and the bound for
`𝔅_φ` uses `2(c r)^{1/2} ≤ r/2 + 2c`.
-/

@[expose] public section

open Complex MeasureTheory Set Filter Topology Metric
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V210

/-- `m_ℓ = min(1 − e^{−ℓ/2}, e^{−ℓ/4}ℓ/π)`. -/
def n48_fm (ℓ : ℝ) : ℝ := min (1 - Real.exp (-(ℓ / 2))) (Real.exp (-(ℓ / 4)) * ℓ / π)

lemma n48_fm_pos {ℓ : ℝ} (hℓ : 0 < ℓ) : 0 < n48_fm ℓ := by
  refine lt_min ?_ (by positivity)
  have : Real.exp (-(ℓ / 2)) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  linarith

lemma n48_fnormSq_one_sub_exp (ζ : ℂ) :
    ‖1 - cexp (I * ζ)‖ ^ 2 = (1 - Real.exp (-ζ.im)) ^ 2 +
      2 * Real.exp (-ζ.im) * (1 - Real.cos ζ.re) := by
  have e : cexp (I * ζ) = (Real.exp (-ζ.im) : ℂ) * (Real.cos ζ.re + Real.sin ζ.re * I) := by
    conv_lhs => rw [← Complex.re_add_im ζ]
    rw [show I * ((ζ.re : ℂ) + ζ.im * I) = ((-ζ.im : ℝ) : ℂ) + (ζ.re : ℂ) * I by
      push_cast; ring_nf; rw [Complex.I_sq]; ring, Complex.exp_add, Complex.exp_mul_I,
      ← ofReal_exp, ← ofReal_cos, ← ofReal_sin]
  rw [e, Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, one_re, mul_re, ofReal_re, ofReal_im, add_re, I_re, I_im, add_im, mul_im,
    sub_im, one_im]
  simp only [mul_zero, sub_zero, zero_mul, add_zero, mul_one, zero_add, zero_sub]
  have := Real.sin_sq_add_cos_sq ζ.re
  linear_combination (Real.exp (-ζ.im)) ^ 2 * this

/-- `|1 − e^{iζ}| ≥ m_ℓ` if `|ζ − 2πk| ≥ ℓ` for all `k ∈ ℤ`. -/
lemma n48_fone_sub_exp_ge {ℓ : ℝ} (hℓ : 0 < ℓ) {ζ : ℂ}
    (hζ : ∀ k : ℤ, ℓ ≤ ‖ζ - 2 * π * k‖) : n48_fm ℓ ≤ ‖1 - cexp (I * ζ)‖ := by
  have hp := Real.pi_pos
  set η := ζ.im
  have hE : Real.exp (-(ℓ / 2)) * Real.exp (ℓ / 2) = 1 := by
    rw [← Real.exp_add]; simp
  rcases le_or_gt (ℓ / 2) |η| with h | h
  · -- `|η| ≥ ℓ/2`
    refine (min_le_left _ _).trans ?_
    have h1 : |1 - Real.exp (-η)| ≤ ‖1 - cexp (I * ζ)‖ := by
      have := abs_norm_sub_norm_le (1 : ℂ) (cexp (I * ζ))
      rwa [norm_one, Complex.norm_exp, show (I * ζ).re = -η by simp [η]] at this
    refine le_trans ?_ h1
    rcases le_or_gt 0 η with hη | hη
    · rw [abs_of_nonneg hη] at h
      have : Real.exp (-η) ≤ Real.exp (-(ℓ / 2)) := Real.exp_le_exp.2 (by linarith)
      rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.2 (by linarith : -η ≤ 0)])]
      linarith
    · rw [abs_of_neg hη] at h
      have h2 : Real.exp (ℓ / 2) ≤ Real.exp (-η) := Real.exp_le_exp.2 (by linarith)
      have h3 : 1 ≤ Real.exp (ℓ / 2) := Real.one_le_exp (by linarith)
      have h4 : 0 < Real.exp (-(ℓ / 2)) := Real.exp_pos _
      rw [abs_of_nonpos (by linarith)]
      nlinarith
  · -- `|η| < ℓ/2`
    refine (min_le_right _ _).trans ?_
    set k : ℤ := round (ζ.re / (2 * π))
    set d : ℝ := ζ.re - 2 * π * k
    have hd1 : |d| ≤ π := by
      have := abs_sub_round (ζ.re / (2 * π))
      have e : d = 2 * π * (ζ.re / (2 * π) - k) := by simp only [d]; field_simp
      rw [e, abs_mul, abs_of_pos (by positivity)]
      nlinarith
    have hd2 : ℓ / 2 ≤ |d| := by
      have h1 := hζ k
      have e : ‖ζ - 2 * π * k‖ ^ 2 = d ^ 2 + η ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        simp [d, η]; ring
      have h2 : ℓ ^ 2 ≤ d ^ 2 + η ^ 2 := by
        rw [← e]; exact pow_le_pow_left₀ hℓ.le h1 2
      have h3 : η ^ 2 < (ℓ / 2) ^ 2 := by
        rw [← sq_abs]; exact pow_lt_pow_left₀ h (abs_nonneg _) two_ne_zero
      rw [← abs_of_pos (by positivity : (0 : ℝ) < ℓ / 2)]
      exact sq_le_sq.1 (by nlinarith)
    have hcos : Real.cos ζ.re = Real.cos d := by
      rw [show ζ.re = d + k * (2 * π) by simp only [d]; ring, Real.cos_add_int_mul_two_pi]
    have hsin : |d| / π ≤ Real.sin (|d| / 2) := by
      have := Real.mul_le_sin (x := |d| / 2) (by positivity) (by linarith)
      calc |d| / π = 2 / π * (|d| / 2) := by field_simp
        _ ≤ _ := this
    have h1c : 1 - Real.cos d = 2 * Real.sin (|d| / 2) ^ 2 := by
      have hs2 : Real.sin (|d| / 2) ^ 2 = Real.sin (d / 2) ^ 2 := by
        rcases abs_choice d with h | h <;> rw [h]
        rw [neg_div, Real.sin_neg, neg_sq]
      rw [hs2]
      have h1 := Real.cos_sq (d / 2)
      rw [show 2 * (d / 2) = d by ring] at h1
      have h2 := Real.sin_sq_add_cos_sq (d / 2)
      linarith
    have hexp : Real.exp (-(ℓ / 2)) ≤ Real.exp (-η) :=
      Real.exp_le_exp.2 (by linarith [le_abs_self η])
    have hsq : (Real.exp (-(ℓ / 4)) * ℓ / π) ^ 2 ≤ ‖1 - cexp (I * ζ)‖ ^ 2 := by
      rw [n48_fnormSq_one_sub_exp, hcos, h1c]
      have hs0 : ℓ / (2 * π) ≤ Real.sin (|d| / 2) := by
        calc ℓ / (2 * π) = (ℓ / 2) / π := by ring
          _ ≤ |d| / π := by gcongr
          _ ≤ _ := hsin
      have he : Real.exp (-(ℓ / 4)) ^ 2 = Real.exp (-(ℓ / 2)) := by
        rw [← Real.exp_nat_mul]; ring_nf
      have hs1 : (ℓ / (2 * π)) ^ 2 ≤ Real.sin (|d| / 2) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hs0 2
      calc (Real.exp (-(ℓ / 4)) * ℓ / π) ^ 2
          = 2 * Real.exp (-(ℓ / 2)) * (2 * (ℓ / (2 * π)) ^ 2) := by
            rw [← he]; field_simp
        _ ≤ 2 * Real.exp (-η) * (2 * Real.sin (|d| / 2) ^ 2) := by gcongr
        _ ≤ _ := le_add_of_nonneg_left (sq_nonneg _)
    exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).1 hsq

/-- `|y(e^{iζ})| ≤ 1 + 1/m_ℓ`. -/
lemma n48_fgy_le {ℓ : ℝ} (hℓ : 0 < ℓ) {ζ : ℂ} (hζ : ∀ k : ℤ, ℓ ≤ ‖ζ - 2 * π * k‖) :
    ‖gy ζ‖ ≤ 1 + 1 / n48_fm ℓ := by
  have hm := n48_fm_pos hℓ
  have h1 := n48_fone_sub_exp_ge hℓ hζ
  have hne : 1 - cexp (I * ζ) ≠ 0 := fun h ↦ by rw [h, norm_zero] at h1; linarith
  rw [gy, yf, show cexp (I * ζ) / (1 - cexp (I * ζ)) = -1 + 1 / (1 - cexp (I * ζ)) by
    field_simp; ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_neg, norm_one, norm_div, norm_one]
  gcongr

/-- `c_ℓ = (1 + 1/m_ℓ)/6`. -/
def n48_fcl (ℓ : ℝ) : ℝ := (1 + 1 / n48_fm ℓ) / 6

/-- The line `û + e^{iφ}ℝ` keeps the distance `ℓ` from `2πℤ`. -/
def n48_fLine (ℓ φ : ℝ) (u : ℂ) : Prop := ∀ x : ℝ, ∀ k : ℤ, ℓ ≤ ‖u + x * cexp (φ * I) - 2 * π * k‖

lemma n48_frho_le {ℓ φ : ℝ} (hℓ : 0 < ℓ) {u : ℂ} (hL : n48_fLine ℓ φ u) (r : ℝ) :
    ‖rhoHat (cexp (I * u)) (r * cexp (φ * I))‖ ≤ n48_fcl ℓ := by
  have hm := n48_fm_pos hℓ
  set Y := 1 + 1 / n48_fm ℓ
  have hY : 0 ≤ Y := by positivity
  have hg : HasSum (fun n : ℕ ↦ Y / π ^ 2 * (1 / ((n : ℝ) + 1) ^ 2)) (n48_fcl ℓ) := by
    have h' : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
      have := (hasSum_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) 1).2
        (by simpa using hasSum_zeta_two)
      simpa using this
    convert h'.mul_left (Y / π ^ 2) using 1
    simp only [n48_fcl, Y]; field_simp
  refine tsum_of_norm_bounded hg fun n ↦ ?_
  rw [rhoTerm_eq, norm_mul]
  have hpt : ∀ a : ℝ, ∀ k : ℤ, ℓ ≤ ‖u + ((a : ℂ) * (r * cexp (φ * I))) - 2 * π * k‖ :=
    fun a k ↦ by
      have := hL (a * r) k; push_cast at this; rwa [mul_assoc] at this
  have e1 : (1 / (π * ((n : ℂ) + 1))) = ((1 / (π * ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; rfl
  have e2 : (-(1 / (π * ((n : ℂ) + 1)))) = ((-(1 / (π * ((n : ℝ) + 1))) : ℝ) : ℂ) := by
    push_cast; rfl
  have g1 := n48_fgy_le hℓ (hpt (1 / (π * ((n : ℝ) + 1))))
  have g2 := n48_fgy_le hℓ (hpt (-(1 / (π * ((n : ℝ) + 1)))))
  rw [← e1] at g1
  rw [← e2] at g2
  have hn : ‖1 / (2 * (π : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2)‖ = 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    rw [show (1 / (2 * (π : ℂ) ^ 2 * ((n : ℂ) + 1) ^ 2)) =
      ((1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) : ℝ) : ℂ) by push_cast; rfl, norm_real,
      Real.norm_of_nonneg (by positivity)]
  rw [hn]
  calc 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * ‖gy (u + 1 / (π * ((n : ℂ) + 1)) *
        (r * cexp (φ * I))) + gy (u + -(1 / (π * ((n : ℂ) + 1))) * (r * cexp (φ * I)))‖
      ≤ 1 / (2 * π ^ 2 * ((n : ℝ) + 1) ^ 2) * (Y + Y) :=
        mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add g1 g2)) (by positivity)
    _ = _ := by field_simp; ring

/-- `𝔅_φ(û) = 1 + ∫₀^{∞e^{iφ}} e^{−s/τ}E(û, s) ds`, the integral along the ray of direction `φ`. -/
def n48_fB (τ : ℂ) (φ : ℝ) (u : ℂ) : ℂ :=
  1 + ∫ r in Ioi (0 : ℝ), cexp (-(r * cexp (φ * I)) / τ) * Econv (u, r * cexp (φ * I)) *
    cexp (φ * I)

/-- **Lemma P268 (c)** of v218: `ρ̂`, `E` and `𝔅_φ` on a line that avoids `2πℤ`.

[formalises: v218 Lemma P268 (c)]

Scope: `ρ̂ = V210.rhoHat`, `E = V210.Econv` (the convolution exponential along the segment, as in
Lemma P239 (a) of v210), `𝔅_φ = n48_fB` (the Bochner integral over `r > 0` of
`e^{−re^{iφ}/τ}E(û, re^{iφ})e^{iφ}`). The line condition is `|û + xe^{iφ} − 2πk| ≥ ℓ` for all real
`x`, `k ∈ ℤ` (`n48_fLine`). Constants: `c_ℓ = (1 + 1/m_ℓ)/6` with
`m_ℓ = min(1 − e^{−ℓ/2}, e^{−ℓ/4}ℓ/π)`, `C_ℓ = 1 + 2c_ℓe^{2c_ℓ}`. The bounds for `ρ̂`, `E` hold for
every real `r` (with `|r|` in the exponent), the bound for `𝔅_φ` for `τ = |τ|e^{iφ}` with
`0 < |τ| ≤ 1` and any real `φ`. The text's estimate `|𝔅_φ| ≤ 1 + c_ℓe^{c_ℓ}/(1/|τ| − 1)` is not
bounded as `|τ| → 1`; here `2(c_ℓr)^{1/2} ≤ r/2 + 2c_ℓ` is used instead. -/
theorem n48_fP268_c {ℓ : ℝ} (hℓ : 0 < ℓ) :
    0 ≤ n48_fcl ℓ ∧ ∀ (φ : ℝ) (u : ℂ), n48_fLine ℓ φ u →
      (∀ r : ℝ, ‖rhoHat (cexp (I * u)) (r * cexp (φ * I))‖ ≤ n48_fcl ℓ) ∧
      (∀ r : ℝ, ‖Econv (u, r * cexp (φ * I))‖ ≤
        n48_fcl ℓ * Real.exp (2 * √(n48_fcl ℓ * |r|))) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 →
        ‖n48_fB (ρ * cexp (φ * I)) φ u‖ ≤ 1 + 2 * n48_fcl ℓ * Real.exp (2 * n48_fcl ℓ)) := by
  have hm := n48_fm_pos hℓ
  set c := n48_fcl ℓ with hcdef
  have hc0 : 0 ≤ c := by simp only [c, n48_fcl]; positivity
  have hE : ∀ (φ : ℝ) (u : ℂ), n48_fLine ℓ φ u → ∀ r : ℝ,
      ‖Econv (u, r * cexp (φ * I))‖ ≤ c * Real.exp (2 * √(c * |r|)) := by
    intro φ u hL r
    have h := norm_Econv_le (u := u) (s := r * cexp (φ * I)) (c := c) fun t _ ↦ by
      have := n48_frho_le hℓ hL (t * r)
      push_cast at this
      simp only [rhoP]; rwa [mul_assoc] at this
    rwa [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs] at h
  refine ⟨hc0, fun φ u hL ↦ ⟨n48_frho_le hℓ hL, hE φ u hL, fun ρ hρ hρ1 ↦ ?_⟩⟩
  have hbi : IntegrableOn (fun r : ℝ ↦ c * Real.exp (2 * c) * (r ^ 0 * Real.exp (-(1 / 2) * r)))
      (Ioi 0) := (integrableOn_pow_exp 0 (by norm_num)).const_mul _
  have hb := norm_integral_le_of_norm_le (μ := volume.restrict (Ioi 0))
    (f := fun r : ℝ ↦ cexp (-(r * cexp (φ * I)) / (ρ * cexp (φ * I))) *
      Econv (u, r * cexp (φ * I)) * cexp (φ * I)) hbi
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r (hr : 0 < r) ↦ by
      have hne : cexp (φ * I) ≠ 0 := Complex.exp_ne_zero _
      rw [show -((r : ℂ) * cexp (φ * I)) / (ρ * cexp (φ * I)) = ((-(r / ρ) : ℝ) : ℂ) by
        push_cast; field_simp]
      rw [norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_exp,
        ofReal_re]
      have h1 := hE φ u hL r
      rw [abs_of_pos hr] at h1
      have h2 : 2 * √(c * r) ≤ r / 2 + 2 * c := by
        have := Real.sq_sqrt (by positivity : 0 ≤ c * r)
        nlinarith [sq_nonneg (√(c * r) - r / 2), sq_nonneg (√(c * r) - 2 * c),
          Real.sqrt_nonneg (c * r)]
      have h3 : -(r / ρ) ≤ -r := by
        rw [neg_le_neg_iff, le_div_iff₀ hρ]; nlinarith
      calc Real.exp (-(r / ρ)) * ‖Econv (u, r * cexp (φ * I))‖
          ≤ Real.exp (-r) * (c * Real.exp (r / 2 + 2 * c)) :=
            mul_le_mul (Real.exp_le_exp.2 h3)
              (h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) hc0))
              (norm_nonneg _) (Real.exp_pos _).le
        _ = c * Real.exp (2 * c) * (r ^ 0 * Real.exp (-(1 / 2) * r)) := by
            have : Real.exp (-r) * Real.exp (r / 2 + 2 * c) =
                Real.exp (2 * c) * Real.exp (-(1 / 2) * r) := by
              rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
            rw [pow_zero, one_mul]; linear_combination c * this))
  rw [integral_const_mul, integral_pow_exp 0 (by norm_num)] at hb
  rw [n48_fB]
  refine (norm_add_le _ _).trans ?_
  rw [norm_one]
  have : c * Real.exp (2 * c) * ((Nat.factorial 0 : ℝ) / (1 / 2) ^ (0 + 1)) =
    2 * c * Real.exp (2 * c) := by norm_num; ring
  linarith

end MockTheta.N48
