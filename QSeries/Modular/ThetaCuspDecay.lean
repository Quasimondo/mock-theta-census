module

public import QSeries.Modular.ThetaMixed
import Mathlib.Tactic

/-!
# Decay of theta functions with real characteristics at the cusps

* `norm_thetaChar_le_decay`: `‖Θ_{(c, d)}(w)‖ ≤ e⁶ e^{−π Im w ({c} − 1/2)²}` for `Im w ≥ 1`;
* `hermDist x g`: the distance from `x` to the odd multiples of `g`, `hermDist_le`;
* `norm_thetaChar_scaled_decay`: for every `γ ∈ SL₂(ℤ)`, `B > 0`, `A ∈ ℤ` and `Im τ ≥ B`,
  `‖Θ_{(A/2B, 0)}(B·γτ)‖ ≤ e⁶ ‖cτ + d‖^{1/2} e^{−π Im τ D²/(4B)}` with
  `D = hermDist(Aa, gcd(B, c))`; so the invariant order at the cusp `γ∞` is at least `D²/(8B)`.
-/

@[expose] public section

open Complex QSeries.Analytic
open scoped Real
open UpperHalfPlane hiding I
open scoped MatrixGroups

noncomputable section

namespace QSeries.Modular

/-- **Decay**: `‖Θ_{(c, d)}(w)‖ ≤ e⁶ e^{−π Im w (c − ⌊c⌋ − 1/2)²}` for real `c, d`, `Im w ≥ 1`. -/
theorem norm_thetaChar_le_decay (c d : ℝ) {w : ℂ} (hw : 1 ≤ w.im) :
    ‖thetaChar c d w‖ ≤ Real.exp 6 * Real.exp (-(π * w.im * (c - ⌊c⌋ - 1 / 2) ^ 2)) := by
  set l : ℤ := -⌊c⌋ - 1
  have hc0 : 0 ≤ c + l + 1 := by simp only [l]; push_cast; linarith [Int.floor_le c]
  have hc1 : c + l + 1 < 1 := by simp only [l]; push_cast; linarith [Int.lt_floor_add_one c]
  have hn := norm_thetaChar_add_int c d l 0 w
  rw [Int.cast_zero, add_zero] at hn
  rw [← hn, show (c : ℂ) + l = ((c + l : ℝ) : ℂ) by push_cast; ring,
    norm_thetaChar_eq _ _ (by linarith)]
  have he : c + l + 1 / 2 = c - ⌊c⌋ - 1 / 2 := by simp only [l]; push_cast; ring
  rw [he]
  by_cases h : c + l + 1 = 0 ∧ ∃ m : ℤ, d = m
  · obtain ⟨h0, m, hm⟩ := h
    have hj : jtp (qOf (((c + l : ℝ) + 1 : ℝ) * w + d)) (qOf w) = 0 := by
      rw [jtp, show qOf (((c + l : ℝ) + 1 : ℝ) * w + d) = 1 by
        rw [h0, hm, ofReal_zero, zero_mul, zero_add, qOf, ofReal_intCast,
          show 2 * π * I * (m : ℂ) = m * (2 * π * I) by ring, Complex.exp_int_mul_two_pi_mul_I],
        qPochhammerInf_eq_one_sub_mul (1 : ℂ) (norm_qOf_lt_one (by linarith))]
      ring
    rw [hj, norm_zero, zero_mul]; positivity
  · obtain ⟨L, -, hL⟩ := exists_norm_jtp_bounds (c + l + 1) d hc0 hc1
      (fun h0 m hm ↦ h ⟨h0, m, hm⟩)
    gcongr
    exact (hL w hw).2

/-- The distance from `x` to the odd multiples of `g` (for `g > 0`). -/
def hermDist (x g : ℤ) : ℤ := min ((x + g) % (2 * g)) (2 * g - (x + g) % (2 * g))

lemma hermDist_nonneg {x g : ℤ} (hg : 0 < g) : 0 ≤ hermDist x g := by
  have h2g : (0 : ℤ) < 2 * g := by omega
  have hr0 := Int.emod_nonneg (x + g) h2g.ne'
  have hr1 := Int.emod_lt_of_pos (x + g) h2g
  exact le_min hr0 (by omega)

lemma hermDist_le {x g : ℤ} (hg : 0 < g) (n : ℤ) : hermDist x g ≤ |x - g * (2 * n + 1)| := by
  have h2g : (0 : ℤ) < 2 * g := by omega
  have hr0 := Int.emod_nonneg (x + g) h2g.ne'
  have hr1 := Int.emod_lt_of_pos (x + g) h2g
  have hq := Int.mul_ediv_add_emod (x + g) (2 * g)
  set r := (x + g) % (2 * g)
  set q := (x + g) / (2 * g)
  have key : x - g * (2 * n + 1) = r + 2 * (g * (q - n - 1)) := by linear_combination -hq
  rw [key, hermDist]
  rcases le_or_gt 0 (q - n - 1) with hm | hm
  · have : 0 ≤ g * (q - n - 1) := mul_nonneg hg.le hm
    rw [abs_of_nonneg (by linarith)]
    exact (min_le_left _ _).trans (by linarith)
  · have : g * (q - n - 1) ≤ -g := by nlinarith
    rw [abs_of_neg (by linarith)]
    exact (min_le_right _ _).trans (by linarith)

/-- The Hermite parameter `a'` of `diag(B, 1)γ` is `gcd(B, c)`. -/
lemma hermite_gcd {γ γ' : SL(2, ℤ)} {B : ℕ} {a' d' : ℤ} (ha : 0 < a') (had : a' * d' = B)
    (h00 : γ' 0 0 * a' = B * γ 0 0) (h10 : γ' 1 0 * a' = γ 1 0) :
    (Int.gcd B (γ 1 0) : ℤ) = a' := by
  have hdet := det_entries γ'
  refine Int.dvd_antisymm (by positivity) ha.le ?_ ?_
  · have h1 := Int.gcd_dvd_left (a := (B : ℤ)) (b := γ 1 0)
    have h2 := Int.gcd_dvd_right (a := (B : ℤ)) (b := γ 1 0)
    have : a' = γ' 1 1 * (B * γ 0 0) - γ' 0 1 * γ 1 0 := by
      rw [← h00, ← h10]; linear_combination (-a') * hdet
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left h1 _) _) (dvd_mul_of_dvd_right h2 _)
  · exact Int.dvd_coe_gcd ⟨d', had.symm⟩ ⟨γ' 1 0, by rw [← h10]; ring⟩

/-- **Decay at every cusp** of `Θ_{(A/2B, 0)}(B·)`: for `Im τ ≥ B`,
`‖Θ_{(A/2B, 0)}(B·γτ)‖ ≤ e⁶ ‖cτ + d‖^{1/2} e^{−π Im τ D²/(4B)}`, `D = hermDist(Aa, gcd(B, c))`. -/
theorem norm_thetaChar_scaled_decay {B : ℕ} (hB : 0 < B) (A : ℤ) (γ : SL(2, ℤ)) (τ : ℍ)
    (hτ : (B : ℝ) ≤ τ.im) :
    ‖thetaChar ((A / (2 * B) : ℝ) : ℂ) ((0 : ℝ) : ℂ) (B * ((γ • τ : ℍ) : ℂ))‖ ≤
      Real.exp 6 * ‖dnm γ τ‖ ^ (1 / 2 : ℝ) *
        Real.exp (-(π * τ.im * (hermDist (A * γ 0 0) (Int.gcd B (γ 1 0)) : ℝ) ^ 2 / (4 * B))) := by
  obtain ⟨γ', a', b', d', ha, hd, had, h00, h01, h10, h11⟩ := exists_hermite γ hB
  obtain ⟨J, -, hlaw⟩ := exists_oddTheta_transform γ'
  obtain ⟨ζ, hζ, hJ⟩ := thetaLaw_multiplier hlaw
  obtain ⟨hs, hdn⟩ := scale_smul_hermite ha hd h00 h01 h10 h11 τ
  have hg := hermite_gcd ha had h00 h10
  set τ' := hermitePt a' b' d' ha hd τ
  have hy : τ'.im = a' * τ.im / d' := im_hermitePt a' b' d' ha hd τ
  have hB' : (B : ℝ) = a' * d' := by exact_mod_cast had.symm
  have ha1 : (1 : ℝ) ≤ a' := by exact_mod_cast ha
  have hd1 : (1 : ℝ) ≤ d' := by exact_mod_cast hd
  have hy0 := τ.im_pos
  have hy1 : (1 : ℝ) ≤ (τ' : ℂ).im := by
    change 1 ≤ τ'.im
    rw [hy, le_div_iff₀ (by linarith)]; nlinarith
  rw [hs, thetaChar_transform_real hlaw, norm_mul, hJ, norm_mul,
    norm_eq_one_of_pow (by norm_num) hζ, one_mul, norm_sqrt_dnm, mul_comm]
  set c1 : ℝ := A / (2 * B) * γ' 0 0 + 0 * γ' 1 0
  have h1 := norm_thetaChar_le_decay c1 ((A / (2 * B) : ℝ) * γ' 0 1 + 0 * γ' 1 1) hy1
  have h2 : ‖dnm γ' τ'‖ ≤ ‖dnm γ τ‖ := by
    rw [hdn, norm_mul, Complex.norm_intCast, abs_of_pos (by exact_mod_cast hd)]
    exact le_mul_of_one_le_left (norm_nonneg _) hd1
  -- the exponent
  have hc1 : c1 = A * γ 0 0 / (2 * a') := by
    have e : (γ' 0 0 : ℝ) * a' = B * γ 0 0 := by exact_mod_cast h00
    simp only [c1]
    field_simp
    rw [hB'] at e ⊢
    have ha0 : (a' : ℝ) ≠ 0 := by positivity
    have hd0 : (d' : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ ha0
    linear_combination (A : ℝ) * a' * e
  set n := ⌊c1⌋
  have hD := hermDist_le (x := A * γ 0 0) (g := a') ha n
  have hD0 := hermDist_nonneg (x := A * γ 0 0) ha
  rw [← hg] at hD hD0
  set D := hermDist (A * γ 0 0) (Int.gcd B (γ 1 0))
  rw [hg] at hD
  have hDr : (D : ℝ) ≤ |(A * γ 0 0 - a' * (2 * n + 1) : ℝ)| := by exact_mod_cast hD
  have hD0r : (0 : ℝ) ≤ D := by exact_mod_cast hD0
  have hsq : (D : ℝ) ^ 2 ≤ (A * γ 0 0 - a' * (2 * n + 1) : ℝ) ^ 2 := by
    rw [← sq_abs (A * γ 0 0 - a' * (2 * n + 1) : ℝ)]
    exact pow_le_pow_left₀ hD0r hDr 2
  have hexp : π * τ.im * (D : ℝ) ^ 2 / (4 * B) ≤ π * (τ' : ℂ).im * (c1 - n - 1 / 2) ^ 2 := by
    change _ ≤ π * τ'.im * _
    have e : π * τ'.im * (c1 - n - 1 / 2) ^ 2 =
        π * τ.im * (A * γ 0 0 - a' * (2 * n + 1) : ℝ) ^ 2 / (4 * B) := by
      rw [hy, hc1, hB']
      field_simp
      ring
    rw [e]
    gcongr
  calc _ ≤ Real.exp 6 * Real.exp (-(π * (τ' : ℂ).im * (c1 - n - 1 / 2) ^ 2)) *
        ‖dnm γ τ‖ ^ (1 / 2 : ℝ) := by
        gcongr
    _ ≤ _ := by
        rw [mul_right_comm]
        gcongr

end QSeries.Modular
