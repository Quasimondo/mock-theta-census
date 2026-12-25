module

public import QSeries.Modular.ThetaBounds
import Mathlib.Tactic

/-!
# Theta functions at `B·γτ`: reduction to `SL₂(ℤ)` and characteristics

* `exists_hermite`: for `γ ∈ SL₂(ℤ)` and `B ≥ 1` there are `γ'' ∈ SL₂(ℤ)` and `a', b', d' ∈ ℤ`
  with `a', d' > 0`, `a'd' = B` and `diag(B, 1) γ = γ'' (a' b'; 0 d')`;
* `scale_smul_hermite`: then `B·(γτ) = γ''τ'` and `cτ + d = d'(c''τ' + d'')` with
  `τ' = (a'τ + b')/d'`, `Im τ' ≥ Im τ / B`;
* `not_int_mul_SL`: `(c, d)γ` is integral only if `(c, d)` is.
-/

@[expose] public section

open Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups Real

noncomputable section

namespace QSeries.Modular

/-- **Hermite decomposition** of `diag(B, 1) γ`. -/
theorem exists_hermite (γ : SL(2, ℤ)) {B : ℕ} (hB : 0 < B) :
    ∃ (γ' : SL(2, ℤ)) (a' b' d' : ℤ), 0 < a' ∧ 0 < d' ∧ a' * d' = B ∧
      γ' 0 0 * a' = B * γ 0 0 ∧ γ' 0 0 * b' + γ' 0 1 * d' = B * γ 0 1 ∧
      γ' 1 0 * a' = γ 1 0 ∧ γ' 1 0 * b' + γ' 1 1 * d' = γ 1 1 := by
  have hdet := det_entries γ
  set p : ℤ := B * γ 0 0
  set r : ℤ := γ 1 0
  set g : ℤ := (Int.gcd p r : ℤ)
  have hg0 : g ≠ 0 := by
    intro h0
    have h1 : Int.gcd p r = 0 := by
      have h0' : ((Int.gcd p r : ℕ) : ℤ) = 0 := h0
      exact_mod_cast h0'
    rw [Int.gcd_eq_zero_iff] at h1
    have hB0 : (B : ℤ) ≠ 0 := by exact_mod_cast hB.ne'
    have : γ 0 0 = 0 := by
      rcases mul_eq_zero.1 h1.1 with h | h
      · exact absurd h hB0
      · exact h
    rw [this, h1.2] at hdet; simp at hdet
  have hgpos : 0 < g := lt_of_le_of_ne (by positivity) (Ne.symm hg0)
  obtain ⟨u0, hu0⟩ := Int.gcd_dvd_left (a := p) (b := r)
  obtain ⟨r0, hr0⟩ := Int.gcd_dvd_right (a := p) (b := r)
  have hbez := Int.gcd_eq_gcd_ab p r
  set x := Int.gcdA p r
  set y := Int.gcdB p r
  have h1 : u0 * x + r0 * y = 1 := by
    apply mul_left_cancel₀ hg0
    have : g = p * x + r * y := hbez
    rw [mul_one]
    calc g * (u0 * x + r0 * y) = (g * u0) * x + (g * r0) * y := by ring
      _ = g := by rw [← hu0, ← hr0]; exact this.symm
  let γ' : SL(2, ℤ) := ⟨!![u0, -y; r0, x], by
    rw [Matrix.det_fin_two_of]; linear_combination h1⟩
  have e00 : γ' 0 0 = u0 := rfl
  have e01 : γ' 0 1 = -y := rfl
  have e10 : γ' 1 0 = r0 := rfl
  have e11 : γ' 1 1 = x := rfl
  set d' := u0 * γ 1 1 - r0 * (B * γ 0 1)
  have hgd : g * d' = B := by
    simp only [d']
    calc g * (u0 * γ 1 1 - r0 * (B * γ 0 1)) = (g * u0) * γ 1 1 - (g * r0) * (B * γ 0 1) := by
          ring
      _ = B := by rw [← hu0, ← hr0]; simp only [p, r]; linear_combination (B : ℤ) * hdet
  have hd' : 0 < d' := by
    have : 0 < g * d' := by rw [hgd]; exact_mod_cast hB
    exact pos_of_mul_pos_right this hgpos.le
  refine ⟨γ', g, x * (B * γ 0 1) + y * γ 1 1, d', hgpos, hd', hgd, ?_, ?_, ?_, ?_⟩
  · rw [e00, mul_comm, ← hu0]
  · rw [e00, e01]; simp only [d']; linear_combination (B * γ 0 1) * h1
  · rw [e10, mul_comm, ← hr0]
  · rw [e10, e11]; simp only [d']; linear_combination (γ 1 1) * h1

/-- `τ' = (a'τ + b')/d'` as a point of `ℍ`. -/
def hermitePt (a' b' d' : ℤ) (ha : 0 < a') (hd : 0 < d') (τ : ℍ) : ℍ :=
  ⟨((a' : ℂ) * τ + b') / d', by
    have : (((a' : ℂ) * τ + b') / d').im = a' * τ.im / d' := by
      simp [Complex.div_im, Complex.normSq]
      field_simp
    rw [this]
    have : (0 : ℝ) < a' := by exact_mod_cast ha
    have : (0 : ℝ) < d' := by exact_mod_cast hd
    have := τ.im_pos
    positivity⟩

lemma coe_hermitePt (a' b' d' : ℤ) (ha : 0 < a') (hd : 0 < d') (τ : ℍ) :
    ((hermitePt a' b' d' ha hd τ : ℍ) : ℂ) = ((a' : ℂ) * τ + b') / d' := rfl

lemma im_hermitePt (a' b' d' : ℤ) (ha : 0 < a') (hd : 0 < d') (τ : ℍ) :
    (hermitePt a' b' d' ha hd τ).im = a' * τ.im / d' := by
  change (((a' : ℂ) * τ + b') / d').im = _
  simp [Complex.div_im, Complex.normSq]
  field_simp

/-- `B·(γτ) = γ''τ'` and `cτ + d = d'(c''τ' + d'')`. -/
theorem scale_smul_hermite {γ γ' : SL(2, ℤ)} {B : ℕ} {a' b' d' : ℤ} (ha : 0 < a') (hd : 0 < d')
    (h00 : γ' 0 0 * a' = B * γ 0 0) (h01 : γ' 0 0 * b' + γ' 0 1 * d' = B * γ 0 1)
    (h10 : γ' 1 0 * a' = γ 1 0) (h11 : γ' 1 0 * b' + γ' 1 1 * d' = γ 1 1) (τ : ℍ) :
    (B : ℂ) * ((γ • τ : ℍ) : ℂ) = ((γ' • hermitePt a' b' d' ha hd τ : ℍ) : ℂ) ∧
      dnm γ τ = d' * dnm γ' (hermitePt a' b' d' ha hd τ) := by
  have hd0 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have c00 : (γ' 0 0 : ℂ) * a' = B * γ 0 0 := by exact_mod_cast h00
  have c01 : (γ' 0 0 : ℂ) * b' + γ' 0 1 * d' = B * γ 0 1 := by exact_mod_cast h01
  have c10 : (γ' 1 0 : ℂ) * a' = γ 1 0 := by exact_mod_cast h10
  have c11 : (γ' 1 0 : ℂ) * b' + γ' 1 1 * d' = γ 1 1 := by exact_mod_cast h11
  have hdnm : dnm γ τ = d' * dnm γ' (hermitePt a' b' d' ha hd τ) := by
    rw [dnm, dnm, coe_hermitePt, ← c10, ← c11]; field_simp; ring
  refine ⟨?_, hdnm⟩
  have hne := dnm_ne_zero γ τ
  have hne' := dnm_ne_zero γ' (hermitePt a' b' d' ha hd τ)
  rw [coe_smul_eq, coe_smul_eq, mul_div_assoc', div_eq_div_iff hne hne', hdnm, coe_hermitePt]
  set D := dnm γ' (((a' : ℂ) * τ + b') / d')
  field_simp
  linear_combination (-D) * ((τ : ℂ) * c00 + c01)

/-- `(c, d)γ` is integral only if `(c, d)` is. -/
lemma not_int_mul_SL (γ : SL(2, ℤ)) {c d : ℝ} (h : ∀ n m : ℤ, ¬ (c = n ∧ d = m)) (n m : ℤ) :
    ¬ (c * γ 0 0 + d * γ 1 0 = n ∧ c * γ 0 1 + d * γ 1 1 = m) := by
  rintro ⟨h1, h2⟩
  have hdet : (γ 0 0 : ℝ) * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by exact_mod_cast det_entries γ
  refine h (n * γ 1 1 - m * γ 1 0) (-n * γ 0 1 + m * γ 0 0) ⟨?_, ?_⟩
  · push_cast; rw [← h1, ← h2]; linear_combination (-c) * hdet
  · push_cast; rw [← h1, ← h2]; linear_combination (-d) * hdet

/-- `Θ_{(c, d)}` transformed by `γ`, with real characteristics. -/
lemma thetaChar_transform_real {γ : SL(2, ℤ)} {J : ℍ → ℂ} (h : ThetaLaw γ J) (c d : ℝ)
    (τ : ℍ) : thetaChar c d ((γ • τ : ℍ) : ℂ) =
      J τ * thetaChar ((c * γ 0 0 + d * γ 1 0 : ℝ) : ℂ) ((c * γ 0 1 + d * γ 1 1 : ℝ) : ℂ) τ := by
  rw [thetaChar_transform_of_law h]; push_cast; rfl

/-- **Growth at the cusps** of `thetaD Θ₁²/(Θ₂² Θ₃)` at `Bτ` (weight 1): for every `γ ∈ SL₂(ℤ)`
the slash `(cτ + d)⁻¹ F(γτ)` is `O(e^{K Im τ})` for `Im τ ≥ B`, if the characteristics of the
denominator are not integral. -/
theorem exists_thetaQuot_cusp_bound {B : ℕ} (hB : 0 < B) (c1 d1 c2 d2 c3 d3 : ℝ)
    (h2 : ∀ n m : ℤ, ¬ (c2 = n ∧ d2 = m)) (h3 : ∀ n m : ℤ, ¬ (c3 = n ∧ d3 = m))
    (γ : SL(2, ℤ)) : ∃ C K : ℝ, ∀ τ : ℍ, (B : ℝ) ≤ τ.im →
      ‖thetaD (B * ((γ • τ : ℍ) : ℂ)) * thetaChar c1 d1 (B * ((γ • τ : ℍ) : ℂ)) ^ 2 /
        (thetaChar c2 d2 (B * ((γ • τ : ℍ) : ℂ)) ^ 2 * thetaChar c3 d3 (B * ((γ • τ : ℍ) : ℂ))) /
        dnm γ τ‖ ≤ C * Real.exp (K * τ.im) := by
  obtain ⟨γ', a', b', d', ha, hd, had, h00, h01, h10, h11⟩ := exists_hermite γ hB
  obtain ⟨J, hJ, hlaw⟩ := exists_oddTheta_transform γ'
  set e : ℝ × ℝ → ℝ × ℝ := fun v ↦ (v.1 * γ' 0 0 + v.2 * γ' 1 0, v.1 * γ' 0 1 + v.2 * γ' 1 1)
  obtain ⟨L2, hL2, hL2'⟩ := exists_norm_thetaChar_ge (e (c2, d2)).1 (e (c2, d2)).2
    (not_int_mul_SL γ' h2)
  obtain ⟨L3, hL3, hL3'⟩ := exists_norm_thetaChar_ge (e (c3, d3)).1 (e (c3, d3)).2
    (not_int_mul_SL γ' h3)
  have hπ := Real.pi_pos
  refine ⟨2 * π * Real.exp 6 * Real.exp 6 ^ 2 / (L2 ^ 2 * L3), 3 * π * B / 4, fun τ hτ ↦ ?_⟩
  obtain ⟨hs, hdn⟩ := scale_smul_hermite ha hd h00 h01 h10 h11 τ
  set τ' := hermitePt a' b' d' ha hd τ
  have hy : τ'.im = a' * τ.im / d' := im_hermitePt a' b' d' ha hd τ
  have hB' : (B : ℝ) = a' * d' := by exact_mod_cast had.symm
  have ha1 : (1 : ℝ) ≤ a' := by exact_mod_cast ha
  have hd1 : (1 : ℝ) ≤ d' := by exact_mod_cast hd
  have hy0 := τ.im_pos
  have hy1 : 1 ≤ τ'.im := by
    rw [hy, le_div_iff₀ (by linarith)]; nlinarith
  have hy2 : τ'.im ≤ B * τ.im := by
    rw [hy, div_le_iff₀ (by linarith), hB']
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ a') hy0.le)
      (by nlinarith : (0 : ℝ) ≤ (d' : ℝ) * d' - 1)]
  have hy1' : (1 : ℝ) ≤ (τ' : ℂ).im := hy1
  rw [hs, hdn, thetaD_transform hlaw, thetaChar_transform_real hlaw,
    thetaChar_transform_real hlaw, thetaChar_transform_real hlaw]
  set T1 := thetaChar ((e (c1, d1)).1 : ℂ) ((e (c1, d1)).2 : ℂ) τ'
  set T2 := thetaChar ((e (c2, d2)).1 : ℂ) ((e (c2, d2)).2 : ℂ) τ'
  set T3 := thetaChar ((e (c3, d3)).1 : ℂ) ((e (c3, d3)).2 : ℂ) τ'
  have b1 : ‖T1‖ ≤ Real.exp 6 := norm_thetaChar_le _ _ hy1'
  have b2 := hL2' τ' hy1'
  have b3 := hL3' τ' hy1'
  have bD : ‖thetaD τ'‖ ≤ 2 * π * Real.exp 6 := norm_thetaD_le hy1'
  have hE : 0 < Real.exp (-(π * (τ' : ℂ).im / 4)) := Real.exp_pos _
  have hT2 : 0 < ‖T2‖ := lt_of_lt_of_le (by positivity) b2
  have hT3 : 0 < ‖T3‖ := lt_of_lt_of_le (by positivity) b3
  have hJ0 := hJ τ'
  have hdn0 := dnm_ne_zero γ' τ'
  have hd0 : (d' : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have hT2' : T2 ≠ 0 := norm_pos_iff.1 hT2
  have hT3' : T3 ≠ 0 := norm_pos_iff.1 hT3
  have hq : dnm γ' τ' * J τ' * thetaD τ' * (J τ' * T1) ^ 2 / ((J τ' * T2) ^ 2 * (J τ' * T3)) /
      (d' * dnm γ' τ') = thetaD τ' * T1 ^ 2 / (T2 ^ 2 * T3) / d' := by
    field_simp
  rw [hq, norm_div, norm_div, norm_mul, norm_mul, norm_pow, norm_pow]
  have hnd : (1 : ℝ) ≤ ‖(d' : ℂ)‖ := by
    rw [Complex.norm_intCast, abs_of_pos (by linarith)]; exact hd1
  have hexp : Real.exp (-(π * (τ' : ℂ).im / 4)) ^ 2 * Real.exp (-(π * (τ' : ℂ).im / 4)) *
      Real.exp (3 * π * B / 4 * τ.im) ≥ 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.one_le_exp
    change 0 ≤ (2 : ℕ) * -(π * τ'.im / 4) + -(π * τ'.im / 4) + 3 * π * B / 4 * τ.im
    push_cast
    nlinarith
  calc ‖thetaD τ'‖ * ‖T1‖ ^ 2 / (‖T2‖ ^ 2 * ‖T3‖) / ‖(d' : ℂ)‖
      ≤ ‖thetaD τ'‖ * ‖T1‖ ^ 2 / (‖T2‖ ^ 2 * ‖T3‖) := by
        apply div_le_self (by positivity) hnd
    _ ≤ 2 * π * Real.exp 6 * Real.exp 6 ^ 2 /
        ((L2 * Real.exp (-(π * (τ' : ℂ).im / 4))) ^ 2 *
          (L3 * Real.exp (-(π * (τ' : ℂ).im / 4)))) := by
        gcongr
    _ ≤ _ := by
        rw [div_le_iff₀ (by positivity)]
        calc 2 * π * Real.exp 6 * Real.exp 6 ^ 2
            ≤ 2 * π * Real.exp 6 * Real.exp 6 ^ 2 * (Real.exp (-(π * (τ' : ℂ).im / 4)) ^ 2 *
              Real.exp (-(π * (τ' : ℂ).im / 4)) * Real.exp (3 * π * B / 4 * τ.im)) :=
              le_mul_of_one_le_right (by positivity) hexp
          _ = _ := by field_simp

end QSeries.Modular
