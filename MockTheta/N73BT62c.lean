module

public import MockTheta.N73BT52
public import MockTheta.N73BT62
import Mathlib.Tactic

/-!
# v71 Theorem 62 (c), first part: `𝔪(−e^{−ε})` near `R = −1`

From Lemma P35 (ii) at `u = iε/π` (`τ = −iε/π`): `R = e^{−ε}`, `P = e^{−π²/ε}`,
`c(u)(R/P)^{1/8} = (π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}`, `|N₂| ≤ 1` and `𝔪(q) = ¼ + O(q)`
(`n73b_t62c_frakm_sub`: `|𝔪(q) − ¼| ≤ 6|q|` for `0 < |q| ≤ 1/3`).
-/

@[expose] public section

open Complex
open scoped Real QTheory

noncomputable section

namespace MockTheta.N73

open MockTheta.N14 MockTheta.N27 MockTheta.N55 QSeries.Modular

/-- `|𝔪(q) − ¼| ≤ 6|q|` for `0 < |q| ≤ 1/3`. -/
theorem n73b_t62c_frakm_sub {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ ≤ 1 / 3) :
    ‖n14_frakm q - 1 / 4‖ ≤ 6 * ‖q‖ := by
  set x := ‖q‖ with hx
  have hx0 : 0 ≤ x := norm_nonneg _
  have hx1 : x < 1 := by linarith
  have hq1 : ‖q‖ < 1 := hx1
  have hpow : ∀ n : ℕ, x ^ (n + 1) ≤ 1 / 3 := fun n ↦
    (pow_le_of_le_one hx0 hx1.le (by omega)).trans hq
  have hgeo : HasSum (fun n : ℕ ↦ x ^ (n + 1)) (x / (1 - x)) := by
    have := (hasSum_geometric_of_lt_one hx0 hx1).mul_left x
    simpa [pow_succ', div_eq_mul_inv] using this
  set S := ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) / (1 + q ^ (n + 1)) with hS
  set T := ∑' n : ℕ, q ^ ((n + 1) * (n + 2) / 2) with hT
  have hle : ∀ n : ℕ, ‖q ^ ((n + 1) * (n + 2) / 2)‖ ≤ x ^ (n + 1) := fun n ↦ by
    rw [norm_pow]
    refine pow_le_pow_of_le_one hx0 hx1.le ?_
    have := n73b_t62_tri_le (n + 1)
    simpa [add_assoc] using this
  have hSb : ‖S‖ ≤ 3 / 2 * (x / (1 - x)) := by
    refine tsum_of_norm_bounded (hgeo.mul_left (3 / 2)) fun n ↦ ?_
    have hd : 2 / 3 ≤ ‖1 + q ^ (n + 1)‖ := by
      have := norm_sub_norm_le (1 : ℂ) (-(q ^ (n + 1)))
      rw [norm_one, norm_neg, norm_pow, sub_neg_eq_add] at this
      linarith [hpow n]
    rw [norm_div, div_le_iff₀ (by linarith)]
    nlinarith [hle n, pow_nonneg hx0 (n + 1)]
  have hTb : ‖T‖ ≤ x / (1 - x) := tsum_of_norm_bounded hgeo hle
  have hsP : Summable fun n : ℕ ↦ q ^ (n * (n + 1) / 2) := by
    refine Summable.of_norm_bounded (summable_geometric_of_lt_one hx0 hx1) fun n ↦ ?_
    rw [norm_pow]
    exact pow_le_pow_of_le_one hx0 hx1.le (n73b_t62_tri_le n)
  have hP : ramPsi q = 1 + T := by
    rw [ramPsi, ← QSeries.AppellLerch.tsum_psi_eq_qPochhammerInf_div two_ne_zero hq1,
      hsP.tsum_eq_zero_add]
    simp [hT, add_assoc]
  have hm : n14_frakm q = (1 + 4 * S) / (4 * (1 + T)) := by
    rw [n14_frakm_eq hq0 hq1, ← hP, ramPsi_eq hq1]; ring
  have hxx : x / (1 - x) ≤ 3 / 2 * x := by
    rw [div_le_iff₀ (by linarith)]; nlinarith
  have hT1 : 1 / 2 ≤ ‖1 + T‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-T)
    rw [norm_one, norm_neg, sub_neg_eq_add] at this
    linarith
  have hT0 : (1 + T) ≠ 0 := by
    intro h; rw [h, norm_zero] at hT1; norm_num at hT1
  have e : n14_frakm q - 1 / 4 = (4 * S - T) / (4 * (1 + T)) := by
    rw [hm]; field_simp; ring
  rw [e, norm_div, norm_mul, div_le_iff₀ (mul_pos (by norm_num) (by linarith))]
  have h4 : ‖(4 : ℂ)‖ = 4 := by norm_num
  rw [h4]
  calc ‖4 * S - T‖ ≤ 4 * ‖S‖ + ‖T‖ := by
        refine (norm_sub_le _ _).trans ?_; rw [norm_mul, h4]
    _ ≤ 6 * x * (4 * (1 / 2)) := by nlinarith
    _ ≤ 6 * x * (4 * ‖1 + T‖) := by gcongr

lemma n73b_t62c_args {ε : ℝ} (hε : 0 < ε) :
    let τ : ℂ := -(I * ((ε / π : ℝ) : ℂ))
    τ.im < 0 ∧ n27_R τ = (Real.exp (-ε) : ℂ) ∧ n27_P τ = (Real.exp (-(π ^ 2 / ε)) : ℂ) ∧
      cexp (-(π * I * τ / 8)) = (Real.exp (-ε / 8) : ℂ) ∧
      (I * τ) ^ (-(1 / 2) : ℂ) = (√(π / ε) : ℝ) ∧
      cexp (-(π * I * (τ + 1 / τ) / 8)) = (Real.exp (-ε / 8) * Real.exp (π ^ 2 / (8 * ε)) : ℝ) := by
  intro τ
  have hπ : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hε0 : (ε : ℂ) ≠ 0 := by exact_mod_cast hε.ne'
  have hI2 : I ^ 2 = -1 := I_sq
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [τ, neg_im, mul_im, I_re, ofReal_im, mul_zero, I_im, ofReal_re, one_mul, zero_add]
    have := div_pos hε Real.pi_pos
    linarith
  · rw [n27_R, ofReal_exp]; congr 1
    simp only [τ]; push_cast; field_simp
    first | done | linear_combination hI2
  · rw [n27_P, ofReal_exp]; congr 1
    simp only [τ]; push_cast
    have hI : I ≠ 0 := I_ne_zero
    field_simp
  · rw [ofReal_exp]; congr 1
    simp only [τ]; push_cast; field_simp
    first | done | linear_combination hI2
  · have e : I * τ = ((ε / π : ℝ) : ℂ) := by
      simp only [τ]; rw [mul_neg, ← mul_assoc, ← sq, hI2]; ring
    rw [e, show (-(1 / 2) : ℂ) = ((-(1 / 2) : ℝ) : ℂ) by push_cast; ring,
      ← ofReal_cpow (div_pos hε Real.pi_pos).le]
    congr 1
    rw [Real.sqrt_eq_rpow, Real.rpow_neg (div_pos hε Real.pi_pos).le,
      ← Real.inv_rpow (div_pos hε Real.pi_pos).le, inv_div]
  · rw [ofReal_mul, ofReal_exp, ofReal_exp, ← Complex.exp_add]; congr 1
    simp only [τ]; push_cast
    have hI : I ≠ 0 := I_ne_zero
    field_simp
    first | done | linear_combination (ε:ℂ) ^ 2 * hI2

/-- **Theorem 62 (c), first part** of v71: for `0 < ε ≤ ε₀`,
`𝔪(−e^{−ε}) = −¼(π/ε)^{1/2}e^{−ε/8}e^{π²/(8ε)}·(1 + δ)` with `|δ| ≤ C·e^{−π²/(8ε)}`.

Scope: for every `ε₀ ∈ (0, 4]` there is such a `C` (the text takes some `ε₀`); `δ` is a complex
number (the value is real, which is not restated). The proof is the text's: Lemma P35 (ii) and (i)
at `u = iε/π` (`n73b_lemmaP35`, from Theorem 51) and `𝔪(−P) = ¼ + O(P)`, `P = e^{−π²/ε}`.
[formalises: v71 Theorem 62 (first part of c)] -/
theorem n73b_theorem62_c1 {ε₀ : ℝ} (hε₀ : ε₀ ≤ 4) :
    ∃ C > (0 : ℝ), ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ δ : ℂ,
      n14_frakm (-(Real.exp (-ε) : ℂ)) =
        -(1 / 4) * ((√(π / ε) * Real.exp (-ε / 8) * Real.exp (π ^ 2 / (8 * ε)) : ℝ) : ℂ) *
          (1 + δ) ∧ ‖δ‖ ≤ C * Real.exp (-(π ^ 2 / (8 * ε))) := by
  refine ⟨32, by norm_num, fun ε hε hεε ↦ ?_⟩
  obtain ⟨hτ, hR, hP, ha, hc, hK⟩ := n73b_t62c_args hε
  set τ : ℂ := -(I * ((ε / π : ℝ) : ℂ))
  have h2 := (n73b_lemmaP35.2.1) τ hτ
  have hN := n73b_lemmaP35.1 (-τ) (by rw [neg_im]; linarith)
  set K : ℝ := √(π / ε) * Real.exp (-ε / 8) * Real.exp (π ^ 2 / (8 * ε)) with hKdef
  have hsq : 1 / 2 ≤ √(π / ε) := by
    rw [show (1 / 2 : ℝ) = √(1 / 4) by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    refine Real.sqrt_le_sqrt ?_
    rw [le_div_iff₀ hε]; nlinarith [Real.pi_gt_three]
  have hK0 : 0 < K := by positivity
  have hKc : (K : ℂ) ≠ 0 := by exact_mod_cast hK0.ne'
  have hPpos : 0 < Real.exp (-(π ^ 2 / ε)) := Real.exp_pos _
  have hP3 : Real.exp (-(π ^ 2 / ε)) ≤ 1 / 3 := by
    have h1 : Real.exp (-(π ^ 2 / ε)) ≤ Real.exp (-(12 / 5)) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [le_div_iff₀ hε]; nlinarith [Real.pi_gt_d2]
    have h2 : 3 ≤ Real.exp (12 / 5) := by linarith [Real.add_one_le_exp (12 / 5 : ℝ)]
    rw [Real.exp_neg (12 / 5)] at h1
    calc _ ≤ (Real.exp (12 / 5))⁻¹ := h1
      _ ≤ 1 / 3 := by rw [one_div]; exact inv_anti₀ (by norm_num) h2
  have hPm := n73b_t62c_frakm_sub (q := -(Real.exp (-(π ^ 2 / ε)) : ℂ))
    (by simp)
    (by rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hPpos.le]; exact hP3)
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hPpos.le] at hPm
  have h2' := h2
  rw [hR, hP, ha, hc, hK] at h2'
  have hKK : ((√(π / ε) : ℝ) : ℂ) * ((Real.exp (-ε / 8) * Real.exp (π ^ 2 / (8 * ε)) : ℝ) : ℂ) =
      (K : ℂ) := by rw [hKdef]; push_cast; ring
  rw [hKK] at h2'
  generalize n14_frakm (-(Real.exp (-ε) : ℂ)) = m at h2' ⊢
  generalize n14_frakm (-(Real.exp (-(π ^ 2 / ε)) : ℂ)) = Pm at h2' hPm
  generalize n55b_N2 (-τ) = N at h2' hN
  have hm : m = (Real.exp (-ε / 8) : ℂ) * N - (K : ℂ) * Pm := h2'
  refine ⟨-4 * m / K - 1, ?_, ?_⟩
  · field_simp; ring
  · have hδ : -4 * m / K - 1 = -4 * ((Real.exp (-ε / 8) : ℂ) / K) * N + 4 * (Pm - 1 / 4) := by
      rw [hm]; field_simp; ring
    have hPe : Real.exp (-(π ^ 2 / ε)) ≤ Real.exp (-(π ^ 2 / (8 * ε))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [div_le_div_iff₀ (by positivity) hε]; nlinarith [Real.pi_pos, sq_nonneg π]
    have haK : ‖(Real.exp (-ε / 8) : ℂ) / K‖ ≤ 2 * Real.exp (-(π ^ 2 / (8 * ε))) := by
      rw [norm_div, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg hK0.le, div_le_iff₀ hK0, hKdef]
      have e : Real.exp (-(π ^ 2 / (8 * ε))) * Real.exp (π ^ 2 / (8 * ε)) = 1 := by
        rw [← Real.exp_add]; simp
      have := Real.exp_pos (-ε / 8)
      calc Real.exp (-ε / 8) ≤ 2 * √(π / ε) * Real.exp (-ε / 8) := by nlinarith
        _ = 2 * Real.exp (-(π ^ 2 / (8 * ε))) *
            (√(π / ε) * Real.exp (-ε / 8) * Real.exp (π ^ 2 / (8 * ε))) := by
          linear_combination (-(2 * √(π / ε) * Real.exp (-ε / 8))) * e
    rw [hδ]
    calc ‖-4 * ((Real.exp (-ε / 8) : ℂ) / K) * N + 4 * (Pm - 1 / 4)‖
        ≤ 4 * ‖(Real.exp (-ε / 8) : ℂ) / K‖ * ‖N‖ + 4 * ‖Pm - 1 / 4‖ := by
          refine (norm_add_le _ _).trans ?_
          simp only [norm_mul, norm_neg]; norm_num
      _ ≤ 4 * (2 * Real.exp (-(π ^ 2 / (8 * ε)))) * 1 +
            4 * (6 * Real.exp (-(π ^ 2 / (8 * ε)))) := by
          gcongr
          · exact hPm.trans (by linarith)
      _ = 32 * Real.exp (-(π ^ 2 / (8 * ε))) := by ring

end MockTheta.N73
