module

public import MockTheta.N75MP172d
import Mathlib.Tactic

/-!
# v178 Lemma P172 (c): `|D_r(k)| ≤ (C/t^p)·e^{R(U⁺; Θ)/(N²t)}`

`R(U; Θ) = π²/6 − Re Li₂(e^{−U−iΘ})` (`n75_R`), `U = N²tκ`, `Θ = N²t|τ|`, for `κ ≥ −J − ½`.
-/

@[expose] public section

open Complex Finset Filter Topology
open scoped Real

noncomputable section

namespace MockTheta.N75

open QSeries.Analytic MockTheta.N57 MockTheta.V189

variable {M : ℕ} {ζ : ℂ}

lemma n75_m_norm_w (M : ℕ) (t : ℝ) (k : ℂ) :
    ‖cexp (-(2 * M * t * k))‖ = Real.exp (-(2 * M * t * k.re)) := by
  rw [Complex.norm_exp]; congr 1; simp

lemma n75_m_norm_x (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (t : ℝ) (k : ℂ) (n : ℕ) :
    ‖-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ n)‖ =
      Real.exp (-(2 * M * t * k.re) - t * n) := by
  rw [norm_neg, norm_mul, n75_m_norm_w, norm_pow, n75_m_norm_q hζ hM, ← Real.exp_nat_mul,
    ← Real.exp_add]
  congr 1; ring

/-- `(xq^{n₀})^N = e^{−N²tk − Ntn₁}` with `x = −e^{−Ntk}q^{r+1}`, `n₁ = r + 1 + n₀`. -/
lemma n75_m_aN (hζ : IsPrimitiveRoot ζ (2 * M)) (t : ℝ) (k : ℂ) (n₁ : ℕ) :
    (-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ n₁)) ^ (2 * M) =
      cexp (-(((2 * M : ℝ) ^ 2 * t * k.re + 2 * M * t * n₁ : ℝ) : ℂ) -
        (((2 * M : ℝ) ^ 2 * t * k.im : ℝ) : ℂ) * I) := by
  have hz : ζ ^ (n₁ * (2 * M)) = 1 := by rw [mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  rw [Even.neg_pow ⟨M, by ring⟩, mul_pow, ← pow_mul, mul_pow, hz, one_mul,
    ← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  conv_lhs => rw [← Complex.re_add_im k]
  push_cast
  ring

/-- **Lemma P172 (c).** For `κ ≥ −J − ½`: `|D_r(k)| ≤ (C/t^p)·e^{R(U⁺; Θ)/(N²t)}`. -/
theorem n75_m_P172c (hζ : IsPrimitiveRoot ζ (2 * M)) (hM : 0 < M) (J : ℕ) :
    ∃ C : ℝ, ∃ p : ℕ, 0 < C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ r : ℕ, r < 2 * M → ∀ k : ℂ,
      -(J : ℝ) - 1 / 2 ≤ k.re →
      ‖n75_m_D M ζ t r k‖ ≤ C / t ^ p * Real.exp (n75_R (max ((2 * M : ℝ) ^ 2 * t * k.re) 0)
        ((2 * M : ℝ) ^ 2 * t * |k.im|) / ((2 * M : ℝ) ^ 2 * t)) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  set n₀ : ℕ := 2 * M * (J + 1) with hn₀
  set X : ℝ := Real.exp (2 * M * (J + 1)) with hX
  set F₀ : ℝ := (1 + X) ^ n₀ with hF₀
  set c : ℝ := 2 * M * (2 * M + n₀) with hc
  have hc1 : 1 ≤ c := by
    have : (0 : ℝ) ≤ n₀ := n₀.cast_nonneg
    rw [hc]; nlinarith
  set C' := rootGapConst (2 * M) with hC'
  have hC'0 : 0 ≤ C' := rootGapConst_nonneg _
  set K₁ : ℝ := c / (2 * M : ℝ) ^ 2 + 2 * (1 + C') with hK₁
  set K₀ : ℝ := c / (2 * M : ℝ) ^ 2 * (1 + c / 2) + 2 * (1 + C') * Real.log 2 with hK₀
  obtain ⟨Cp, p, hCp, hpow⟩ := n75_m_pow (K₀ := K₀) (K₁ := K₁) (by positivity)
  refine ⟨F₀ * Cp, p, by positivity, fun t ht ht1 r hr k hk ↦ ?_⟩
  set κ := k.re with hκ
  set τ := k.im with hτ
  have hN2t0 : 0 < (2 * M : ℝ) ^ 2 * t := by positivity
  -- the finite part
  have hxle : ‖-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1))‖ ≤ X := by
    rw [n75_m_norm_x hζ hM, hX]
    refine Real.exp_le_exp.2 ?_
    have h1 : -(2 * M * t * κ) ≤ 2 * M * t * (J + 1 / 2) := by
      have : 0 ≤ 2 * M * t * (κ + J + 1 / 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h2 : 2 * M * t * (J + 1 / 2) ≤ 2 * M * (J + 1) := by
      have : (0 : ℝ) ≤ J := J.cast_nonneg
      have := mul_le_mul_of_nonneg_left ht1 (show (0 : ℝ) ≤ 2 * M * (J + 1 / 2) by positivity)
      nlinarith
    have : 0 ≤ t * ((r + 1 : ℕ) : ℝ) := by positivity
    linarith
  have hfin : ‖qPochhammer (-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)))
      (ζ * cexp (-(t : ℂ))) n₀‖ ≤ F₀ :=
    (n75_m_norm_poch_le (by rw [n75_m_norm_q hζ hM]; exact Real.exp_le_one_iff.2 (by linarith))
      n₀).trans (pow_le_pow_left₀ (by positivity) (by linarith) n₀)
  -- the tail
  have hmerge : -(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)) *
      (ζ * cexp (-(t : ℂ))) ^ n₀ = -(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1 + n₀))
      := by rw [pow_add]; ring
  have ha : ‖-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)) *
      (ζ * cexp (-(t : ℂ))) ^ n₀‖ ≤ Real.exp (-t) := by
    rw [hmerge, n75_m_norm_x hζ hM]
    refine Real.exp_le_exp.2 ?_
    have h1 : -(2 * M * t * κ) ≤ 2 * M * t * (J + 1 / 2) := by
      have : 0 ≤ 2 * M * t * (κ + J + 1 / 2) := mul_nonneg (by positivity) (by linarith)
      linarith
    have h2 : ((r + 1 + n₀ : ℕ) : ℝ) ≥ 1 + 2 * M * (J + 1) := by
      rw [hn₀]; push_cast; linarith [r.cast_nonneg (α := ℝ)]
    have h3 : t * (1 + 2 * M * (J + 1)) ≤ t * ((r + 1 + n₀ : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left h2 ht.le
    have h4 : 0 ≤ t * M := by positivity
    nlinarith
  have hD := n75_m_D_le hζ hM ht ht1 r k n₀ ha
  rw [hmerge, n75_m_aN hζ, n75_m_re_li2_abs, abs_mul, abs_of_pos (by positivity :
    (0 : ℝ) < (2 * M : ℝ) ^ 2 * t), ← hC'] at hD
  -- the shift of `U`
  set U' : ℝ := (2 * M : ℝ) ^ 2 * t * κ + 2 * M * t * ((r + 1 + n₀ : ℕ) : ℝ) with hU'
  set Up : ℝ := max ((2 * M : ℝ) ^ 2 * t * κ) 0 with hUp
  set Θ : ℝ := (2 * M : ℝ) ^ 2 * t * |τ| with hΘ
  have hn₁ : ((r + 1 + n₀ : ℕ) : ℝ) ≤ 2 * M + n₀ := by
    have : r + 1 ≤ 2 * M := hr
    exact_mod_cast (by omega : r + 1 + n₀ ≤ 2 * M + n₀)
  have hn₁' : (1 : ℝ) + 2 * M * (J + 1) ≤ ((r + 1 + n₀ : ℕ) : ℝ) := by
    rw [hn₀]; push_cast; linarith [r.cast_nonneg (α := ℝ)]
  have hUp0 : 0 ≤ Up := le_max_right _ _
  have hUpU : Up ≤ U' := by
    refine max_le ?_ ?_
    · have : 0 ≤ 2 * M * t * ((r + 1 + n₀ : ℕ) : ℝ) := by positivity
      linarith
    · have h0 : 0 ≤ (2 * M : ℝ) ^ 2 * t * (κ + J + 1 / 2) :=
        mul_nonneg (by positivity) (by linarith)
      have h2 : (2 * M : ℝ) ^ 2 * t * (J + 1 / 2) ≤ 2 * M * t * (1 + 2 * M * (J + 1)) := by
        have : (0 : ℝ) ≤ J := J.cast_nonneg
        have : 0 ≤ 2 * M * t * (1 + M) := by positivity
        nlinarith
      have h3 : 2 * M * t * (1 + 2 * M * (J + 1)) ≤ 2 * M * t * ((r + 1 + n₀ : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_left hn₁' (by positivity)
      nlinarith
  have hUc : U' - Up ≤ c * t := by
    have h1 : (2 * M : ℝ) ^ 2 * t * κ ≤ Up := le_max_left _ _
    have h2 : 2 * M * t * ((r + 1 + n₀ : ℕ) : ℝ) ≤ 2 * M * t * (2 * M + n₀) :=
      mul_le_mul_of_nonneg_left hn₁ (by positivity)
    have e : c * t = 2 * M * t * (2 * M + n₀) := by rw [hc]; ring
    rw [e]; linarith
  have hsh := n75_m_li2_shift hUp0 hUpU Θ
  have hAm := n75_m_A_mono (by linarith) hUc
  have hAs := n75_m_A_small hc1 (by positivity : (0 : ℝ) < 2 * M) ht ht1
  have hR : n75_R Up Θ = π ^ 2 / 6 - (li2 (cexp (-(Up : ℂ) - (Θ : ℂ) * I))).re := by
    rw [n75_R, n75_m_Li2_eq]
  rw [hR]
  set L1 := (li2 (cexp (-(U' : ℂ) - (Θ : ℂ) * I))).re with hL1
  set L2 := (li2 (cexp (-(Up : ℂ) - (Θ : ℂ) * I))).re with hL2
  set Q := ‖qPochhammer (-(cexp (-(2 * M * t * k)) * (ζ * cexp (-(t : ℂ))) ^ (r + 1)))
        (ζ * cexp (-(t : ℂ))) n₀‖ with hQ
  clear_value L1 L2 Q
  have hlog2 : Real.log (2 / t) = Real.log 2 + Real.log (1 / t) := by
    rw [div_eq_mul_one_div 2 t, Real.log_mul (by norm_num) (by positivity)]
  have hexp : (π ^ 2 / 6 - L1) / ((2 * M : ℝ) ^ 2 * t) + 2 * (1 + C') * Real.log (2 / t) ≤
      (π ^ 2 / 6 - L2) / ((2 * M : ℝ) ^ 2 * t) + (K₀ + K₁ * Real.log (1 / t)) := by
    have h1 : (π ^ 2 / 6 - L1) / ((2 * M : ℝ) ^ 2 * t) ≤ (π ^ 2 / 6 - L2) / ((2 * M : ℝ) ^ 2 * t) +
        n57c_A (c * t) / ((2 * M : ℝ) ^ 2 * t) := by
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hN2t0.le
    rw [hlog2, hK₀, hK₁]
    have e : (π ^ 2 / 6 - L2) / ((2 * M : ℝ) ^ 2 * t) + (c / (2 * M : ℝ) ^ 2 * (1 + c / 2) +
        2 * (1 + C') * Real.log 2 + (c / (2 * M : ℝ) ^ 2 + 2 * (1 + C')) * Real.log (1 / t)) =
        (π ^ 2 / 6 - L2) / ((2 * M : ℝ) ^ 2 * t) + (c / (2 * M : ℝ) ^ 2 * (1 + c / 2) +
          c / (2 * M : ℝ) ^ 2 * Real.log (1 / t)) +
        2 * (1 + C') * (Real.log 2 + Real.log (1 / t)) := by ring
    rw [e]
    linarith
  refine hD.trans ?_
  calc Q * Real.exp ((π ^ 2 / 6 - L1) / ((2 * M : ℝ) ^ 2 * t) + 2 * (1 + C') * Real.log (2 / t))
      ≤ F₀ * (Real.exp ((π ^ 2 / 6 - L2) / ((2 * M : ℝ) ^ 2 * t)) *
          Real.exp (K₀ + K₁ * Real.log (1 / t))) := by
        rw [← Real.exp_add]
        exact mul_le_mul hfin (Real.exp_le_exp.2 hexp) (Real.exp_pos _).le (by positivity)
    _ ≤ F₀ * (Real.exp ((π ^ 2 / 6 - L2) / ((2 * M : ℝ) ^ 2 * t)) * (Cp / t ^ p)) := by
        gcongr; exact hpow t ht ht1
    _ = _ := by ring

end MockTheta.N75
