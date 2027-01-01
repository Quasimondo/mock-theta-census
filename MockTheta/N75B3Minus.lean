module

public import MockTheta.N75B3Expo
public import MockTheta.N71FMinus
import Mathlib.Tactic

/-!
# The sector at `q = −1` of Theorem 231 of v218 with the exponent `x*` (for Theorem 233 of v220)

The proofs of `MockTheta/N71FRem.lean` (`n71_f_K1`, `n71_f_K2`), `MockTheta/N71FMinusPt.lean`
(`n71_f_G3_neg`, `n71_f_G3_high`, `n71_f_D3_mid`), the final bound of `MockTheta/N71F3Hankel.lean`
(`n71_f3_hankel`) and `n71_f_minus` of `MockTheta/N71FMinus.lean`, with every exponent bounded by
`x* = V/16 + 4V/65` (`n75_b3_xs`, the exponents of `MockTheta/N75B3Expo.lean`) instead of
`0.1265`: with `t = t_n`, `J = J(n)`, `Λ = √224`,
`|(t/2π)∫_{−Λ}^{Λ} G₃(σ)dσ − √π(2/√3)^{1/2}Σ_{j<J} β_j𝔅^{½}_j(A₁, n)| ≤ Ct^{−k}e^{x*/t}` for large
`n` (`n75_b3_minus`), given the hypotheses of `n71_f_minus`.
-/

@[expose] public section

open Complex Real Set MeasureTheory
open scoped Interval

noncomputable section

namespace MockTheta.N75

open MockTheta.V189 MockTheta.V210 MockTheta.N60 MockTheta.N71

/-- **The remainder of Lemma P271 (b)** at the cut, `0.4 ≤ σ ≤ 8`. -/
lemma n75_b3_K1 {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J) {σ : ℝ} (h1 : 0.4 ≤ σ) (h2 : σ ≤ 8) :
    ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (nr * t) *
        (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ) ≤
      (1 + 80 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
  have ht := h.pos
  set m := √(1 + σ ^ 2)
  have hm1 : 1 ≤ m := Real.one_le_sqrt.2 (by nlinarith)
  have hm65 : m ≤ √65 := Real.sqrt_le_sqrt (by nlinarith)
  set a := Vcl * σ / (2 * (1 + σ ^ 2))
  set γ := n71_gam σ
  have hγ0 := n71_f_gam_pos σ
  have hγ1 := n71_f_gam_le σ
  rw [n71_f_norm_tau ht, n71_f_norm_expA ht, h.expo a]
  set E := Real.exp ((Vcl / 16 + a) / t)
  have hE0 : 0 < E := Real.exp_pos _
  have hr : 0 < t * m := by positivity
  have h1t := h.one_le_inv
  have h13 : 1 ≤ (1 / t) ^ 3 := one_le_pow₀ h1t
  -- the term `e^{−γ/|τ|}`
  have hG : E * Real.exp (-(γ / (t * m))) ≤ Real.exp (n75_b3_xs / t) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have e : (Vcl / 16 + a) / t + -(γ / (t * m)) = (Vcl / 16 + a - γ / m) / t := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (n75_b3_E4 (by linarith) h2) ht.le
  -- the end `J`
  have hc : t * m / 0.385 = t * (m / 0.385) := by ring
  have hκc : √Vcl / 8 * (m / 0.385) ≤ Real.exp 1 := by
    have := n71_f_kappa_r
    calc √Vcl / 8 * (m / 0.385) ≤ √Vcl / 8 * (√65 / 0.385) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]; exact this
  have hX5 : Vcl / 16 + a + √Vcl / 8 * (Real.log (√Vcl / 8 * (m / 0.385)) - 1) ≤ n75_b3_xs := by
    rw [← mul_div_assoc]; exact n75_b3_E5 h1 h2
  have hfJ : E * (J * n71_f_g (t * m / 0.385) J) ≤
      36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
    rw [hc, n71_f_g]
    exact n71_f_endJ h (by rw [le_div_iff₀ (by norm_num)]; linarith) hκc hX5
  -- the end `x₀ = 0.9γ/r`
  have hJ2 := h.J_half_sq
  have hfx : E * (J * n71_f_g (t * m / 0.385) (min (J : ℝ) (0.9 * γ / (t * m)))) ≤
      36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
    rcases min_choice (J : ℝ) (0.9 * γ / (t * m)) with hm | hm <;> rw [hm]
    · exact hfJ
    have hle : 0.9 * γ / (t * m) ≤ J := hm ▸ min_le_left _ _
    have hx : 1 / 2 ≤ 0.9 * γ / (t * m) := by
      rw [le_div_iff₀ hr]
      have : t * m ≤ 0.004 * 8.07 := by
        have h65 : √(65 : ℝ) ≤ 8.07 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
        exact mul_le_mul h.small (hm65.trans h65) (by linarith) (by norm_num)
      nlinarith
    have hg := n71_f_gamx0 hr (by linarith) hγ1 hx
    have hx2 : (0.9 * γ / (t * m) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 :=
      le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 2) hJ2
    have hJ := h.J_le_inv
    have h0 : 0 ≤ n71_f_g (t * m / 0.385) (0.9 * γ / (t * m)) :=
      (n71_f_g_pos (by positivity) (by positivity)).le
    calc E * (J * n71_f_g (t * m / 0.385) (0.9 * γ / (t * m)))
        ≤ E * ((1 / t) * (Real.exp 3 * (4 * (1 / t) ^ 2) * Real.exp (-(γ / (t * m))))) := by
          gcongr
          exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2
            (by positivity)) (by positivity))
      _ = 4 * Real.exp 3 * (1 / t) ^ 3 * (E * Real.exp (-(γ / (t * m)))) := by ring
      _ ≤ 4 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by gcongr
      _ ≤ 36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by gcongr; norm_num
  -- assembling
  have hMJ := n71_f_MJ_le_max (J := J) hr (by linarith : 0 ≤ γ)
  have hp1 := n71_f_g_pos (p := t * m / 0.385) (x := min (J : ℝ) (0.9 * γ / (t * m)))
    (by positivity) (le_min (Nat.cast_nonneg _) (by positivity))
  have hp2 := n71_f_g_pos (p := t * m / 0.385) (x := (J : ℝ)) (by positivity)
    (Nat.cast_nonneg _)
  have hM : (J : ℝ) * n71_MJ J (t * m) σ ≤
      J * n71_f_g (t * m / 0.385) (min (J : ℝ) (0.9 * γ / (t * m))) +
        J * n71_f_g (t * m / 0.385) J := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hMJ.trans (max_le_add_of_nonneg hp1.le hp2.le))
      (Nat.cast_nonneg _)
  have hX0 : 0 ≤ Real.exp (n75_b3_xs / t) := (Real.exp_pos _).le
  calc E * (Real.exp (-(γ / (t * m))) + J * n71_MJ J (t * m) σ)
      ≤ E * Real.exp (-(γ / (t * m))) +
          (E * (J * n71_f_g (t * m / 0.385) (min (J : ℝ) (0.9 * γ / (t * m)))) +
            E * (J * n71_f_g (t * m / 0.385) J)) := by
        have hEM := mul_le_mul_of_nonneg_left hM hE0.le
        nlinarith
    _ ≤ Real.exp (n75_b3_xs / t) + (36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) +
          36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t)) := by gcongr
    _ ≤ (1 + 80 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
        have he := Real.exp_pos 3
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ (1 / t) ^ 3)) hX0]

/-- **The remainder of Lemma P250** at the cut, `0 ≤ σ ≤ 0.4`. -/
lemma n75_b3_K2 {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J) (B : V211.BD) (hρ : B.ρ = 0.28)
    (hs : B.s1 = 0.2) {κ₀ : ℝ} (hκ₀ : 0.157 ≤ κ₀) {σ : ℝ} (h0 : 0 ≤ σ) (h4 : σ ≤ 0.4) :
    ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (nr * t) *
        (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) + J * B.MJ J (1 / n71_tau t σ).re) ≤
      (1 + 36 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
  have ht := h.pos
  have hϰ : (1 / n71_tau t σ).re = 1 / (t * (1 + σ ^ 2)) := re_inv_tau ht
  rw [hϰ, n71_f_norm_expA ht, h.expo]
  set a := Vcl * σ / (2 * (1 + σ ^ 2))
  set E := Real.exp ((Vcl / 16 + a) / t)
  set ϰ := 1 / (t * (1 + σ ^ 2))
  have hϰ0 : 0 < ϰ := by positivity
  have h1t := h.one_le_inv
  have h13 : 1 ≤ (1 / t) ^ 3 := one_le_pow₀ h1t
  -- the term `e^{−κ₀ϰ}`
  have hG : E * Real.exp (-(κ₀ * ϰ)) ≤ Real.exp (n75_b3_xs / t) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have e : (Vcl / 16 + a) / t + -(κ₀ * ϰ) = (Vcl / 16 + a - κ₀ / (1 + σ ^ 2)) / t := by
      simp only [ϰ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (n75_b3_E7 h0 h4 hκ₀) ht.le
  -- `𝔐_J(ϰ)` is the value at `J`
  have hmin : min (J : ℝ) (0.9 * B.s1 * ϰ) = J := by
    refine min_eq_left ?_
    rw [hs]
    refine h.le.trans ?_
    have e : 0.9 * 0.2 * ϰ = 0.18 / (1 + σ ^ 2) / t := by simp only [ϰ]; field_simp; ring
    rw [e]
    refine div_le_div_of_nonneg_right ?_ ht.le
    rw [le_div_iff₀ (by positivity)]
    nlinarith [n71_f_kappa_hi, n71_f_kappa_lo]
  have hMJ : B.MJ J ϰ ≤ Real.Gamma ((J : ℝ) + 1 / 2) * (t * ((1 + σ ^ 2) / 0.28)) ^ (J : ℝ) := by
    unfold V211.BD.MJ
    rw [hmin]
    refine csSup_le ⟨_, mem_image_of_mem _ ⟨le_rfl, le_rfl⟩⟩ ?_
    rintro y ⟨x, hx, rfl⟩
    have hxJ : x = J := le_antisymm hx.2 hx.1
    subst hxJ
    simp only [hρ]
    have hp : (0 : ℝ) ≤ 0.28 * ϰ := (mul_pos (by norm_num) hϰ0).le
    rw [Real.rpow_neg hp, ← Real.inv_rpow hp]
    apply le_of_eq; congr 2
    simp only [ϰ]; field_simp
  have hκc : √Vcl / 8 * ((1 + σ ^ 2) / 0.28) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    have h1 : (1 + σ ^ 2) / 0.28 ≤ 1.16 / 0.28 := by gcongr; nlinarith
    nlinarith [n71_f_kappa_hi, n71_f_kappa_lo]
  have hX8 : Vcl / 16 + a + √Vcl / 8 * (Real.log (√Vcl / 8 * ((1 + σ ^ 2) / 0.28)) - 1) ≤
      n75_b3_xs := by
    rw [← mul_div_assoc]; exact n75_b3_E8 h0 h4
  have hfJ := n71_f_endJ h (c := (1 + σ ^ 2) / 0.28)
    (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith) hκc hX8
  have hM0 := B.MJ_nonneg (J := J) hϰ0
  calc E * (Real.exp (-(κ₀ * ϰ)) + J * B.MJ J ϰ)
      = E * Real.exp (-(κ₀ * ϰ)) + E * (J * B.MJ J ϰ) := by ring
    _ ≤ Real.exp (n75_b3_xs / t) + E * (J * (Real.Gamma ((J : ℝ) + 1 / 2) *
          (t * ((1 + σ ^ 2) / 0.28)) ^ (J : ℝ))) := by gcongr
    _ ≤ Real.exp (n75_b3_xs / t) + 36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
        gcongr
    _ ≤ (1 + 36 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (n75_b3_xs / t) := by
        have hX0 : 0 ≤ Real.exp (n75_b3_xs / t) := (Real.exp_pos _).le
        nlinarith


lemma n75_b3_absorb {t x : ℝ} (ht : 0 < t) (hx : x ≤ n75_b3_xs) :
    Real.exp (x / t) ≤ Real.exp (n75_b3_xs / t) :=
  Real.exp_le_exp.2 (div_le_div_of_nonneg_right hx ht.le)

/-- `−Λ ≤ σ ≤ 0`: `|G₃| ≤ 4√π|C|t^{−k−1}e^{n75_b3_xs/t}`. -/
lemma n75_b3_G3_neg (h2 : n71_f_H267b2) : ∃ C : ℝ, ∃ k : ℕ, ∃ ε₀ > 0, ∀ (t : ℝ) (n : ℕ) (σ : ℝ),
    0 < t → t ≤ ε₀ → (n : ℝ) * t = Vcl / (16 * t) → -√224 ≤ σ → σ ≤ 0 →
    ‖n60d_G3 t n σ‖ ≤ C * (1 / t) ^ k * Real.exp (n75_b3_xs / t) := by
  obtain ⟨t₀, ht₀, C, k, hC⟩ := h2
  refine ⟨4 * √π * |C|, k + 1, min t₀ (1 / 225), lt_min ht₀ (by norm_num),
    fun t n σ ht htt hnt hσ1 hσ2 ↦ ?_⟩
  have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have ht225 : t ≤ 1 / 225 := htt.trans (min_le_right _ _)
  have hs : t * (1 + σ ^ 2) ≤ 1 := n71_f_sq_le ht (by rw [Real.sq_sqrt] <;> norm_num)
    (abs_le.2 ⟨hσ1, by linarith [Real.sqrt_nonneg 224]⟩) ht225
  have h3 := n71_f_theta3_le ht (by linarith) hs
  have hg := hC t σ ht ht0 hσ1 hσ2
  rw [n60d_G3, norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t : ℂ) * (1 + σ * I))).re = n * t := by simp
  rw [hre, hnt]
  have hg' : ‖gc I ((t : ℂ) * (1 + σ * I))‖ ≤ |C| * (1 / t) ^ k * Real.exp (0.035 / t) := by
    refine hg.trans ?_
    rw [div_eq_mul_one_div C, ← one_div_pow]
    gcongr; exact le_abs_self C
  have hE : Real.exp (0.035 / t) * Real.exp (Vcl / (16 * t)) ≤ Real.exp (n75_b3_xs / t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [show 0.035 / t + Vcl / (16 * t) = (Vcl / 16 + 0.035) / t by field_simp; ring]
    exact div_le_div_of_nonneg_right n75_b3_E2 ht.le
  calc ‖N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I))))‖ * (‖gc I ((t : ℂ) * (1 + σ * I))‖ *
        Real.exp (Vcl / (16 * t)))
      ≤ 4 * √π * (1 / t) * (|C| * (1 / t) ^ k * Real.exp (0.035 / t) *
          Real.exp (Vcl / (16 * t))) := by gcongr
    _ = 4 * √π * |C| * (1 / t) ^ (k + 1) *
          (Real.exp (0.035 / t) * Real.exp (Vcl / (16 * t))) := by ring
    _ ≤ _ := by gcongr

/-- `8 ≤ σ ≤ Λ`: `|G₃| ≤ 4√π(2/√3)^{1/2}(1 + |C|)t^{−1}e^{n75_b3_xs/t}`. -/
lemma n75_b3_G3_high (h1 : n71_f_H267b1) : ∃ C : ℝ, ∃ ε₀ > 0, ∀ (t : ℝ) (n : ℕ) (σ : ℝ),
    0 < t → t ≤ ε₀ → (n : ℝ) * t = Vcl / (16 * t) → 8 ≤ σ → σ ≤ √224 →
    ‖n60d_G3 t n σ‖ ≤ C * (1 / t) ^ 1 * Real.exp (n75_b3_xs / t) := by
  obtain ⟨t₀, ht₀, C, hC⟩ := h1 1 le_rfl
  refine ⟨4 * √π * (√(2 / √3) * (1 + |C|)), min t₀ (1 / 225), lt_min ht₀ (by norm_num),
    fun t n σ ht htt hnt hσ1 hσ2 ↦ ?_⟩
  have ht0 : t ≤ t₀ := htt.trans (min_le_left _ _)
  have ht225 : t ≤ 1 / 225 := htt.trans (min_le_right _ _)
  have hs : t * (1 + σ ^ 2) ≤ 1 := n71_f_sq_le ht (by rw [Real.sq_sqrt] <;> norm_num)
    (by rw [abs_of_nonneg (by linarith)]; exact hσ2) ht225
  have h3 := n71_f_theta3_le ht (by linarith) hs
  obtain ⟨ε, hε, hg⟩ := hC t σ ht ht0 (by linarith) hσ2
  have hτ1 : ‖n71_tau t σ‖ ≤ 1 := by
    rw [n71_f_norm_tau ht]
    have hm : √(1 + σ ^ 2) ≤ 1 / t := by
      rw [Real.sqrt_le_left (by positivity), div_pow, one_pow, le_div_iff₀ (by positivity)]
      nlinarith
    calc t * √(1 + σ ^ 2) ≤ t * (1 / t) := by gcongr
      _ = 1 := by field_simp
  have hgn : ‖gc I ((t : ℂ) * (1 + σ * I))‖ ≤
      √(2 / √3) * (1 + |C|) * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) := by
    have hg' : gc I ((t : ℂ) * (1 + σ * I)) = cexp (V211.A1 / n71_tau t σ) *
        (((√(2 / √3) : ℝ) : ℂ) * (1 + ε)) := by
      rw [show (t : ℂ) * (1 + σ * I) = n71_tau t σ from rfl, hg, n71_f_A1_eq]
      simp [V190.bP_zero]
    rw [hg', norm_mul, norm_mul, n71_f_norm_expA ht, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have : ‖1 + ε‖ ≤ 1 + |C| := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_one, pow_one] at hε ⊢
      have : C * ‖n71_tau t σ‖ ≤ |C| := by
        calc C * ‖n71_tau t σ‖ ≤ |C| * ‖n71_tau t σ‖ := by gcongr; exact le_abs_self C
          _ ≤ |C| * 1 := by gcongr
          _ = |C| := mul_one _
      linarith
    calc Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * (√(2 / √3) * ‖1 + ε‖)
        ≤ Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * (√(2 / √3) * (1 + |C|)) := by gcongr
      _ = _ := by ring
  have ha := n71_f_a_le_dec (σ₁ := 8) (α := 8 / (2 * (1 + 8 ^ 2))) (by norm_num) hσ1 le_rfl
  have hE : Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * Real.exp (Vcl / (16 * t)) ≤
      Real.exp (n75_b3_xs / t) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    rw [show Vcl * σ / (2 * (1 + σ ^ 2)) / t + Vcl / (16 * t) =
      (Vcl / 16 + Vcl * σ / (2 * (1 + σ ^ 2))) / t by field_simp; ring]
    refine div_le_div_of_nonneg_right ?_ ht.le
    have := n75_b3_E3
    have e : Vcl * (8 / (2 * (1 + 8 ^ 2))) = Vcl * 8 / (2 * (1 + 8 ^ 2)) := by ring
    linarith
  rw [n60d_G3, norm_mul, norm_mul, Complex.norm_exp]
  have hre : ((n : ℂ) * ((t : ℂ) * (1 + σ * I))).re = n * t := by simp
  rw [hre, hnt]
  calc ‖N14.n14_phi (cexp (-((t : ℂ) * (1 + σ * I))))‖ * (‖gc I ((t : ℂ) * (1 + σ * I))‖ *
        Real.exp (Vcl / (16 * t)))
      ≤ 4 * √π * (1 / t) * (√(2 / √3) * (1 + |C|) *
          Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * Real.exp (Vcl / (16 * t))) := by gcongr
    _ = 4 * √π * (√(2 / √3) * (1 + |C|)) * (1 / t) ^ 1 *
          (Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * Real.exp (Vcl / (16 * t))) := by ring
    _ ≤ _ := by gcongr

/-- `0 ≤ σ ≤ 8`: `|D₃| ≤ Ct^{−k}e^{n75_b3_xs/t}`. -/
lemma n75_b3_D3_mid (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ ε₀ > 0, ∀ n : ℕ, 1 ≤ n → n71_f_t n ≤ ε₀ → ∀ σ : ℝ, 0 ≤ σ → σ ≤ 8 →
      ‖n60d_D3 (n71_f_J n) (n71_f_t n) n σ‖ ≤
        C * (1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n) := by
  obtain ⟨t₁, ht₁, C₁, k₁, hC₁⟩ := h271
  obtain ⟨K, hK⟩ := h271a
  obtain ⟨B, hρ, hs1, t₂, κ₀, C₂, ht₂, hκ₀, hH⟩ := h250
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  set s := √(2 / √3)
  set Cr := |C₁| * (1 + 80 * Real.exp 3) + |C₂| * (1 + 36 * Real.exp 3)
  have hCr : 0 ≤ Cr := by positivity
  refine ⟨√π * (4 * Cr + 3 * s * (K * (1 + Real.exp 1))), k₁ + 6,
    min (min t₁ t₂) (min 0.004 (1 / 225)), by positivity, fun n hn htn σ hσ0 hσ8 ↦ ?_⟩
  set t := n71_f_t n
  set J := n71_f_J n
  have ht1 : t ≤ t₁ := htn.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ t₂ := htn.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht4 : t ≤ 0.004 := htn.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht225 : t ≤ 1 / 225 := htn.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hc := n71_f_cut_of hn ht4
  have ht := hc.pos
  have h1t := hc.one_le_inv
  have hJ1 := hc.one_le_J
  set τ : ℂ := (t : ℂ) * (1 + σ * I) with hτdef
  have hτ0 : τ ≠ 0 := fun h ↦ by
    have := n60d_line_re (σ := σ) ht; rw [← hτdef, h] at this; simp at this
  have hs : t * (1 + σ ^ 2) ≤ 1 := n71_f_sq_le ht (L := 8) (by norm_num)
    (by rw [abs_of_nonneg hσ0]; exact hσ8) ht225
  obtain ⟨ϑ, hθ, hϑ⟩ := n71_f_theta3 ht hs
  set P := ∑ j ∈ Finset.range J, V190.bP j * τ ^ j
  set S := ((s : ℝ) : ℂ) * cexp (V211.A1 / τ) * P
  set Rm := gc I τ - S
  -- the norms
  have hτn : ‖τ‖ ≤ √65 * t := by
    rw [show τ = n71_tau t σ from rfl, n71_f_norm_tau ht]
    rw [mul_comm]; gcongr; nlinarith
  have hP : ‖P‖ ≤ K * (1 + Real.exp 1) * (1 / t) ^ 2 :=
    n71_f_sum_le_t hK hn (by linarith) hτn
  have hEn : ‖cexp (n * τ)‖ = Real.exp (n * t) := by
    rw [Complex.norm_exp]; congr 1; simp [τ]
  have hnt := hc.nt
  have hX0 : 0 ≤ Real.exp (n75_b3_xs / t) := (Real.exp_pos _).le
  -- the remainder
  have hRm : ‖Rm‖ * Real.exp (n * t) ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (n75_b3_xs / t) := by
    rcases le_total 0.4 σ with h4 | h4
    · have hR := hC₁ t σ J ht ht1 h4 hσ8 hJ1
      have hK1 := n75_b3_K1 hc h4 hσ8
      have hb : 0 ≤ Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) +
          J * n71_MJ J ‖n71_tau t σ‖ σ := by
        have := n71_f_MJ_nonneg (J := J) (r := ‖n71_tau t σ‖) (σ := σ)
          (by rw [n71_f_norm_tau ht]; positivity) (by linarith [n71_f_gam_pos σ])
        positivity
      have hR' : ‖Rm‖ ≤ |C₁| * (1 / t) ^ k₁ * (‖cexp (V211.A1 / n71_tau t σ)‖ *
          (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ)) := by
        refine hR.trans ?_
        rw [div_eq_mul_one_div C₁, ← one_div_pow, mul_assoc]
        gcongr; exact le_abs_self C₁
      calc ‖Rm‖ * Real.exp (n * t) ≤ |C₁| * (1 / t) ^ k₁ * (‖cexp (V211.A1 / n71_tau t σ)‖ *
            Real.exp (n * t) * (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) +
              J * n71_MJ J ‖n71_tau t σ‖ σ)) := by
            have := mul_le_mul_of_nonneg_right hR' (Real.exp_pos (n * t)).le
            refine this.trans (le_of_eq ?_); ring
        _ ≤ |C₁| * (1 / t) ^ k₁ * ((1 + 80 * Real.exp 3) * (1 / t) ^ 3 *
            Real.exp (n75_b3_xs / t)) := by gcongr
        _ = |C₁| * (1 + 80 * Real.exp 3) * (1 / t) ^ (k₁ + 3) * Real.exp (n75_b3_xs / t) := by
            ring
        _ ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (n75_b3_xs / t) := by
            gcongr
            · simp only [Cr]; have : 0 ≤ |C₂| * (1 + 36 * Real.exp 3) := by positivity
              linarith
            · first | omega | exact n71_f_pow_mono h1t (by omega)
    · have hσ15 : σ ≤ √15 := le_trans h4 (by
        rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num)
      have hR := hH t σ J ht ht2 hσ0 hσ15 hJ1
      have hK2 := n75_b3_K2 hc B hρ hs1 hκ₀ hσ0 h4
      have hb : 0 ≤ Real.exp (-(κ₀ * (1 / ((t : ℂ) * (1 + σ * I))).re)) +
          J * B.MJ J (1 / ((t : ℂ) * (1 + σ * I))).re := by
        have := B.MJ_nonneg (J := J) (κ := (1 / ((t : ℂ) * (1 + σ * I))).re)
          (by rw [re_inv_tau ht]; positivity)
        positivity
      rw [show ((t : ℂ) * (1 + σ * I)) = n71_tau t σ from rfl] at hb
      have hR' : ‖Rm‖ ≤ |C₂| * (1 / t) ^ 2 * (‖cexp (V211.A1 / n71_tau t σ)‖ *
          (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) + J * B.MJ J (1 / n71_tau t σ).re)) := by
        refine hR.trans ?_
        rw [div_eq_mul_one_div C₂, ← one_div_pow, mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C₂)
          (by positivity)) (mul_nonneg (norm_nonneg _) hb)
      calc ‖Rm‖ * Real.exp (n * t) ≤ |C₂| * (1 / t) ^ 2 * (‖cexp (V211.A1 / n71_tau t σ)‖ *
            Real.exp (n * t) * (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) +
              J * B.MJ J (1 / n71_tau t σ).re)) := by
            have := mul_le_mul_of_nonneg_right hR' (Real.exp_pos (n * t)).le
            refine this.trans (le_of_eq ?_); ring
        _ ≤ |C₂| * (1 / t) ^ 2 * ((1 + 36 * Real.exp 3) * (1 / t) ^ 3 *
            Real.exp (n75_b3_xs / t)) := by gcongr
        _ = |C₂| * (1 + 36 * Real.exp 3) * (1 / t) ^ 5 * Real.exp (n75_b3_xs / t) := by ring
        _ ≤ Cr * (1 / t) ^ (k₁ + 5) * Real.exp (n75_b3_xs / t) := by
            gcongr
            · simp only [Cr]; have : 0 ≤ |C₁| * (1 + 80 * Real.exp 3) := by positivity
              linarith
            · first | omega | exact n71_f_pow_mono h1t (by omega)
  -- the factor `ϑ`
  have hϑ3 : ‖ϑ‖ ≤ 3 := hϑ.trans (by
    have : Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) ≤ 1 :=
      Real.exp_le_one_iff.2 (by have : 0 < π ^ 2 * (1 / (t * (1 + σ ^ 2))) := by positivity
                                linarith)
    linarith)
  have hϑS : ‖ϑ‖ * ‖S‖ * Real.exp (n * t) ≤
      3 * s * (K * (1 + Real.exp 1)) * (1 / t) ^ 2 * Real.exp (n75_b3_xs / t) := by
    have hSn : ‖S‖ = s * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * ‖P‖ := by
      simp only [S]
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        show τ = n71_tau t σ from rfl, n71_f_norm_expA ht]
    have h9 : 3 * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) *
        Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) ≤ 3 := by
      rw [mul_assoc, ← Real.exp_add]
      have : Vcl * σ / (2 * (1 + σ ^ 2)) / t ≤ π ^ 2 * (1 / (t * (1 + σ ^ 2))) := by
        have := n71_f_E9 hσ8
        rw [div_le_iff₀ ht]
        calc Vcl * σ / (2 * (1 + σ ^ 2)) ≤ π ^ 2 / (1 + σ ^ 2) := this
          _ = π ^ 2 * (1 / (t * (1 + σ ^ 2))) * t := by
            field_simp; first | rfl | exact (div_self ht.ne').symm
      have : Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2)))) +
          Vcl * σ / (2 * (1 + σ ^ 2)) / t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
      linarith
    have hE1 : Real.exp (n * t) ≤ Real.exp (n75_b3_xs / t) := by
      rw [hnt]
      exact Real.exp_le_exp.2 (by rw [show Vcl / (16 * t) = Vcl / 16 / t by ring]
                                  exact div_le_div_of_nonneg_right
                                    (by linarith [n75_b3_E2]) ht.le)
    rw [hSn]
    have hs0 : 0 ≤ s := Real.sqrt_nonneg _
    calc ‖ϑ‖ * (s * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) * ‖P‖) * Real.exp (n * t)
        ≤ 3 * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) *
            (s * Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) *
              (K * (1 + Real.exp 1) * (1 / t) ^ 2)) * Real.exp (n75_b3_xs / t) := by gcongr
      _ = s * (K * (1 + Real.exp 1) * (1 / t) ^ 2) * Real.exp (n75_b3_xs / t) *
            (3 * Real.exp (-(π ^ 2 * (1 / (t * (1 + σ ^ 2))))) *
              Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t)) := by ring
      _ ≤ s * (K * (1 + Real.exp 1) * (1 / t) ^ 2) * Real.exp (n75_b3_xs / t) * 3 := by gcongr
      _ = _ := by ring
  -- the identity for `D₃`
  have hsum : ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j τ =
      cexp (V211.A1 / τ) * cexp (n * τ) * τ ^ (-(1 / 2 : ℂ)) * P := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [n60d_g, n60d_cpow_split hτ0, n71_f_AV_eq, Complex.exp_add]; push_cast; ring
  have hD : n60d_D3 J t n σ = ((√π : ℝ) : ℂ) * τ ^ (-(1 / 2 : ℂ)) * cexp (n * τ) *
      (Rm + ϑ * (S + Rm)) := by
    have hg : gc I τ = S + Rm := by simp only [Rm]; ring
    rw [n60d_D3, n60d_G3, hθ, ← hτdef, hsum, hg]
    simp only [S, n60d_s, s]; ring
  have hcp := n71_f_norm_cpow (σ := σ) ht (by linarith)
  rw [hD, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg
    (Real.sqrt_nonneg _), hEn]
  have hin : ‖Rm + ϑ * (S + Rm)‖ * Real.exp (n * t) ≤
      4 * (‖Rm‖ * Real.exp (n * t)) + ‖ϑ‖ * ‖S‖ * Real.exp (n * t) := by
    have h1 : ‖Rm + ϑ * (S + Rm)‖ ≤ ‖Rm‖ + ‖ϑ‖ * ‖S‖ + 3 * ‖Rm‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      have := norm_add_le S Rm
      nlinarith [norm_nonneg ϑ, norm_nonneg Rm]
    have := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (n * t)).le
    nlinarith [Real.exp_pos (n * t)]
  have hpow : (1 / t) ^ (k₁ + 5) * (1 / t) = (1 / t) ^ (k₁ + 6) := by ring
  have hpow2 : (1 / t) ^ 2 * (1 / t) ≤ (1 / t) ^ (k₁ + 6) := by
    rw [← pow_succ]; exact n71_f_pow_mono h1t (by omega)
  calc √π * ‖τ ^ (-(1 / 2 : ℂ))‖ * Real.exp (n * t) * ‖Rm + ϑ * (S + Rm)‖
      = √π * ‖τ ^ (-(1 / 2 : ℂ))‖ * (‖Rm + ϑ * (S + Rm)‖ * Real.exp (n * t)) := by ring
    _ ≤ √π * (1 / t) * (4 * (Cr * (1 / t) ^ (k₁ + 5) * Real.exp (n75_b3_xs / t)) +
          3 * s * (K * (1 + Real.exp 1)) * (1 / t) ^ 2 * Real.exp (n75_b3_xs / t)) := by
        gcongr
        exact hin.trans (by gcongr)
    _ = √π * (4 * Cr * ((1 / t) ^ (k₁ + 5) * (1 / t)) +
          3 * s * (K * (1 + Real.exp 1)) * ((1 / t) ^ 2 * (1 / t))) *
          Real.exp (n75_b3_xs / t) := by ring
    _ ≤ √π * (4 * Cr * (1 / t) ^ (k₁ + 6) + 3 * s * (K * (1 + Real.exp 1)) *
          (1 / t) ^ (k₁ + 6)) * Real.exp (n75_b3_xs / t) := by
        rw [hpow]; gcongr
    _ = _ := by ring


/-- `E = nt + 4V/(65t) = x*/t`. -/
lemma n75_b3_E_le {n : ℕ} (hn : 1 ≤ n) : n71_f3_E n ≤ n75_b3_xs / n71_f_t n := by
  have ht := n71_f_t_pos hn
  have e : n71_f3_E n = Vcl * (1 / 16 + 4 / 65) / n71_f_t n := by
    rw [n71_f3_E, n71_f_nt hn]; field_simp
  rw [e, n75_b3_xs_eq]

/-- **The cut segment completed to a Hankel contour**, uniformly in the cut `J = J(n)`:
`|(t/2π)Σ_{j<J} β_j∫_0^8 e^{A₁/τ+nτ}τ^{j−1/2}dσ − Σ_{j<J} β_j𝔅^{½}_j(A₁, n)| ≤
C·t^{−k}·e^{n75_b3_xs/t}`, `τ = t(1 + iσ)`, `t = t_n`, `J = J(n) = ⌊√n/2⌋`, `A₁ = iV/2`.

Scope: the coefficient hypothesis is `|β_j| ≤ K·j!·0.385^{−j}` (Lemma P271 (a) of v218); the
contour is the three-piece contour of `N60.n60d_p199_a` with `a = b = t`, `c = 8t`, instead of
the arcs of v218 §5; the constants are `C = K(1 + e)(2e + 1)/(2π)`, `k = 3`, `N = 2`, and the
exponent `n75_b3_xs/t` comes from `E = (V/16 + 4V/65)/t = 0.125892/t`. -/
theorem n75_b3_hankel {K : ℝ}
    (hK : ∀ j : ℕ, ‖V190.bP j‖ ≤ K * j.factorial * (1 / 0.385) ^ j) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n), V190.bP j *
          (∫ σ in (0 : ℝ)..8, N60.n60d_g AV n j ((n71_f_t n : ℂ) * (1 + σ * I))) -
        ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * N60.n60d_B AV n j‖ ≤
      C * (1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n) := by
  have hK0 : 0 ≤ K := by have := (norm_nonneg _).trans (hK 0); simpa using this
  refine ⟨(2 * π)⁻¹ * (2 * Real.exp 1 + 1) * (K * (1 + Real.exp 1)), 3, 2, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  set t := n71_f_t n with htdef
  have ht : 0 < t := n71_f_t_pos hn1
  have ht1 : t ≤ 1 := n71_f_t_le one_pos (by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn1
    nlinarith [Vcl_le])
  set c : ℝ := (2 * π)⁻¹ * (2 * Real.exp 1 + 1)
  have hc : 0 ≤ c := by positivity
  set X : ℝ := Real.exp (n71_f3_E n) / √t
  have e : ((t / (2 * π) : ℝ) : ℂ) * ∑ j ∈ Finset.range (n71_f_J n), V190.bP j *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) -
      ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j =
      ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * (((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) - n60d_B AV n j) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [e]
  have hterm : ∀ j ∈ Finset.range (n71_f_J n),
      ‖V190.bP j * (((t / (2 * π) : ℝ) : ℂ) *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) - n60d_B AV n j)‖ ≤
      c * X * (‖V190.bP j‖ * (√65 * t) ^ j) := by
    intro j hj
    rw [norm_mul]
    have h := n71_f3_one hn ht1 (Finset.mem_range.1 hj).le
    calc ‖V190.bP j‖ * _ ≤ ‖V190.bP j‖ * (c * ((√65 * t) ^ j * Real.exp (n71_f3_E n) / √t)) :=
          by gcongr
      _ = c * X * (‖V190.bP j‖ * (√65 * t) ^ j) := by simp only [X]; ring
  have hS := n71_f3_sum_norm_le_t hK hn1 ht1
  have hX : X ≤ (1 / t) * Real.exp (n75_b3_xs / t) := by
    have h1 : t ≤ √t := by rw [Real.le_sqrt' ht]; nlinarith
    have h2 : 1 / √t ≤ 1 / t := one_div_le_one_div_of_le ht h1
    have h3 := Real.exp_le_exp.2 (n75_b3_E_le hn1)
    calc X = Real.exp (n71_f3_E n) * (1 / √t) := by simp only [X]; ring
      _ ≤ Real.exp (n75_b3_xs / t) * (1 / t) := by gcongr
      _ = _ := by ring
  have hX0 : 0 ≤ X := by positivity
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hterm).trans ?_)
  rw [← Finset.mul_sum]
  calc c * X * ∑ j ∈ Finset.range (n71_f_J n), ‖V190.bP j‖ * (√65 * t) ^ j
      ≤ c * ((1 / t) * Real.exp (n75_b3_xs / t)) * (K * (1 + Real.exp 1) * (1 / t) ^ 2) := by
        gcongr
    _ = _ := by simp only [c]; ring


/-- **The sector at `q = −1`.** -/
theorem n75_b3_minus (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (h1 : n71_f_H267b1) (h2 : n71_f_H267b2) :
    ∃ C : ℝ, ∃ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ‖((n71_f_t n / (2 * π) : ℝ) : ℂ) * (∫ σ in (-√224)..√224, n60d_G3 (n71_f_t n) n σ) -
        ((√π : ℝ) : ℂ) * (n60d_s : ℂ) *
          ∑ j ∈ Finset.range (n71_f_J n), V190.bP j * n60d_B AV n j‖ ≤
        C * (1 / n71_f_t n) ^ k * Real.exp (n75_b3_xs / n71_f_t n) := by
  obtain ⟨C₁, k₁, ε₁, hε₁, hC₁⟩ := n75_b3_G3_neg h2
  obtain ⟨C₃, ε₃, hε₃, hC₃⟩ := n75_b3_G3_high h1
  obtain ⟨C₂, k₂, ε₂, hε₂, hC₂⟩ := n75_b3_D3_mid h271 h271a h250
  obtain ⟨K, hK⟩ := h271a
  obtain ⟨C₄, k₄, N₄, hC₄⟩ := n75_b3_hankel hK
  obtain ⟨N₀, hN₀⟩ := n71_f_eventually_t (lt_min (lt_min hε₁ hε₂) (lt_min hε₃
    (by norm_num : (0 : ℝ) < 1 / 225)))
  set kk := k₁ + k₂ + k₄ + 1
  set Λ := √224
  have hΛ8 : 8 ≤ Λ := Real.le_sqrt_of_sq_le (by norm_num)
  have hΛ16 : Λ ≤ 16 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  refine ⟨16 * |C₁| + 8 * |C₂| + 16 * |C₃| + √π * n60d_s * |C₄|, kk, max N₀ N₄,
    fun n hn ↦ ?_⟩
  obtain ⟨hn1, htε⟩ := hN₀ n (le_of_max_le_left hn)
  have hn4 : N₄ ≤ n := le_of_max_le_right hn
  set t := n71_f_t n
  set J := n71_f_J n
  have ht := n71_f_t_pos hn1
  have ht1 : t ≤ ε₁ := htε.trans ((min_le_left _ _).trans (min_le_left _ _))
  have ht2 : t ≤ ε₂ := htε.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht3 : t ≤ ε₃ := htε.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht225 : t ≤ 1 / 225 := htε.trans ((min_le_right _ _).trans (min_le_right _ _))
  have h1t : 1 ≤ 1 / t := by rw [le_div_iff₀ ht]; linarith
  have hnt := n71_f_nt hn1
  have hX0 : 0 ≤ Real.exp (n75_b3_xs / t) := (Real.exp_pos _).le
  have hpow : ∀ k, k ≤ kk → (1 / t) ^ k ≤ (1 / t) ^ kk := fun k hk ↦ pow_le_pow_right₀ h1t hk
  -- integrability
  have hG := n60d_continuous_G3 ht n
  have hii : ∀ a b, IntervalIntegrable (n60d_G3 t n) volume a b := fun a b ↦
    hG.intervalIntegrable a b
  have hgi : ∀ j a b, IntervalIntegrable (fun σ : ℝ ↦ n60d_g AV n j ((t : ℂ) * (1 + σ * I)))
      volume a b := fun j a b ↦ (n60d_continuous_g_line n j ht).intervalIntegrable a b
  -- the splitting
  set c : ℂ := ((√π : ℝ) : ℂ) * (n60d_s : ℂ)
  have hsplit : (∫ σ in (-Λ)..Λ, n60d_G3 t n σ) = (∫ σ in (-Λ)..0, n60d_G3 t n σ) +
      (∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ) + c * ∑ j ∈ Finset.range J, V190.bP j *
        (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) +
      ∫ σ in (8 : ℝ)..Λ, n60d_G3 t n σ := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hii (-Λ) 0) (hii 0 Λ),
      ← intervalIntegral.integral_add_adjacent_intervals (hii 0 8) (hii 8 Λ)]
    have hG3 : (fun σ ↦ n60d_G3 t n σ) = fun σ ↦ n60d_D3 J t n σ +
        c * ∑ j ∈ Finset.range J, V190.bP j * n60d_g AV n j ((t : ℂ) * (1 + σ * I)) := by
      funext σ; rw [n60d_D3]; ring
    have hsum : (∫ σ in (0 : ℝ)..8, c * ∑ j ∈ Finset.range J, V190.bP j *
        n60d_g AV n j ((t : ℂ) * (1 + σ * I))) = c * ∑ j ∈ Finset.range J, V190.bP j *
          (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I))) := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum
        (fun j _ ↦ (hgi j 0 8).const_mul _)]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [intervalIntegral.integral_const_mul]
    have h08 : (∫ σ in (0 : ℝ)..8, n60d_G3 t n σ) = (∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ) +
        ∫ σ in (0 : ℝ)..8, c * ∑ j ∈ Finset.range J, V190.bP j *
          n60d_g AV n j ((t : ℂ) * (1 + σ * I)) := by
      have hS : IntervalIntegrable (fun σ : ℝ ↦ c * ∑ j ∈ Finset.range J, V190.bP j *
          n60d_g AV n j ((t : ℂ) * (1 + σ * I))) volume 0 8 :=
        Continuous.intervalIntegrable (continuous_const.mul (continuous_finsetSum _ fun j _ ↦
          continuous_const.mul (n60d_continuous_g_line n j ht))) _ _
      rw [← intervalIntegral.integral_add ((n60d_continuous_D3 J ht n).intervalIntegrable _ _)
        hS]
      exact congrArg (fun f ↦ ∫ σ in (0 : ℝ)..8, f σ) hG3
    rw [h08, hsum]
    ring
  -- the four bounds
  have hb1 : ‖∫ σ in (-Λ)..0, n60d_G3 t n σ‖ ≤
      (C₁ * (1 / t) ^ k₁ * Real.exp (n75_b3_xs / t)) * (0 - -Λ) :=
    n71_f_int_le (by linarith) fun σ h h' ↦ hC₁ t n σ ht ht1 hnt h h'
  have hb2 : ‖∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ‖ ≤
      (C₂ * (1 / t) ^ k₂ * Real.exp (n75_b3_xs / t)) * (8 - 0) :=
    n71_f_int_le (by norm_num) fun σ h h' ↦ hC₂ n hn1 ht2 σ h h'
  have hb3 : ‖∫ σ in (8 : ℝ)..Λ, n60d_G3 t n σ‖ ≤
      (C₃ * (1 / t) ^ 1 * Real.exp (n75_b3_xs / t)) * (Λ - 8) :=
    n71_f_int_le hΛ8 fun σ h h' ↦ hC₃ t n σ ht ht3 hnt h h'
  have hb4 := hC₄ n hn4
  have he4 : Real.exp (n75_b3_xs / t) ≤ Real.exp (n75_b3_xs / t) :=
    le_rfl
  have htp : 0 ≤ t / (2 * π) := by positivity
  have htp1 : t / (2 * π) ≤ 1 := by
    rw [div_le_one (by positivity)]; nlinarith [Real.pi_gt_three]
  -- assembling
  set A := ∫ σ in (-Λ)..0, n60d_G3 t n σ
  set D := ∫ σ in (0 : ℝ)..8, n60d_D3 J t n σ
  set H := ∫ σ in (8 : ℝ)..Λ, n60d_G3 t n σ
  set Sg := ∑ j ∈ Finset.range J, V190.bP j *
    (∫ σ in (0 : ℝ)..8, n60d_g AV n j ((t : ℂ) * (1 + σ * I)))
  set SB := ∑ j ∈ Finset.range J, V190.bP j * n60d_B AV n j
  have hid : ((t / (2 * π) : ℝ) : ℂ) * (A + D + c * Sg + H) - c * SB =
      ((t / (2 * π) : ℝ) : ℂ) * (A + D + H) + c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB) := by
    ring
  have hc : ‖c‖ = √π * n60d_s := by
    simp only [c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Complex.norm_real, Real.norm_of_nonneg n60d_s_pos.le]
  rw [hsplit, hid]
  have hY : ‖((t / (2 * π) : ℝ) : ℂ) * (A + D + H)‖ ≤ ‖A‖ + ‖D‖ + ‖H‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg htp]
    calc t / (2 * π) * ‖A + D + H‖ ≤ 1 * ‖A + D + H‖ := by gcongr
      _ ≤ ‖A‖ + ‖D‖ + ‖H‖ := by
        rw [one_mul]; exact (norm_add_le _ _).trans (by gcongr; exact norm_add_le _ _)
  have hA : ‖A‖ ≤ 16 * |C₁| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t) := by
    refine hb1.trans ?_
    have := hpow k₁ (by omega)
    calc C₁ * (1 / t) ^ k₁ * Real.exp (n75_b3_xs / t) * (0 - -Λ)
        ≤ |C₁| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t) * 16 := by
          gcongr <;> first | exact le_abs_self _ | linarith | norm_num | omega
      _ = _ := by ring
  have hD : ‖D‖ ≤ 8 * |C₂| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t) := by
    refine hb2.trans ?_
    have := hpow k₂ (by omega)
    calc C₂ * (1 / t) ^ k₂ * Real.exp (n75_b3_xs / t) * (8 - 0)
        ≤ |C₂| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t) * 8 := by
          gcongr <;> first | exact le_abs_self _ | linarith | norm_num | omega
      _ = _ := by ring
  have hH : ‖H‖ ≤ 16 * |C₃| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t) := by
    refine hb3.trans ?_
    have := hpow 1 (by omega)
    calc C₃ * (1 / t) ^ 1 * Real.exp (n75_b3_xs / t) * (Λ - 8)
        ≤ |C₃| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t) * 16 := by
          gcongr <;> first | exact le_abs_self _ | linarith | norm_num | omega
      _ = _ := by ring
  have hS : ‖c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB)‖ ≤
      √π * n60d_s * |C₄| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t) := by
    rw [norm_mul, hc]
    have := hpow k₄ (by omega)
    have hs0 : 0 ≤ √π * n60d_s := mul_nonneg (Real.sqrt_nonneg _) n60d_s_pos.le
    calc √π * n60d_s * ‖((t / (2 * π) : ℝ) : ℂ) * Sg - SB‖
        ≤ √π * n60d_s * (C₄ * (1 / t) ^ k₄ * Real.exp (n75_b3_xs / t)) := by gcongr
      _ ≤ √π * n60d_s * (|C₄| * (1 / t) ^ kk * Real.exp (n75_b3_xs / t)) := by
          gcongr; exact le_abs_self C₄
      _ = _ := by ring
  calc ‖((t / (2 * π) : ℝ) : ℂ) * (A + D + H) + c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB)‖
      ≤ ‖((t / (2 * π) : ℝ) : ℂ) * (A + D + H)‖ +
          ‖c * (((t / (2 * π) : ℝ) : ℂ) * Sg - SB)‖ := norm_add_le _ _
    _ ≤ _ := by nlinarith

end MockTheta.N75
