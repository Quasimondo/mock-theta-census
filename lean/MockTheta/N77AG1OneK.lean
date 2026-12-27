module

public import MockTheta.N71FRem
public import MockTheta.N76FP305
public import MockTheta.N71FMinusPt
import Mathlib.Tactic

/-!
# The remainder of Lemma P305 (a) at the cut `J = ⌊κ_J/t⌋` (v232 Theorem 243, `q = 1`)

With `nt = V/(16t)`, `J ≤ κ_J/t < J + 1`, `κ_J = √V/8`, `ϰ = 1/(ts)`, `s = 1 + σ² ∈ [1, 10]`
(the part `|σ| ≤ 3` of the sector at `q = 1`), `𝔐_J(ϰ) = max Γ(j + ½)(ρ₁ϰ)^{−j}` over
`min(J, 0.9γ₀ϰ) ≤ j ≤ J` (`N76.n76_pMJ`, `ρ₁ = 1.95`, `γ₀ = A₀`):

  `e^{A₀ϰ}e^{nt}·J𝔐_J(ϰ) ≤ 344e³t^{−3}e^{0.1265/t}`   (`n77_ag1_K`).

The maximum is at an end (`N71.n71_f_g_le_max`); at `j = 0.9A₀ϰ` Stirling gives
`Γ(j + ½)(ρ₁ϰ)^{−j} ≤ e³(j + ½)²e^{−A₀ϰ}` (`n77_ag1_gamx0`, the text's `2.23 ≥ 1`); at `j = J`
the exponent is `V/16 + A₀/s + κ_J(log(κ_Js/ρ₁) − 1) ≤ 0.1265` (`n77_ag1_E`; the text: at most
`0.08595`, at `s = 1`).
-/

@[expose] public section

open Real Set

noncomputable section

namespace MockTheta.N77

open MockTheta.V210 MockTheta.N71 MockTheta.N76

/-- One piece of the exponent at the end `j = J`. -/
lemma n77_ag1_E_piece {x s1 s2 B : ℝ} (m : ℕ) (hs1 : 0 < s1) (hx1 : s1 ≤ x) (hx2 : x ≤ s2)
    (hB : Real.exp (m / 2) ≤ B)
    (h : ∀ κ : ℝ, 0.12591 ≤ κ → κ ≤ 0.12594 →
      0.4935 / s1 + 4 * κ ^ 2 + κ * (κ * s2 / 1.95 * B - m / 2 - 2) ≤ 0.1265) :
    A0 / x + Vcl / 16 + √Vcl / 8 * (Real.log (√Vcl / 8 * (x / 1.95)) - 1) ≤ 0.1265 := by
  set κ := √Vcl / 8
  have hκ1 : 0.12591 ≤ κ := by have := n71_f_s_lo; simp only [κ]; linarith
  have hκ2 : κ ≤ 0.12594 := by have := n71_f_s_hi; simp only [κ]; linarith
  have hV : Vcl / 16 = 4 * κ ^ 2 := by
    have := n71_f_s_sq; simp only [κ]; nlinarith
  have hx0 : 0 < x := lt_of_lt_of_le hs1 hx1
  have hy : 0 < κ * (x / 1.95) := by positivity
  have hl := n71_f_log_le hy (-(m / 2))
  rw [neg_neg] at hl
  have hyB : κ * (x / 1.95) * Real.exp (m / 2) ≤ κ * s2 / 1.95 * B := by
    have h1 : κ * (x / 1.95) ≤ κ * s2 / 1.95 := by
      rw [mul_div_assoc]; gcongr
    have hB0 : 0 ≤ B := (Real.exp_pos _).le.trans hB
    calc κ * (x / 1.95) * Real.exp (m / 2) ≤ κ * s2 / 1.95 * Real.exp (m / 2) := by gcongr
      _ ≤ _ := by
          have hs2 : 0 ≤ κ * s2 / 1.95 := by
            have : 0 < s2 := lt_of_lt_of_le hx0 hx2
            have : 0 < κ := by linarith
            positivity
          gcongr
  have hA : A0 / x ≤ 0.4935 / s1 := by
    calc A0 / x ≤ A0 / s1 := div_le_div_of_nonneg_left n76_A0_pos.le hs1 hx1
      _ ≤ _ := by gcongr; exact A0_lt.le
  have h2 : κ * (Real.log (κ * (x / 1.95)) - 1) ≤ κ * (κ * s2 / 1.95 * B - m / 2 - 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have := h κ hκ1 hκ2
  linarith

lemma n77_ag1_exp_half_pow (m : ℕ) : Real.exp (m / 2) ≤ 1.64873 ^ m := by
  have h := n71_f_exp_half_le
  rw [show -(-1 / 2 : ℝ) = 1 / 2 by norm_num] at h
  rw [show (m : ℝ) / 2 = m * (1 / 2) by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (Real.exp_pos _).le h m

/-- **The exponent at the end `j = J`**: for `1 ≤ s ≤ 10`,
`A₀/s + V/16 + κ_J(log(κ_Js/1.95) − 1) ≤ 0.1265`. -/
lemma n77_ag1_E {s : ℝ} (h1 : 1 ≤ s) (h10 : s ≤ 10) :
    A0 / s + Vcl / 16 + √Vcl / 8 * (Real.log (√Vcl / 8 * (s / 1.95)) - 1) ≤ 0.1265 := by
  rcases le_total s 1.2 with ha | ha
  · refine n77_ag1_E_piece 5 (by norm_num) h1 ha (n77_ag1_exp_half_pow 5) fun κ k1 k2 ↦ ?_
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2)]
  rcases le_total s 2 with hb | hb
  · refine n77_ag1_E_piece 4 (by norm_num) ha hb (n77_ag1_exp_half_pow 4) fun κ k1 k2 ↦ ?_
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2)]
  rcases le_total s 3 with hc | hc
  · refine n77_ag1_E_piece 3 (by norm_num) hb hc (n77_ag1_exp_half_pow 3) fun κ k1 k2 ↦ ?_
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2)]
  · refine n77_ag1_E_piece 1 (by norm_num) hc h10 (n77_ag1_exp_half_pow 1) fun κ k1 k2 ↦ ?_
    norm_num
    nlinarith [mul_nonneg (sub_nonneg.2 k1) (sub_nonneg.2 k2)]

/-- The end `j = J`: `J·Γ(J + ½)(tc)^J·e^{(V/16 + a)/t} ≤ 172e³t^{−3}e^{X/t}` when
`c ≥ 1/1.95`, `κ_Jc ≤ e` and `V/16 + a + κ_J(log(κ_Jc) − 1) ≤ X`. -/
lemma n77_ag1_endJ {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J) {c a X : ℝ} (hc : 1 / 1.95 ≤ c)
    (hκc : √Vcl / 8 * c ≤ Real.exp 1)
    (hX : Vcl / 16 + a + √Vcl / 8 * (Real.log (√Vcl / 8 * c) - 1) ≤ X) :
    Real.exp ((Vcl / 16 + a) / t) * (J * (Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ))) ≤
      172 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (X / t) := by
  have ht := h.pos
  have hκ := n71_f_kappa_lo
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hg := n71_f_gamJ h.one_le_J ht (by linarith) hc0 h.Jt_le h.gt.le hκc
  have hq : Real.exp 1 / (√Vcl / 8 * c) ≤ 43 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0.125 * (1 / 1.95) ≤ √Vcl / 8 * c := mul_le_mul hκ hc (by norm_num) (by linarith)
    have := Real.exp_one_lt_d9
    nlinarith
  have hJ := h.J_le_inv
  have hJ2 := h.J_half_sq
  have hE : Real.exp ((Vcl / 16 + a) / t) * Real.exp (√Vcl / 8 / t * (Real.log (√Vcl / 8 * c) - 1))
      ≤ Real.exp (X / t) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    rw [div_mul_eq_mul_div, ← add_div]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  have h0 : 0 ≤ Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ) :=
    mul_nonneg (Real.Gamma_pos_of_pos (by positivity)).le (Real.rpow_nonneg (by positivity) _)
  calc Real.exp ((Vcl / 16 + a) / t) * (J * (Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ)))
      ≤ Real.exp ((Vcl / 16 + a) / t) * ((1 / t) * (Real.exp 3 * (4 * (1 / t) ^ 2) * 43 *
          Real.exp (√Vcl / 8 / t * (Real.log (√Vcl / 8 * c) - 1)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hJ (hg.trans ?_) h0 (by positivity))
          (Real.exp_pos _).le
        gcongr
    _ = 172 * Real.exp 3 * (1 / t) ^ 3 * (Real.exp ((Vcl / 16 + a) / t) *
          Real.exp (√Vcl / 8 / t * (Real.log (√Vcl / 8 * c) - 1))) := by ring
    _ ≤ _ := by gcongr

/-- The end `x₀ = 0.9A₀/r`: `Γ(x₀ + ½)(r/1.95)^{x₀} ≤ e³(x₀ + ½)²e^{−A₀/r}`. -/
lemma n77_ag1_gamx0 {r : ℝ} (hr : 0 < r) (hx : 1 / 2 ≤ 0.9 * A0 / r) :
    n71_f_g (r / 1.95) (0.9 * A0 / r) ≤
      Real.exp 3 * (0.9 * A0 / r + 1 / 2) ^ 2 * Real.exp (-(A0 / r)) := by
  have hA := n76_A0_pos
  have hA1 := A0_lt
  set x := 0.9 * A0 / r
  have hx0 : 0 < x := by positivity
  have hG := gamma_stirling hx
  have hl : Real.log (0.9 * A0 / 1.95) ≤ 0.9 * A0 / 1.95 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hxr : x * (r / 1.95) = 0.9 * A0 / 1.95 := by simp only [x]; field_simp
  have h1 : Real.exp (x * Real.log x - x) * (r / 1.95) ^ x ≤ Real.exp (-(A0 / r)) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : x * Real.log x - x + Real.log (r / 1.95) * x =
        x * (Real.log (x * (r / 1.95)) - 1) := by
      rw [Real.log_mul hx0.ne' (by positivity)]; ring
    rw [e, hxr]
    have h2 : Real.log (0.9 * A0 / 1.95) - 1 ≤ -(1 / 0.9) := by
      have : 0.9 * A0 / 1.95 ≤ 0.9 * 0.4935 / 1.95 := by gcongr
      have h0 : (0.9 * 0.4935 / 1.95 : ℝ) ≤ 0.23 := by norm_num
      have h1 : (0.23 : ℝ) - 1 - 1 ≤ -(1 / 0.9) := by norm_num
      linarith
    have h3 : x * (Real.log (0.9 * A0 / 1.95) - 1) ≤ x * (-(1 / 0.9)) :=
      mul_le_mul_of_nonneg_left h2 hx0.le
    have e2 : x * (-(1 / 0.9)) = -(A0 / r) := by simp only [x]; field_simp
    linarith
  calc n71_f_g (r / 1.95) x = Real.Gamma (x + 1 / 2) * (r / 1.95) ^ x := rfl
    _ ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log x - x) * (r / 1.95) ^ x := by
        gcongr
    _ = Real.exp 3 * (x + 1 / 2) ^ 2 * (Real.exp (x * Real.log x - x) * (r / 1.95) ^ x) := by
        ring
    _ ≤ _ := by gcongr

/-- `𝔐_J(ϰ) ≤ max` of the two ends, `ϰ = 1/r`. -/
lemma n77_ag1_pMJ_le {J : ℕ} {r : ℝ} (hr : 0 < r) :
    n76_pMJ J (1 / r) ≤ max (n71_f_g (r / 1.95) (min (J : ℝ) (0.9 * A0 / r)))
      (n71_f_g (r / 1.95) J) := by
  have hA := n76_A0_pos
  have hm : 0 ≤ min (J : ℝ) (0.9 * A0 / r) := le_min (Nat.cast_nonneg J) (by positivity)
  have e1 : 0.9 * A0 * (1 / r) = 0.9 * A0 / r := by ring
  unfold n76_pMJ
  rw [e1]
  refine csSup_le ⟨_, mem_image_of_mem _ ⟨min_le_left _ _, le_rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  have hp : (0 : ℝ) ≤ n76_fR * (1 / r) := by norm_num [n76_fR]; positivity
  have e : Real.Gamma (x + 1 / 2) * (n76_fR * (1 / r)) ^ (-x) = n71_f_g (r / 1.95) x := by
    rw [Real.rpow_neg hp, ← Real.inv_rpow hp, n71_f_g]
    congr 2
    norm_num [n76_fR]; field_simp
  change Real.Gamma (x + 1 / 2) * (n76_fR * (1 / r)) ^ (-x) ≤ _
  rw [e]
  exact n71_f_g_le_max (by positivity) hm hx

/-- **The remainder of Lemma P305 (a) at the cut**, `ϰ = 1/(ts)`, `1 ≤ s ≤ 10`:
`e^{A₀ϰ}e^{nt}·J𝔐_J(ϰ) ≤ 344e³t^{−3}e^{0.1265/t}`. -/
lemma n77_ag1_K {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J) {s : ℝ} (hs1 : 1 ≤ s)
    (hs10 : s ≤ 10) :
    Real.exp (A0 * (1 / (t * s))) * Real.exp (nr * t) * (J * n76_pMJ J (1 / (t * s))) ≤
      344 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
  have ht := h.pos
  have hA := n76_A0_pos
  have hA1 := A0_lt
  have hr : 0 < t * s := by positivity
  have e0 : A0 * (1 / (t * s)) = A0 / s / t := by field_simp
  rw [e0, h.expo (A0 / s)]
  set E := Real.exp ((Vcl / 16 + A0 / s) / t)
  have hE0 : 0 < E := Real.exp_pos _
  have h1t := h.one_le_inv
  -- the end `J`
  have hc : t * s / 1.95 = t * (s / 1.95) := by ring
  have hκc : √Vcl / 8 * (s / 1.95) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    have h1 : s / 1.95 ≤ 10 / 1.95 := by gcongr
    nlinarith [n71_f_kappa_hi, n71_f_kappa_lo]
  have hX : Vcl / 16 + A0 / s + √Vcl / 8 * (Real.log (√Vcl / 8 * (s / 1.95)) - 1) ≤ 0.1265 := by
    have := n77_ag1_E hs1 hs10; linarith
  have hfJ : E * (J * n71_f_g (t * s / 1.95) J) ≤
      172 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
    rw [hc, n71_f_g]
    exact n77_ag1_endJ h (by rw [div_le_div_iff_of_pos_right (by norm_num)]; exact hs1) hκc hX
  -- the end `x₀ = 0.9A₀/(ts)`
  have hJ2 := h.J_half_sq
  have hfx : E * (J * n71_f_g (t * s / 1.95) (min (J : ℝ) (0.9 * A0 / (t * s)))) ≤
      172 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
    rcases min_choice (J : ℝ) (0.9 * A0 / (t * s)) with hm | hm <;> rw [hm]
    · exact hfJ
    have hle : 0.9 * A0 / (t * s) ≤ J := hm ▸ min_le_left _ _
    have hx : 1 / 2 ≤ 0.9 * A0 / (t * s) := by
      rw [le_div_iff₀ hr]
      have hA2 : 0.45 ≤ A0 := by
        unfold A0; have := Real.pi_gt_three; nlinarith
      have : t * s ≤ 0.004 * 10 := mul_le_mul h.small hs10 (by linarith) (by norm_num)
      nlinarith
    have hg := n77_ag1_gamx0 hr hx
    have hx2 : (0.9 * A0 / (t * s) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 :=
      le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 2) hJ2
    have hJ := h.J_le_inv
    have h0 : 0 ≤ n71_f_g (t * s / 1.95) (0.9 * A0 / (t * s)) :=
      (n71_f_g_pos (by positivity) (by positivity)).le
    have hEe : E * Real.exp (-(A0 / (t * s))) ≤ Real.exp (0.1265 / t) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
      have e : (Vcl / 16 + A0 / s) / t + -(A0 / (t * s)) = Vcl / 16 / t := by
        field_simp; ring
      rw [e]
      exact div_le_div_of_nonneg_right (by have := Vcl_le'; linarith) ht.le
    calc E * (J * n71_f_g (t * s / 1.95) (0.9 * A0 / (t * s)))
        ≤ E * ((1 / t) * (Real.exp 3 * (4 * (1 / t) ^ 2) * Real.exp (-(A0 / (t * s))))) := by
          gcongr
          exact hg.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hx2
            (by positivity)) (by positivity))
      _ = 4 * Real.exp 3 * (1 / t) ^ 3 * (E * Real.exp (-(A0 / (t * s)))) := by ring
      _ ≤ 4 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by gcongr
      _ ≤ 172 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by gcongr; norm_num
  -- assembling
  have hMJ := n77_ag1_pMJ_le (J := J) hr
  have hp1 := n71_f_g_pos (p := t * s / 1.95) (x := min (J : ℝ) (0.9 * A0 / (t * s)))
    (by positivity) (le_min (Nat.cast_nonneg _) (by positivity))
  have hp2 := n71_f_g_pos (p := t * s / 1.95) (x := (J : ℝ)) (by positivity) (Nat.cast_nonneg _)
  have hM : (J : ℝ) * n76_pMJ J (1 / (t * s)) ≤
      J * n71_f_g (t * s / 1.95) (min (J : ℝ) (0.9 * A0 / (t * s))) +
        J * n71_f_g (t * s / 1.95) J := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (hMJ.trans (max_le_add_of_nonneg hp1.le hp2.le))
      (Nat.cast_nonneg _)
  calc E * (J * n76_pMJ J (1 / (t * s)))
      ≤ E * (J * n71_f_g (t * s / 1.95) (min (J : ℝ) (0.9 * A0 / (t * s)))) +
          E * (J * n71_f_g (t * s / 1.95) J) := by
        have := mul_le_mul_of_nonneg_left hM hE0.le
        linarith
    _ ≤ 172 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) +
          172 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := add_le_add hfx hfJ
    _ = _ := by ring

end MockTheta.N77
