module

public import MockTheta.N71FGamma
public import MockTheta.N71FHyp
public import MockTheta.N71FSum
import Mathlib.Tactic

/-!
# The remainder terms of Lemmas P271 (b) and P250 at the cut `J = ⌊κ_J/t⌋`

With `nt = V/(16t)`, `J ≤ κ_J/t < J + 1`, `κ_J = √V/8`, `τ = t(1 + iσ)` and `t ≤ 0.004`:

* `n71_f_K1` (`0.4 ≤ σ ≤ 8`, Lemma P271 (b)):
  `|e^{A₁/τ}|e^{nt}(e^{−γ/|τ|} + J𝔐_J) ≤ (1 + 80e³)t^{−3}e^{0.1265/t}`;
* `n71_f_K2` (`0 ≤ σ ≤ 0.4`, Lemma P250 of v212 with `ρ_i = 0.28`, `σ₁ = 0.2`, `κ₀ ≥ 0.157`):
  `|e^{A₁/τ}|e^{nt}(e^{−κ₀ϰ} + J𝔐_J(ϰ)) ≤ (1 + 36e³)t^{−3}e^{0.1265/t}`, `ϰ = Re(1/τ)`; here
  `0.9σ₁ϰ ≥ J`, so only the end `j = J` occurs.

The exponents are `n71_f_E4`, `n71_f_E5`, `n71_f_E7`, `n71_f_E8` (all `≤ 0.1265 < V/8`).
-/

@[expose] public section

open Complex Real Set

noncomputable section

namespace MockTheta.N71

open MockTheta.V210

lemma n71_f_norm_tau {t : ℝ} (ht : 0 < t) (σ : ℝ) : ‖n71_tau t σ‖ = t * √(1 + σ ^ 2) := by
  rw [n71_tau, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
    show (1 : ℂ) + σ * I = ((1 : ℝ) : ℂ) + σ * I by simp, Complex.norm_add_mul_I, one_pow]

lemma n71_f_norm_expA {t : ℝ} (ht : 0 < t) (σ : ℝ) :
    ‖cexp (V211.A1 / n71_tau t σ)‖ = Real.exp (Vcl * σ / (2 * (1 + σ ^ 2)) / t) := by
  rw [Complex.norm_exp, n71_tau, V211.re_A1_seg ht]
  congr 1; field_simp

lemma n71_f_kappa_lo : 0.125 ≤ √Vcl / 8 := by have := n71_f_s_lo; linarith

lemma n71_f_kappa_hi : √Vcl / 8 ≤ 0.126 := by have := n71_f_s_hi; linarith

/-- The common setting of the cut. -/
structure n71_f_Cut (t nr : ℝ) (J : ℕ) : Prop where
  pos : 0 < t
  small : t ≤ 0.004
  nt : nr * t = Vcl / (16 * t)
  le : (J : ℝ) ≤ √Vcl / 8 / t
  gt : √Vcl / 8 / t - 1 < J

namespace n71_f_Cut

variable {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J)
include h

lemma one_le_J : 1 ≤ J := by
  have ht := h.pos
  have h1 : 31 ≤ √Vcl / 8 / t := by
    rw [le_div_iff₀ ht]; nlinarith [n71_f_kappa_lo, h.small]
  have : (30 : ℝ) < J := by linarith [h.gt]
  exact_mod_cast (show (1 : ℝ) ≤ J by linarith)

lemma one_le_inv : 1 ≤ 1 / t := by
  rw [le_div_iff₀ h.pos]; linarith [h.small]

lemma J_le_inv : (J : ℝ) ≤ 1 / t :=
  h.le.trans (div_le_div_of_nonneg_right (by linarith [n71_f_kappa_hi]) h.pos.le)

lemma J_half_sq : ((J : ℝ) + 1 / 2) ^ 2 ≤ 4 * (1 / t) ^ 2 := by
  have h1 := h.J_le_inv
  have h2 := h.one_le_inv
  nlinarith

lemma Jt_le : (J : ℝ) * t ≤ √Vcl / 8 := by
  have := h.le; rwa [le_div_iff₀ h.pos] at this

lemma expo (x : ℝ) : Real.exp (x / t) * Real.exp (nr * t) = Real.exp ((Vcl / 16 + x) / t) := by
  rw [h.nt, ← Real.exp_add]; congr 1; field_simp; ring

end n71_f_Cut

/-- The end `j = J` against the exponent: `J·Γ(J + ½)(tc)^J·e^{(V/16 + a)/t} ≤ 36e³t^{−3}e^{X/t}`
when `κ_J c ≥ 1/0.385` and `V/16 + a + κ_J(log(κ_Jc) − 1) ≤ X`. -/
lemma n71_f_endJ {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J) {c a X : ℝ} (hc : 1 / 0.385 ≤ c)
    (hκc : √Vcl / 8 * c ≤ Real.exp 1)
    (hX : Vcl / 16 + a + √Vcl / 8 * (Real.log (√Vcl / 8 * c) - 1) ≤ X) :
    Real.exp ((Vcl / 16 + a) / t) * (J * (Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ))) ≤
      36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (X / t) := by
  have ht := h.pos
  have hκ := n71_f_kappa_lo
  have hc0 : 0 < c := lt_of_lt_of_le (by norm_num) hc
  have hg := n71_f_gamJ h.one_le_J ht (by linarith) hc0 h.Jt_le h.gt.le hκc
  have hq : Real.exp 1 / (√Vcl / 8 * c) ≤ 9 := by
    rw [div_le_iff₀ (by positivity)]
    have : 0.125 * (1 / 0.385) ≤ √Vcl / 8 * c := mul_le_mul hκ hc (by norm_num) (by linarith)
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
      ≤ Real.exp ((Vcl / 16 + a) / t) * ((1 / t) * (Real.exp 3 * (4 * (1 / t) ^ 2) * 9 *
          Real.exp (√Vcl / 8 / t * (Real.log (√Vcl / 8 * c) - 1)))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul hJ (hg.trans ?_) h0 (by positivity))
          (Real.exp_pos _).le
        gcongr
    _ = 36 * Real.exp 3 * (1 / t) ^ 3 * (Real.exp ((Vcl / 16 + a) / t) *
          Real.exp (√Vcl / 8 / t * (Real.log (√Vcl / 8 * c) - 1))) := by ring
    _ ≤ _ := by gcongr

/-- **The remainder of Lemma P271 (b)** at the cut, `0.4 ≤ σ ≤ 8`. -/
lemma n71_f_K1 {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J) {σ : ℝ} (h1 : 0.4 ≤ σ) (h2 : σ ≤ 8) :
    ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (nr * t) *
        (Real.exp (-(n71_gam σ / ‖n71_tau t σ‖)) + J * n71_MJ J ‖n71_tau t σ‖ σ) ≤
      (1 + 80 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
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
  have hG : E * Real.exp (-(γ / (t * m))) ≤ Real.exp (0.1265 / t) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have e : (Vcl / 16 + a) / t + -(γ / (t * m)) = (Vcl / 16 + a - γ / m) / t := by
      field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (n71_f_E4 (by linarith) h2) ht.le
  -- the end `J`
  have hc : t * m / 0.385 = t * (m / 0.385) := by ring
  have hκc : √Vcl / 8 * (m / 0.385) ≤ Real.exp 1 := by
    have := n71_f_kappa_r
    calc √Vcl / 8 * (m / 0.385) ≤ √Vcl / 8 * (√65 / 0.385) := by gcongr
      _ ≤ _ := by rw [← mul_div_assoc, div_le_iff₀ (by norm_num)]; exact this
  have hX5 : Vcl / 16 + a + √Vcl / 8 * (Real.log (√Vcl / 8 * (m / 0.385)) - 1) ≤ 0.1265 := by
    rw [← mul_div_assoc]; exact n71_f_E5 h1 h2
  have hfJ : E * (J * n71_f_g (t * m / 0.385) J) ≤
      36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
    rw [hc, n71_f_g]
    exact n71_f_endJ h (by rw [le_div_iff₀ (by norm_num)]; linarith) hκc hX5
  -- the end `x₀ = 0.9γ/r`
  have hJ2 := h.J_half_sq
  have hfx : E * (J * n71_f_g (t * m / 0.385) (min (J : ℝ) (0.9 * γ / (t * m)))) ≤
      36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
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
      _ ≤ 4 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by gcongr
      _ ≤ 36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by gcongr; norm_num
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
  have hX0 : 0 ≤ Real.exp (0.1265 / t) := (Real.exp_pos _).le
  calc E * (Real.exp (-(γ / (t * m))) + J * n71_MJ J (t * m) σ)
      ≤ E * Real.exp (-(γ / (t * m))) +
          (E * (J * n71_f_g (t * m / 0.385) (min (J : ℝ) (0.9 * γ / (t * m)))) +
            E * (J * n71_f_g (t * m / 0.385) J)) := by
        have hEM := mul_le_mul_of_nonneg_left hM hE0.le
        nlinarith
    _ ≤ Real.exp (0.1265 / t) + (36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) +
          36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t)) := by gcongr
    _ ≤ (1 + 80 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
        have he := Real.exp_pos 3
        nlinarith [mul_nonneg (mul_nonneg he.le (by linarith : (0 : ℝ) ≤ (1 / t) ^ 3)) hX0]

/-- **The remainder of Lemma P250** at the cut, `0 ≤ σ ≤ 0.4`. -/
lemma n71_f_K2 {t nr : ℝ} {J : ℕ} (h : n71_f_Cut t nr J) (B : V211.BD) (hρ : B.ρ = 0.28)
    (hs : B.s1 = 0.2) {κ₀ : ℝ} (hκ₀ : 0.157 ≤ κ₀) {σ : ℝ} (h0 : 0 ≤ σ) (h4 : σ ≤ 0.4) :
    ‖cexp (V211.A1 / n71_tau t σ)‖ * Real.exp (nr * t) *
        (Real.exp (-(κ₀ * (1 / n71_tau t σ).re)) + J * B.MJ J (1 / n71_tau t σ).re) ≤
      (1 + 36 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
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
  have hG : E * Real.exp (-(κ₀ * ϰ)) ≤ Real.exp (0.1265 / t) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.2 ?_
    have e : (Vcl / 16 + a) / t + -(κ₀ * ϰ) = (Vcl / 16 + a - κ₀ / (1 + σ ^ 2)) / t := by
      simp only [ϰ]; field_simp; ring
    rw [e]
    exact div_le_div_of_nonneg_right (n71_f_E7 h0 h4 hκ₀) ht.le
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
      0.1265 := by
    rw [← mul_div_assoc]; exact n71_f_E8 h0 h4
  have hfJ := n71_f_endJ h (c := (1 + σ ^ 2) / 0.28)
    (by rw [div_le_div_iff₀ (by norm_num) (by norm_num)]; nlinarith) hκc hX8
  have hM0 := B.MJ_nonneg (J := J) hϰ0
  calc E * (Real.exp (-(κ₀ * ϰ)) + J * B.MJ J ϰ)
      = E * Real.exp (-(κ₀ * ϰ)) + E * (J * B.MJ J ϰ) := by ring
    _ ≤ Real.exp (0.1265 / t) + E * (J * (Real.Gamma ((J : ℝ) + 1 / 2) *
          (t * ((1 + σ ^ 2) / 0.28)) ^ (J : ℝ))) := by gcongr
    _ ≤ Real.exp (0.1265 / t) + 36 * Real.exp 3 * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
        gcongr
    _ ≤ (1 + 36 * Real.exp 3) * (1 / t) ^ 3 * Real.exp (0.1265 / t) := by
        have hX0 : 0 ≤ Real.exp (0.1265 / t) := (Real.exp_pos _).le
        nlinarith

end MockTheta.N71
