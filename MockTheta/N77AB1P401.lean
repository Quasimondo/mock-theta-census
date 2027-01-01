module

public import MockTheta.N71A2P267
public import MockTheta.N71CV
import Mathlib.Tactic

/-!
# v285 Lemma P401 (1) and Theorem 328 (2): the real-axis bound for `Φ_{−1}`

`Φ_{−1}(u) = −u²/2 + ½Li₂(−e^{iu})` on the real line. With `x = u + π`: `Re Φ_{−1}(u) =
−u²/2 + ½Cc₂(u + π)` and `Im Φ_{−1}(u) = ½Cl₂(u + π)`; for `|u| ≤ π` the first is
`−π²/24 − (3/8)u²` (`Cc₂` on `[0, 2π]`) and `|Cl₂(u + π)| ≤ min(|u|·log 2, V)`. Completing the
square in `s` gives `Re Φ_{−1}(u) + s·Im Φ_{−1}(u) ≤ K(1 + s²)` with
`K = V²/(16(π²/24 + 3V²/(8 log²2))) < 0.053 < π²/180` (Lemma P401 (1)). With the bound (★) in
the sector `𝒮_Λ` (`N71.n71_a2_star_bound`) this gives `|G(−1; e^{−τ})| ≤ C·t^{−2}·e^{0.053/t}` for
`|σ| ≤ Λ` (Theorem 328 (2)).
-/

@[expose] public section

open Complex Set
open scoped Real

noncomputable section

namespace MockTheta.N77

open MockTheta.V189 MockTheta.N71

/-- `Φ_{−1}(u) = −u²/2 + ½Li₂(−e^{iu})` for real `u` (series of `Li₂` on the unit circle). -/
def n77_ab1_Phim (u : ℝ) : ℂ := -(u : ℂ) ^ 2 / 2 + V210.Li2 ((-1) * cexp (I * u)) / 2

/-- The constant `K = V²/(16(π²/24 + 3V²/(8 log²2)))` of Lemma P401 (1). -/
def n77_ab1_K : ℝ :=
  V210.Vcl ^ 2 / (16 * (π ^ 2 / 24 + 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2)))

lemma n77_ab1_neg_exp (u : ℝ) : (-1 : ℂ) * cexp (I * u) = cexp (((u + π : ℝ) : ℂ) * I) := by
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I, mul_comm I]; ring

lemma n77_ab1_Phim_re_im (u : ℝ) :
    (n77_ab1_Phim u).re = -u ^ 2 / 2 + Cc2 (u + π) / 2 ∧
    (n77_ab1_Phim u).im = Cl2 (u + π) / 2 := by
  rw [n77_ab1_Phim, n77_ab1_neg_exp, Li2_exp]
  constructor
  · simp [sq]
  · simp [sq]

lemma n77_ab1_re_small {u : ℝ} (hu : |u| ≤ π) :
    (n77_ab1_Phim u).re = -(π ^ 2 / 24) - 3 / 8 * u ^ 2 := by
  rw [(n77_ab1_Phim_re_im u).1]
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rw [Cc2_eq (by linarith) (by linarith)]
  ring

/-- `|Cl₂(u + π)| ≤ |u|·log 2` for `|u| ≤ π`. -/
lemma n77_ab1_Cl2_shift_le {u : ℝ} (hu : |u| ≤ π) : |Cl2 (u + π)| ≤ |u| * Real.log 2 := by
  obtain ⟨h1, h2⟩ := abs_le.1 hu
  rcases le_total u 0 with h | h
  · have hb := MockTheta.N48.n48_eP266_Cl2_le_log2 (y := u + π) (by linarith) (by linarith)
    have h0 := (Cl2_Icc (x := u + π) (by linarith) (by linarith)).1
    rw [abs_of_nonneg h0, abs_of_nonpos h]
    linarith
  · have e : Cl2 (u + π) = -Cl2 (π - u) := by
      rw [← Cl2_neg]
      have := Cl2_periodic (-(π - u))
      rw [show -(π - u) + 2 * π = u + π by ring] at this
      exact this
    have hb := MockTheta.N48.n48_eP266_Cl2_le_log2 (y := π - u) (by linarith) (by linarith)
    have h0 := (Cl2_Icc (x := π - u) (by linarith) (by linarith)).1
    rw [e, abs_neg, abs_of_nonneg h0, abs_of_nonneg h]
    rw [show π - (π - u) = u by ring] at hb
    exact hb

lemma n77_ab1_abs_Cl2_le_V (x : ℝ) : |Cl2 x| ≤ V210.Vcl := by
  rw [V210.Vcl_eq]; exact abs_Cl2_le x

/-- Completing the square: if `0 < K` and `b² ≤ 4KA`, then `−A + s·b ≤ K(1 + s²)`. -/
lemma n77_ab1_square {A b s K : ℝ} (hK : 0 < K) (h : b ^ 2 ≤ 4 * K * A) :
    -A + s * b ≤ K * (1 + s ^ 2) := by
  have : 0 ≤ 4 * K * (K * (1 + s ^ 2) + A - s * b) := by
    nlinarith [sq_nonneg (2 * K * s - b), sq_nonneg K]
  have h4 : 0 < 4 * K := by positivity
  nlinarith

lemma n77_ab1_logtwo_pos : 0 < Real.log 2 := Real.log_pos one_lt_two

/-- The denominator `D = π²/24 + 3V²/(8 log²2)`. -/
lemma n77_ab1_D_pos : 0 < π ^ 2 / 24 + 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2) := by
  have := n77_ab1_logtwo_pos; positivity

lemma n77_ab1_K_pos : 0 < n77_ab1_K := by
  have hV := V210.Vcl_ge
  have := n77_ab1_D_pos
  unfold n77_ab1_K; positivity

/-- `b² ≤ 4KA` from `4D·b² ≤ V²·A`. -/
lemma n77_ab1_of_D {A b : ℝ}
    (h : 4 * (π ^ 2 / 24 + 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2)) * b ^ 2 ≤ V210.Vcl ^ 2 * A) :
    b ^ 2 ≤ 4 * n77_ab1_K * A := by
  have hD := n77_ab1_D_pos
  set D := π ^ 2 / 24 + 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2)
  have hK : n77_ab1_K = V210.Vcl ^ 2 / (16 * D) := rfl
  clear_value D
  have e : 4 * n77_ab1_K * A = V210.Vcl ^ 2 * A / (4 * D) := by
    rw [hK]; field_simp; ring
  rw [e, le_div_iff₀ (by positivity)]; linarith

/-- The key inequality `4D·b² ≤ V²·A` with `A = −Re Φ_{−1}(u)`, `b = Im Φ_{−1}(u)`. -/
lemma n77_ab1_key (u : ℝ) :
    4 * (π ^ 2 / 24 + 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2)) * (n77_ab1_Phim u).im ^ 2 ≤
      V210.Vcl ^ 2 * (-(n77_ab1_Phim u).re) := by
  have hl := n77_ab1_logtwo_pos
  have hl2 : 0 < Real.log 2 ^ 2 := by positivity
  have hV := V210.Vcl_ge
  have hp3 := Real.pi_gt_d6
  have hl9 := Real.log_two_gt_d9
  have hVb := n71_c_V_bounds.2
  rw [(n77_ab1_Phim_re_im u).2]
  have hCV := n77_ab1_abs_Cl2_le_V (u + π)
  have hCV2 : Cl2 (u + π) ^ 2 ≤ V210.Vcl ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hCV 2
  have e3 : 4 * (π ^ 2 / 24 + 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2)) * (Cl2 (u + π) / 2) ^ 2 =
      (π ^ 2 / 24) * Cl2 (u + π) ^ 2 +
        3 / 8 * V210.Vcl ^ 2 * (Cl2 (u + π) ^ 2 / Real.log 2 ^ 2) := by
    field_simp; ring
  rw [e3]
  rcases le_or_gt |u| π with hu | hu
  · rw [n77_ab1_re_small hu]
    have hC := n77_ab1_Cl2_shift_le hu
    have hC2 : Cl2 (u + π) ^ 2 ≤ u ^ 2 * Real.log 2 ^ 2 := by
      rw [← sq_abs, ← sq_abs u, ← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hC 2
    have hq : Cl2 (u + π) ^ 2 / Real.log 2 ^ 2 ≤ u ^ 2 := by
      rw [div_le_iff₀ hl2]; exact hC2
    have hq2 : Cl2 (u + π) ^ 2 / Real.log 2 ^ 2 ≤ V210.Vcl ^ 2 / Real.log 2 ^ 2 :=
      div_le_div_of_nonneg_right hCV2 hl2.le
    -- `x = Cl₂²` satisfies `x ≤ min(u²l², V²)`
    rcases le_total (u ^ 2 * Real.log 2 ^ 2) (V210.Vcl ^ 2) with hc | hc
    · have : Cl2 (u + π) ^ 2 / Real.log 2 ^ 2 * Real.log 2 ^ 2 = Cl2 (u + π) ^ 2 := by
        field_simp
      nlinarith [sq_nonneg (Cl2 (u + π)), mul_nonneg (sq_nonneg u) (sq_nonneg V210.Vcl)]
    · have hu2 : V210.Vcl ^ 2 / Real.log 2 ^ 2 ≤ u ^ 2 := by rw [div_le_iff₀ hl2]; linarith
      nlinarith [sq_nonneg (Cl2 (u + π)), sq_nonneg V210.Vcl]
  · have hre := (n77_ab1_Phim_re_im u).1
    have hCc := Cc2_le (u + π)
    have hu2 : π ^ 2 < u ^ 2 := by
      rw [← sq_abs u]; exact pow_lt_pow_left₀ hu Real.pi_pos.le two_ne_zero
    have hq2 : Cl2 (u + π) ^ 2 / Real.log 2 ^ 2 ≤ V210.Vcl ^ 2 / Real.log 2 ^ 2 :=
      div_le_div_of_nonneg_right hCV2 hl2.le
    have hVl : V210.Vcl ^ 2 / Real.log 2 ^ 2 ≤ π ^ 2 := by
      have h2 : 2 ≤ π * Real.log 2 := by nlinarith
      have h4 : 4 ≤ π ^ 2 * Real.log 2 ^ 2 := by nlinarith
      rw [div_le_iff₀ hl2]; nlinarith
    nlinarith [sq_nonneg (Cl2 (u + π)), sq_nonneg V210.Vcl]

/-- `K < 0.053`. -/
lemma n77_ab1_K_lt : n77_ab1_K < 0.053 := by
  have hl := n77_ab1_logtwo_pos
  have hl1 := Real.log_two_lt_d9
  have hp3 := Real.pi_gt_d6
  have hV := n71_c_V_bounds
  have hD := n77_ab1_D_pos
  unfold n77_ab1_K
  rw [div_lt_iff₀ (by positivity)]
  have hl2 : Real.log 2 ^ 2 < 0.4804531 := by nlinarith
  have h3 : 3 * V210.Vcl ^ 2 / (8 * 0.4804531) ≤ 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2) := by
    apply div_le_div_of_nonneg_left (by positivity) (by positivity); linarith
  have hπ2 : 9.8695 < π ^ 2 := by nlinarith
  have hV2 : V210.Vcl ^ 2 ≤ 1.0301065 := by nlinarith
  have h4 : 0.7805 * V210.Vcl ^ 2 ≤ 3 * V210.Vcl ^ 2 / (8 * 0.4804531) := by
    rw [le_div_iff₀ (by norm_num)]; nlinarith [sq_nonneg V210.Vcl]
  set X := 3 * V210.Vcl ^ 2 / (8 * Real.log 2 ^ 2)
  set Y := V210.Vcl ^ 2
  set P := π ^ 2
  linarith

/-- **Lemma P401 (1)** of v285.

Scope: `Φ_{−1}(u) = −u²/2 + ½Li₂(−e^{iu})` with the series of `Li₂` (`n77_ab1_Phim`), `u`, `s`
real, `V = Cl₂(π/3)` (`Vcl`); the constant `K` (`n77_ab1_K`) is the text's. Both sentences are
formalised: the bound `(Re Φ_{−1} + s·Im Φ_{−1})/(1 + s²) ≤ K < 0.053 < π²/180`, and
`Re Φ_{−1}(u) + s·Im Φ_{−1}(u) ≤ −u²/4` for `Λ > 0`, `|u| ≥ 2π + 2Λ`, `|s| ≤ Λ`.
[formalises: v285 Lemma P401 (1)] -/
theorem n77_ab1_P401a :
    (∀ u s : ℝ, ((n77_ab1_Phim u).re + s * (n77_ab1_Phim u).im) / (1 + s ^ 2) ≤ n77_ab1_K) ∧
    n77_ab1_K < 0.053 ∧ (0.053 : ℝ) < π ^ 2 / 180 ∧
    ∀ Λ : ℝ, 0 < Λ → ∀ u s : ℝ, 2 * π + 2 * Λ ≤ |u| → |s| ≤ Λ →
      (n77_ab1_Phim u).re + s * (n77_ab1_Phim u).im ≤ -u ^ 2 / 4 := by
  refine ⟨fun u s ↦ ?_, n77_ab1_K_lt, by nlinarith [Real.pi_gt_d6], fun Λ hΛ u s hu hs ↦ ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h := n77_ab1_square (A := -(n77_ab1_Phim u).re) (b := (n77_ab1_Phim u).im) (s := s)
      n77_ab1_K_pos (n77_ab1_of_D (n77_ab1_key u))
    linarith
  · obtain ⟨hre, him⟩ := n77_ab1_Phim_re_im u
    have hCc := Cc2_le (u + π)
    have hCV := n77_ab1_abs_Cl2_le_V (u + π)
    have hV := n71_c_V_bounds.2
    have hp3 := Real.pi_gt_d6
    have hm : |s * (n77_ab1_Phim u).im| ≤ Λ * (V210.Vcl / 2) := by
      rw [abs_mul, him, abs_div, abs_two]
      exact mul_le_mul hs (by linarith) (by positivity) hΛ.le
    have hm2 := (abs_le.1 hm).2
    have hp : 0 ≤ 2 * π + 2 * Λ := by positivity
    have hu2 : (2 * π + 2 * Λ) ^ 2 ≤ u ^ 2 := by
      rw [← sq_abs u]; exact pow_le_pow_left₀ hp hu 2
    nlinarith

/-! ### Theorem 328 (2) -/

/-- **Theorem 328 (2)** of v285.

Scope: `τ = t(1 + iσ)` (`n71_tau`), `G(−1; e^{−τ}) = gc (−1) τ` the series
`Σ_m (−1)^m e^{−τm(m+1)/2}/(Q; Q)_m`, any real `Λ`; `t₀ = 1/2` and the power `t^{−2}` (the text
has some `t₀` and `t^{−C}`): `|G(−1; e^{−τ})| ≤ C·t^{−2}·e^{0.053/t}` for `0 < t ≤ 1/2`, `|σ| ≤ Λ`.
From the bound (★) in `𝒮_Λ` (`N71.n71_a2_star_bound`, Lemma P267 (a) of v217 with Lemma P184 of
v189), Lemma P401 (1) and the Gaussian decay `Re Φ_{−1}(u) ≤ −u²/2 + π²/12`, `|Im Φ_{−1}| ≤ V/2`.
[formalises: v285 Theorem 328 (2)] -/
theorem n77_ab1_T328b (Λ : ℝ) : ∃ C, ∀ t σ : ℝ, 0 < t → t ≤ 1 / 2 → |σ| ≤ Λ →
    ‖gc (-1) (n71_tau t σ)‖ ≤ C / t ^ 2 * Real.exp (0.053 / t) := by
  set D : ℝ := (1 + Λ ^ 2) / 2
  have hD : 0 < D := by positivity
  set A : ℝ := π ^ 2 / 12 + |Λ| * V210.Vcl / 2
  obtain ⟨C, hC⟩ := n71_a2_star_bound Λ (κ := 1 / 2 / D) (K := A / D) (by positivity)
  refine ⟨C, fun t σ ht ht2 hσ ↦ ?_⟩
  refine hC (-1) t σ 0.053 (by simp) ht ht2 hσ fun v ↦ ?_
  change ((n77_ab1_Phim v) / _).re ≤ _
  rw [re_div_sector _ ht]
  have hσ2 : σ ^ 2 ≤ Λ ^ 2 := by
    rw [← sq_abs σ, ← sq_abs Λ]; exact pow_le_pow_left₀ (abs_nonneg _) (hσ.trans (le_abs_self _)) 2
  have hdD : t * (1 + σ ^ 2) ≤ D := by simp only [D]; nlinarith
  have hd : (0 : ℝ) < 1 + σ ^ 2 := by positivity
  have hE : (n77_ab1_Phim v).re + σ * (n77_ab1_Phim v).im ≤ 0.053 * (1 + σ ^ 2) := by
    have h := n77_ab1_P401a.1 v σ
    rw [div_le_iff₀ hd] at h
    nlinarith [n77_ab1_P401a.2.1]
  have hG : (n77_ab1_Phim v).re + σ * (n77_ab1_Phim v).im ≤ A - 1 / 2 * v ^ 2 := by
    obtain ⟨hre, him⟩ := n77_ab1_Phim_re_im v
    have hCc := Cc2_le (v + π)
    have hCV := n77_ab1_abs_Cl2_le_V (v + π)
    have hm : |σ * (n77_ab1_Phim v).im| ≤ |Λ| * (V210.Vcl / 2) := by
      rw [abs_mul, him, abs_div, abs_two]
      exact mul_le_mul (hσ.trans (le_abs_self _)) (by linarith) (by positivity) (abs_nonneg _)
    have := (abs_le.1 hm).2
    simp only [A]; nlinarith
  exact n71_a2_split ht hd hdD (by norm_num) hE hG

end MockTheta.N77
