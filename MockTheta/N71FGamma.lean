module

public import MockTheta.N71FExpo
public import MockTheta.Theorem222
import Mathlib.Tactic

/-!
# `𝔐_J` at the cut `J = ⌊κ_J/t⌋` (v218, proof of Theorem 231)

* `n71_f_sup_le_max`: `x ↦ Γ(x + ½)p^x` is logarithmically convex, so its supremum on `[a, b]` is
  at an end (as `V211.BD.fG_le_max`);
* `n71_f_gamJ`: at the end `x = J`, with `Jt ≤ κ`, `J ≥ κ/t − 1`, `κc ≤ e`:
  `Γ(J + ½)(tc)^J ≤ e³(J + ½)²·(e/(κc))·e^{(κ/t)(log(κc) − 1)}` (Stirling, `V210.gamma_stirling`);
* `n71_f_gamx0`: at the end `x₀ = 0.9γ/r`, `γ ≤ 0.36`:
  `Γ(x₀ + ½)(r/R)^{x₀} ≤ e³(x₀ + ½)²e^{−γ/r}` (the text: `0.9(1 + log(R/(0.9γ))) ≥ 1.12`).
-/

@[expose] public section

open Real Set

noncomputable section

namespace MockTheta.N71

open MockTheta.V210

/-- `Γ(x + ½)p^x`. -/
def n71_f_g (p x : ℝ) : ℝ := Real.Gamma (x + 1 / 2) * p ^ x

lemma n71_f_g_pos {p x : ℝ} (hp : 0 < p) (hx : 0 ≤ x) : 0 < n71_f_g p x :=
  mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.rpow_pos_of_pos hp _)

lemma n71_f_g_le_max {p a b x : ℝ} (hp : 0 < p) (ha : 0 ≤ a) (hx : x ∈ Icc a b) :
    n71_f_g p x ≤ max (n71_f_g p a) (n71_f_g p b) := by
  rcases eq_or_lt_of_le hx.1 with h | h
  · rw [← h]; exact le_max_left _ _
  rcases eq_or_lt_of_le hx.2 with h' | h'
  · rw [h']; exact le_max_right _ _
  set l := (b - x) / (b - a)
  have hba : 0 < b - a := by linarith
  have hl0 : 0 < l := div_pos (by linarith) hba
  have hl1 : 0 < 1 - l := by
    simp only [l]; rw [sub_pos, div_lt_one hba]; linarith
  have hxl : x = l * a + (1 - l) * b := by simp only [l]; field_simp; ring
  have hG := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := a + 1 / 2)
    (t := b + 1 / 2) (by linarith) (by linarith) hl0 hl1 (by ring)
  rw [show l * (a + 1 / 2) + (1 - l) * (b + 1 / 2) = x + 1 / 2 by rw [hxl]; ring] at hG
  have hr : p ^ x = (p ^ a) ^ l * (p ^ b) ^ (1 - l) := by
    rw [← Real.rpow_mul hp.le, ← Real.rpow_mul hp.le, ← Real.rpow_add hp, hxl]; ring_nf
  have hGa := Real.Gamma_pos_of_pos (show 0 < a + 1 / 2 by linarith)
  have hGb := Real.Gamma_pos_of_pos (show 0 < b + 1 / 2 by linarith)
  have hfx : n71_f_g p x ≤ (n71_f_g p a) ^ l * (n71_f_g p b) ^ (1 - l) := by
    rw [n71_f_g, n71_f_g, n71_f_g, hr, Real.mul_rpow hGa.le (Real.rpow_nonneg hp.le _),
      Real.mul_rpow hGb.le (Real.rpow_nonneg hp.le _)]
    calc Real.Gamma (x + 1 / 2) * ((p ^ a) ^ l * (p ^ b) ^ (1 - l))
        ≤ Real.Gamma (a + 1 / 2) ^ l * Real.Gamma (b + 1 / 2) ^ (1 - l) *
          ((p ^ a) ^ l * (p ^ b) ^ (1 - l)) := by gcongr
      _ = _ := by ring
  refine hfx.trans ((Real.geom_mean_le_arith_mean2_weighted hl0.le hl1.le
    (n71_f_g_pos hp ha).le (n71_f_g_pos hp (by linarith)).le (by ring)).trans ?_)
  have h1 := mul_le_mul_of_nonneg_left (le_max_left (n71_f_g p a) (n71_f_g p b)) hl0.le
  have h2 := mul_le_mul_of_nonneg_left (le_max_right (n71_f_g p a) (n71_f_g p b)) hl1.le
  linarith

/-- `𝔐_J ≤ max` of the two ends. -/
lemma n71_f_MJ_le_max {J : ℕ} {r σ : ℝ} (hr : 0 < r) (hγ : 0 ≤ n71_gam σ) :
    n71_MJ J r σ ≤ max (n71_f_g (r / 0.385) (min (J : ℝ) (0.9 * n71_gam σ / r)))
      (n71_f_g (r / 0.385) J) := by
  have hm : 0 ≤ min (J : ℝ) (0.9 * n71_gam σ / r) := le_min (Nat.cast_nonneg J) (by positivity)
  refine csSup_le ⟨_, mem_image_of_mem _ ⟨min_le_left _ _, le_rfl⟩⟩ ?_
  rintro y ⟨x, hx, rfl⟩
  exact n71_f_g_le_max (by positivity) hm hx

lemma n71_f_MJ_nonneg {J : ℕ} {r σ : ℝ} (hr : 0 < r) (hγ : 0 ≤ n71_gam σ) :
    0 ≤ n71_MJ J r σ := by
  refine Real.sSup_nonneg fun y hy ↦ ?_
  obtain ⟨x, hx, rfl⟩ := hy
  have hm : 0 ≤ min (J : ℝ) (0.9 * n71_gam σ / r) := le_min (Nat.cast_nonneg J) (by positivity)
  exact (mul_pos (Real.Gamma_pos_of_pos (by linarith [hx.1])) (Real.rpow_pos_of_pos
    (by positivity) _)).le

lemma n71_f_gam_pos (σ : ℝ) : 0.02 ≤ n71_gam σ := by
  unfold n71_gam; linarith [le_max_left 0 (Vcl * σ / (2 * √(1 + σ ^ 2)) -
    Vcl * √(1 + σ ^ 2) / 16)]

/-- The end `x = J`: `Γ(J + ½)(tc)^J ≤ e³(J + ½)²(e/(κc))e^{(κ/t)(log(κc) − 1)}`. -/
lemma n71_f_gamJ {J : ℕ} (hJ : 1 ≤ J) {t κ c : ℝ} (ht : 0 < t) (hκ : 0 < κ) (hc : 0 < c)
    (hJt : (J : ℝ) * t ≤ κ) (hJ' : κ / t - 1 ≤ J) (hκc : κ * c ≤ Real.exp 1) :
    Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ) ≤
      Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * (Real.exp 1 / (κ * c)) *
        Real.exp (κ / t * (Real.log (κ * c) - 1)) := by
  have hJ0 : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hG := gamma_stirling (x := (J : ℝ)) (by linarith)
  set b := κ * c / Real.exp 1
  have hb0 : 0 < b := by positivity
  have hb1 : b ≤ 1 := by simp only [b]; rw [div_le_one (Real.exp_pos 1)]; exact hκc
  have hlb : Real.log b = Real.log (κ * c) - 1 := by
    simp only [b]; rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
  have hlb0 : Real.log b ≤ 0 := Real.log_nonpos hb0.le hb1
  -- `e^{J log J − J}(tc)^J ≤ b^J`
  have h1 : Real.exp ((J : ℝ) * Real.log J - J) * (t * c) ^ (J : ℝ) ≤
      Real.exp ((J : ℝ) * Real.log b) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have hJtc : (J : ℝ) * (t * c) ≤ κ * c := by nlinarith
    have hl : Real.log ((J : ℝ) * (t * c)) ≤ Real.log (κ * c) :=
      Real.log_le_log (by positivity) hJtc
    rw [Real.log_mul (by positivity) (by positivity)] at hl
    nlinarith
  have h2 : Real.exp ((J : ℝ) * Real.log b) ≤
      Real.exp (κ / t * Real.log b) * (Real.exp 1 / (κ * c)) := by
    have e : Real.exp 1 / (κ * c) = Real.exp (-Real.log b) := by
      rw [Real.exp_neg, Real.exp_log hb0]; simp only [b]; field_simp
    rw [e, ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    nlinarith
  calc Real.Gamma ((J : ℝ) + 1 / 2) * (t * c) ^ (J : ℝ)
      ≤ Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 * Real.exp ((J : ℝ) * Real.log J - J) *
          (t * c) ^ (J : ℝ) := by gcongr
    _ = Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 *
          (Real.exp ((J : ℝ) * Real.log J - J) * (t * c) ^ (J : ℝ)) := by ring
    _ ≤ Real.exp 3 * ((J : ℝ) + 1 / 2) ^ 2 *
          (Real.exp (κ / t * Real.log b) * (Real.exp 1 / (κ * c))) := by
        exact mul_le_mul_of_nonneg_left (h1.trans h2) (by positivity)
    _ = _ := by rw [hlb]; ring

/-- The end `x₀ = 0.9γ/r` (`γ ≤ 0.36`): `Γ(x₀ + ½)(r/R)^{x₀} ≤ e³(x₀ + ½)²e^{−γ/r}`. -/
lemma n71_f_gamx0 {r γ : ℝ} (hr : 0 < r) (hγ : 0 < γ) (hγ1 : γ ≤ 0.36)
    (hx : 1 / 2 ≤ 0.9 * γ / r) :
    n71_f_g (r / 0.385) (0.9 * γ / r) ≤
      Real.exp 3 * (0.9 * γ / r + 1 / 2) ^ 2 * Real.exp (-(γ / r)) := by
  set x := 0.9 * γ / r
  have hx0 : 0 < x := by positivity
  have hG := gamma_stirling hx
  have hl : Real.log (0.9 * γ / 0.385) ≤ 0.9 * γ / 0.385 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hxr : x * (r / 0.385) = 0.9 * γ / 0.385 := by simp only [x]; field_simp
  have h1 : Real.exp (x * Real.log x - x) * (r / 0.385) ^ x ≤ Real.exp (-(γ / r)) := by
    rw [Real.rpow_def_of_pos (by positivity), ← Real.exp_add]
    refine Real.exp_le_exp.2 ?_
    have e : x * Real.log x - x + Real.log (r / 0.385) * x =
        x * (Real.log (x * (r / 0.385)) - 1) := by
      rw [Real.log_mul hx0.ne' (by positivity)]; ring
    rw [e, hxr]
    have h2 : Real.log (0.9 * γ / 0.385) - 1 ≤ -(1 / 0.9) := by
      have : 0.9 * γ / 0.385 ≤ 0.9 * 0.36 / 0.385 := by gcongr
      have h0 : (0.9 * 0.36 / 0.385 : ℝ) ≤ 0.85 := by norm_num
      have h1 : (0.85 : ℝ) - 1 - 1 ≤ -(1 / 0.9) := by norm_num
      linarith
    have h3 : x * (Real.log (0.9 * γ / 0.385) - 1) ≤ x * (-(1 / 0.9)) :=
      mul_le_mul_of_nonneg_left h2 hx0.le
    have e2 : x * (-(1 / 0.9)) = -(γ / r) := by simp only [x]; field_simp
    linarith
  calc n71_f_g (r / 0.385) x = Real.Gamma (x + 1 / 2) * (r / 0.385) ^ x := rfl
    _ ≤ Real.exp 3 * (x + 1 / 2) ^ 2 * Real.exp (x * Real.log x - x) * (r / 0.385) ^ x := by
        gcongr
    _ = Real.exp 3 * (x + 1 / 2) ^ 2 * (Real.exp (x * Real.log x - x) * (r / 0.385) ^ x) := by
        ring
    _ ≤ _ := by gcongr

end MockTheta.N71
