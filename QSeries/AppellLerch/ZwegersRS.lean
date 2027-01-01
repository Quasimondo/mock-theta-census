module

public import QSeries.AppellLerch.ZwegersR
public import QSeries.AppellLerch.ZwegersMuS
import Mathlib.Tactic

/-!
# Zwegers' `R(u; τ)` under `S`: Proposition 1.9 (7) of the thesis

For `Im τ > 0`, `s = (−iτ)^{1/2}` (principal branch) and every `u ∈ ℂ`,

  `zwR_S`: `(1/s)·e^{πiu²/τ}·R(u/τ; −1/τ) + R(u; τ) = h(u; τ)`,

with `h = mordellH` the Mordell integral.

Proof (a holomorphic variant of Zwegers' argument). With the two-variable function `zwR2` of
`QSeries.AppellLerch.ZwegersR`, put `Φ̌(z, w) = (1/s)e^{πiz²/τ}R₂(−1/τ; z/τ, w/τ̄) +
R₂(τ; z, w) − h(z; τ)`. By `hasDerivAt_zwR2_right`, the `ϑ`-transformation (`zwTheta_S` at
`−τ̄`) and `zwTheta_neg`, `∂_w Φ̌ = 0` (`hasDerivAt_zwPhi2_right`), so
`Φ(u) = Φ̌(u, ū) = Φ̌(u, 0)` is entire. From the elliptic laws of `R` and of `h`,
`Φ(u + 1) = −Φ(u)` and `Φ(u + τ) = −e^{2πiu+πiτ}Φ(u)`; hence `e^{πiu}Φ(u)` is an entire function
with multipliers `1` and `e^{2πi(u+τ+1/2)}`, which vanishes (`eq_zero_of_quasi_periodic`).
-/

@[expose] public section

open Complex Filter Topology Real QSeries.Indefinite

namespace QSeries.AppellLerch

/-- `ϑ(−z; τ) = −ϑ(z; τ)`. -/
theorem zwTheta_neg (z τ : ℂ) : zwTheta (-z) τ = -zwTheta z τ := by
  rw [zwTheta, zwTheta, ← tsum_neg, ← ((Equiv.neg ℤ).trans (Equiv.subRight (1 : ℤ))).tsum_eq]
  refine tsum_congr fun m ↦ ?_
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  have e : π * I * (((-m - 1 : ℤ) : ℂ) + 1 / 2) ^ 2 * τ +
      2 * π * I * (((-m - 1 : ℤ) : ℂ) + 1 / 2) * (-z + 1 / 2) =
      (π * I * ((m : ℂ) + 1 / 2) ^ 2 * τ + 2 * π * I * ((m : ℂ) + 1 / 2) * (z + 1 / 2) +
        π * I) + ((-m - 1 : ℤ) : ℂ) * (2 * π * I) := by push_cast; ring
  rw [e, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add,
    Complex.exp_pi_mul_I]
  ring

lemma zw_sqrt_sq (τ : ℂ) : ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = -I * τ := by
  rw [show (1 / 2 : ℂ) = (2 : ℂ)⁻¹ by norm_num]
  exact cpow_ofNat_inv_pow _ 2

lemma zw_sqrt_conj {τ : ℂ} (hτ : 0 < τ.im) :
    (I * (starRingEnd ℂ) τ) ^ (1 / 2 : ℂ) = (starRingEnd ℂ) ((-I * τ) ^ (1 / 2 : ℂ)) := by
  have hx : (I * (starRingEnd ℂ) τ).arg ≠ π := by
    rw [Ne, arg_eq_pi_iff]
    intro h
    have : (I * (starRingEnd ℂ) τ).re = τ.im := by simp
    linarith [h.1]
  have h := cpow_conj (I * (starRingEnd ℂ) τ) (1 / 2) hx
  rw [show (starRingEnd ℂ) (1 / 2 : ℂ) = 1 / 2 by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; ring, conj_ofReal],
    show (starRingEnd ℂ) (I * (starRingEnd ℂ) τ) = -I * τ by simp] at h
  exact h

lemma zw_sqrt_mul_conj (τ : ℂ) :
    (-I * τ) ^ (1 / 2 : ℂ) * (starRingEnd ℂ) ((-I * τ) ^ (1 / 2 : ℂ)) = (‖τ‖ : ℂ) := by
  rw [mul_conj', ← ofReal_pow, ← norm_pow, zw_sqrt_sq]
  simp

lemma zw_inv_im (τ : ℂ) : (-1 / τ).im = τ.im / ‖τ‖ ^ 2 := by
  rw [neg_div, neg_im, one_div, inv_im, neg_div, neg_neg, normSq_eq_norm_sq]

lemma zw_sqrt_inv_im {τ : ℂ} (hτ : 0 < τ.im) : √(2 * (-1 / τ).im) = √(2 * τ.im) / ‖τ‖ := by
  rw [zw_inv_im, show 2 * (τ.im / ‖τ‖ ^ 2) = 2 * τ.im / ‖τ‖ ^ 2 by ring,
    Real.sqrt_div (by linarith), Real.sqrt_sq (norm_nonneg τ)]

/-- The two-variable function `Φ̌(z, w)` whose value at `w = ū` is
`(1/s)e^{πiu²/τ}R(u/τ; −1/τ) + R(u; τ) − h(u; τ)`. -/
noncomputable def zwPhi2 (τ z w : ℂ) : ℂ :=
  1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ) *
      zwR2 (-1 / τ) (z / τ) (w / (starRingEnd ℂ) τ) + zwR2 τ z w - mordellH z τ

/-- The exponent identity behind `∂_w Φ̌ = 0`. -/
lemma zw_phi2_exp {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) :
    cexp (π * I * z ^ 2 / τ) *
      cexp (π * (z / τ - w / (starRingEnd ℂ) τ) ^ 2 / (2 * ((τ.im : ℂ) / (‖τ‖ : ℂ) ^ 2))) *
        cexp (π * I * w ^ 2 / -(starRingEnd ℂ) τ) =
      cexp (π * (z - w) ^ 2 / (2 * τ.im)) := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hc0 : (starRingEnd ℂ) τ ≠ 0 := (map_ne_zero _).2 hτ0
  have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
  have ht2 : (‖τ‖ : ℂ) ^ 2 = τ * (starRingEnd ℂ) τ := (mul_conj' τ).symm
  have hc : (starRingEnd ℂ) τ = τ - 2 * I * τ.im := by
    apply Complex.ext <;> simp; ring
  rw [← Complex.exp_add, ← Complex.exp_add, ht2]
  congr 1
  field_simp
  rw [hc]
  ring_nf

/-- The constant identity behind `∂_w Φ̌ = 0`. -/
lemma zw_phi2_const (s σ t y r c E X : ℂ) (hs : s ≠ 0) (_ht : t ≠ 0) (hy : y ≠ 0) (hc : c ≠ 0)
    (hσ : t * σ = I * s * c) :
    1 / s * (-(r / t / (y / t ^ 2)) * (-I * σ * (-X)) * (1 / c)) * E + -(r / y) * E * X = 0 := by
  field_simp
  linear_combination (-r * X * E * I) * hσ + (-r * X * E * s * c) * I_sq

theorem hasDerivAt_zwPhi2_right {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) :
    HasDerivAt (fun w ↦ zwPhi2 τ z w) 0 w := by
  have hτ' := mordell_inv_im hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have hc0 : (starRingEnd ℂ) τ ≠ 0 := (map_ne_zero _).2 hτ0
  have hT : 0 < (-(starRingEnd ℂ) τ).im := by simpa using hτ
  have h1 := (hasDerivAt_zwR2_right hτ' (z / τ) (w / (starRingEnd ℂ) τ)).comp w
    ((hasDerivAt_id w).div_const ((starRingEnd ℂ) τ))
  have h2 := hasDerivAt_zwR2_right hτ z w
  have h := ((h1.const_mul (1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * z ^ 2 / τ))).add
    h2).sub_const (mordellH z τ)
  convert h using 1
  · funext w; simp only [zwPhi2, Function.comp_apply, id, Pi.add_apply]
  · rw [show -(w / (starRingEnd ℂ) τ) = w / -(starRingEnd ℂ) τ by rw [div_neg],
      show -(starRingEnd ℂ) (-1 / τ) = -1 / -(starRingEnd ℂ) τ by
        simp only [map_div₀, map_neg, map_one, div_neg],
      zwTheta_S w hT, show -I * -(starRingEnd ℂ) τ = I * (starRingEnd ℂ) τ by ring,
      zw_sqrt_conj hτ, show zwTheta w (-(starRingEnd ℂ) τ) = -zwTheta (-w) (-(starRingEnd ℂ) τ)
        by rw [← zwTheta_neg, neg_neg], zw_sqrt_inv_im hτ, zw_inv_im]
    have hE := zw_phi2_exp hτ z w
    have hσ : (‖τ‖ : ℂ) * (starRingEnd ℂ) ((-I * τ) ^ (1 / 2 : ℂ)) =
        I * (-I * τ) ^ (1 / 2 : ℂ) * (starRingEnd ℂ) τ := by
      have hsc := zw_sqrt_mul_conj τ
      have hσ2 : (starRingEnd ℂ) ((-I * τ) ^ (1 / 2 : ℂ)) ^ 2 = I * (starRingEnd ℂ) τ := by
        rw [← map_pow, zw_sqrt_sq]; simp
      linear_combination (-(starRingEnd ℂ) ((-I * τ) ^ (1 / 2 : ℂ))) * hsc +
        (-I * τ) ^ (1 / 2 : ℂ) * hσ2
    have hn : (‖τ‖ : ℂ) ≠ 0 := by exact_mod_cast (norm_ne_zero_iff.2 hτ0)
    have hy : (τ.im : ℂ) ≠ 0 := by exact_mod_cast hτ.ne'
    have key := zw_phi2_const ((-I * τ) ^ (1 / 2 : ℂ)) ((starRingEnd ℂ) ((-I * τ) ^ (1 / 2 : ℂ)))
      (‖τ‖ : ℂ) (τ.im : ℂ) ((√(2 * τ.im) : ℝ) : ℂ) ((starRingEnd ℂ) τ)
      (cexp (π * (z - w) ^ 2 / (2 * τ.im))) (zwTheta (-w) (-(starRingEnd ℂ) τ))
      (zw_sqrt_ne_zero hτ) hn hy hc0 hσ
    rw [← hE] at key
    push_cast
    linear_combination -key + (-((√(2 * τ.im) : ℝ) : ℂ) / τ.im *
      zwTheta (-w) (-(starRingEnd ℂ) τ)) * hE

theorem zwPhi2_eq {τ : ℂ} (hτ : 0 < τ.im) (z w : ℂ) : zwPhi2 τ z w = zwPhi2 τ z 0 :=
  is_const_of_deriv_eq_zero (f := fun w ↦ zwPhi2 τ z w)
    (fun w ↦ (hasDerivAt_zwPhi2_right hτ z w).differentiableAt)
    (fun w ↦ (hasDerivAt_zwPhi2_right hτ z w).deriv) w 0

theorem differentiable_zwPhi2 {τ : ℂ} (hτ : 0 < τ.im) :
    Differentiable ℂ fun u ↦ zwPhi2 τ u 0 := by
  have hτ' := mordell_inv_im hτ
  unfold zwPhi2
  exact ((((differentiable_const _).mul (by fun_prop)).mul
    ((differentiable_zwR2_left hτ' _).comp (by fun_prop))).add
    (differentiable_zwR2_left hτ 0)).sub (differentiable_mordellH hτ)

/-- `Φ(u) = (1/s)e^{πiu²/τ}R(u/τ; −1/τ) + R(u; τ) − h(u; τ)`. -/
noncomputable def zwRS (u τ : ℂ) : ℂ :=
  1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) * zwR (u / τ) (-1 / τ) + zwR u τ -
    mordellH u τ

lemma zwRS_eq {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) : zwRS u τ = zwPhi2 τ u 0 := by
  rw [← zwPhi2_eq hτ u ((starRingEnd ℂ) u), zwRS, zwPhi2, zwR_eq_zwR2, zwR_eq_zwR2, map_div₀]

theorem zwRS_add_one {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) : zwRS (u + 1) τ = -zwRS u τ := by
  have hτ' := mordell_inv_im hτ
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have ha := zwR_add_tau (u / τ - (-1 / τ)) hτ'
  rw [sub_add_cancel] at ha
  have hb := mordellH_add_one u hτ
  have hr := zwR_add_one u τ
  have he1 : cexp (π * I * (u + 1) ^ 2 / τ) *
      cexp (-(2 * π * I * (u / τ - (-1 / τ))) - π * I * (-1 / τ)) = cexp (π * I * u ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have he2 : cexp (π * I * (u + 1) ^ 2 / τ) *
      cexp (-(π * I * (u / τ - (-1 / τ))) - π * I * (-1 / τ) / 4) =
        cexp (π * I * (u + 1 / 2) ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  rw [zwRS, zwRS, show (u + 1) / τ = u / τ - (-1 / τ) by field_simp; ring, hr]
  set s := (-I * τ) ^ (1 / 2 : ℂ)
  linear_combination (1 / s * cexp (π * I * (u + 1) ^ 2 / τ)) * ha -
    (1 / s * zwR (u / τ) (-1 / τ)) * he1 + (2 / s) * he2 - hb

theorem zwRS_add_tau {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    zwRS (u + τ) τ = -cexp (2 * π * I * u + π * I * τ) * zwRS u τ := by
  have hτ0 : τ ≠ 0 := fun h ↦ by simp [h] at hτ
  have ha := zwR_add_tau u hτ
  have hb := mordellH_add_tau u hτ
  have hr := zwR_add_one (u / τ) (-1 / τ)
  have hEz : cexp (π * I * (u + τ) ^ 2 / τ) =
      cexp (2 * π * I * u + π * I * τ) * cexp (π * I * u ^ 2 / τ) := by
    rw [← Complex.exp_add]; congr 1; field_simp; ring
  have hFf : cexp (2 * π * I * u + π * I * τ) * cexp (-(2 * π * I * u) - π * I * τ) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; ring
  rw [zwRS, zwRS, show (u + τ) / τ = u / τ + 1 by field_simp, hr]
  set s := (-I * τ) ^ (1 / 2 : ℂ)
  set F := cexp (2 * π * I * u + π * I * τ)
  linear_combination (-(1 / s) * zwR (u / τ) (-1 / τ)) * hEz + F * ha - F * hb -
    (zwR (u + τ) τ - mordellH (u + τ) τ) * hFf

/-- **Proposition 1.9 (7)** (Zwegers): for `Im τ > 0` and all `u`,
`(1/√(−iτ))·e^{πiu²/τ}·R(u/τ; −1/τ) + R(u; τ) = h(u; τ)`. -/
theorem zwR_S {τ : ℂ} (hτ : 0 < τ.im) (u : ℂ) :
    1 / (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * u ^ 2 / τ) * zwR (u / τ) (-1 / τ) + zwR u τ =
      mordellH u τ := by
  have hF : Differentiable ℂ fun u ↦ cexp (π * I * u) * zwPhi2 τ u 0 :=
    (by fun_prop : Differentiable ℂ fun u : ℂ ↦ cexp (π * I * u)).mul (differentiable_zwPhi2 hτ)
  have h1 : ∀ u, cexp (π * I * (u + 1)) * zwPhi2 τ (u + 1) 0 = cexp (π * I * u) * zwPhi2 τ u 0 := by
    intro u
    rw [← zwRS_eq hτ, ← zwRS_eq hτ, zwRS_add_one hτ,
      cexp_eq_neg (show π * I * (u + 1) = π * I * u + π * I by ring)]
    ring
  have h2 : ∀ u, cexp (π * I * (u + τ)) * zwPhi2 τ (u + τ) 0 =
      cexp (2 * π * I * (u + (τ + 1 / 2))) * (cexp (π * I * u) * zwPhi2 τ u 0) := by
    intro u
    rw [← zwRS_eq hτ, ← zwRS_eq hτ, zwRS_add_tau hτ]
    have e : cexp (2 * π * I * (u + (τ + 1 / 2))) * cexp (π * I * u) =
        -(cexp (π * I * (u + τ)) * cexp (2 * π * I * u + π * I * τ)) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      exact cexp_eq_neg (by ring)
    linear_combination (-zwRS u τ) * e
  have h0 := eq_zero_of_quasi_periodic hF hτ h1 h2 u
  rw [← zwRS_eq hτ, mul_eq_zero] at h0
  have := h0.resolve_left (Complex.exp_ne_zero _)
  rw [zwRS, sub_eq_zero] at this
  exact this

end QSeries.AppellLerch
