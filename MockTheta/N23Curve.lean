module

public import MockTheta.N23Dir
public import MockTheta.N23Hol
public import MockTheta.N23Tau
public import MockTheta.N23T87
import Mathlib.Tactic

/-!
# Theorem 92 (v90): the difference `D` along the curves `d²rz = −w`

Notation of `MockTheta.N23Defs`: `Q = s⁴`, `r = s²`, `z = −ζ²`, `μ = d²r`.

* `n23_D`: `D(d, ζ) = Ĝ_d(ζ) − 𝒰_μ(z) − τ(d)·R_μ(z)`, which by the definitions is
  `Ĝ_d − K₁ + (z∂_z + λ(−μz) − λ_r(d) + 1)·R_μ`, the `D` of the proof of Theorem 92;
* `n23_D_mul`: the period `D(rd, ζ) = D(d, ζ)`;
* `n23_L_D`: `L₋₁D = 0` in `z`;
* `n23_F`: `F(d) = D(d, ω/(sd))`, the function `D̃` of Lemma P66 on the curve `d²rz = −ω²`;
* `n23_F_feq`: `d²·F(d) = −(w/(rQ))·F(rd) + (w/(rQ²))·F(r²d)`, `w = ω²`.
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.N20 MockTheta.V89

variable {s : ℂ}

/-- `D(d, ζ) = Ĝ_d(ζ) − 𝒰_μ(z) − τ(d)·R_μ(z)` with `μ = d²r`, `z = −ζ²` (v90, proof of
Theorem 92). -/
noncomputable def n23_D (s d ζ : ℂ) : ℂ :=
  n23_Ghat s d ζ - n20_U (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) -
    n23_tau s d * n20_R (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2)

/-- `F(d) = D(d, ω/(sd))`: the function `D̃` of Lemma P66 on the curve `d²rz = −ω²`. -/
noncomputable def n23_F (s ω d : ℂ) : ℂ := n23_D s d (ω / (s * d))

theorem n23_norm_sq_lt (hs : ‖s‖ < 1) : ‖s ^ 2‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs two_ne_zero

theorem n23_norm_four_lt (hs : ‖s‖ < 1) : ‖s ^ 4‖ < 1 := by
  rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hs (by norm_num)

/-- `Ĝ_{rd} = Ĝ_d`, by (m3). -/
theorem n23_Ghat_mul (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d : ℂ} (hd0 : d ≠ 0) (ζ : ℂ) :
    n23_Ghat s (s ^ 2 * d) ζ = n23_Ghat s d ζ := by
  have h : ∀ x : ℂ, n23_Theta s (s ^ 2 * d) x = n23_Theta s d x := fun x ↦
    appellLerch_mul_q (pow_ne_zero 2 hs0) (n23_norm_sq_lt hs) hd0
  simp only [n23_Ghat, n23_That, h]

/-- The period of `D` in the direction: `D(rd, ζ) = D(d, ζ)`. -/
theorem n23_D_mul (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -ζ ^ 2) ≠ 0) :
    n23_D s (s ^ 2 * d) ζ = n23_D s d ζ := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hμ0 : d ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hs0)
  have hz : -ζ ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ)
  rw [n23_D, n23_D, n23_Ghat_mul hs0 hs hd0, n23_tau_mul hs0 hs hd0 hd hμ,
    show (s ^ 2 * d) ^ 2 * s ^ 2 = s ^ 4 * (d ^ 2 * s ^ 2) by ring,
    n23_U_mul hQ0 (n23_norm_four_lt hs) hμ0 hμ hz hθ, n23_R_mul hQ0]

/-- `L₋₁D = 0` in `z = −ζ²` (the shifts `z/Q`, `z/Q²` are `ζ/s²`, `ζ/s⁴`). -/
theorem n23_L_D (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -ζ ^ 2) ≠ 0) :
    n23_D s d ζ - -ζ ^ 2 / s ^ 4 * n23_D s d (ζ / s ^ 2) +
      -ζ ^ 2 / (s ^ 4) ^ 2 * n23_D s d (ζ / s ^ 4) = 0 := by
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hμ0 : d ^ 2 * s ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hs0)
  have hz : -ζ ^ 2 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hζ)
  have hθ' : jTheta (s ^ 4) (d ^ 2 * s ^ 2 * ζ ^ 2) ≠ 0 := by
    have : jTheta (s ^ 4) (-(d ^ 2 * s ^ 2 * -ζ ^ 2)) ≠ 0 := hθ
    rwa [show -(d ^ 2 * s ^ 2 * -ζ ^ 2) = d ^ 2 * s ^ 2 * ζ ^ 2 by ring] at this
  have h1 := n23_L_Ghat hs0 hs hd0 hd hζ hθ'
  have h2 := n20c_L_U hQ0 hQ hμ0 hμ hz hθ
  have h3 := n20c_L_R hQ0 hQ hμ0 hμ hz hθ
  simp only [ve_L] at h2 h3
  have e1 : -(ζ / s ^ 2) ^ 2 = -ζ ^ 2 / s ^ 4 := by field_simp
  have e2 : -(ζ / s ^ 4) ^ 2 = -ζ ^ 2 / (s ^ 4) ^ 2 := by field_simp
  simp only [n23_D, e1, e2]
  linear_combination h1 - h2 - n23_tau s d * h3

/-- The points of the curve: `μz = −ω²`. -/
theorem n23_curve_mul (hs0 : s ≠ 0) {d : ℂ} (hd0 : d ≠ 0) (ω : ℂ) :
    d ^ 2 * s ^ 2 * -(ω / (s * d)) ^ 2 = -ω ^ 2 := by
  field_simp

/-- The equation of Lemma P66 on the curve `d²rz = −ω²`:
`d²·F(d) = −(ω²/(rQ))·F(rd) + (ω²/(rQ²))·F(r²d)`. -/
theorem n23_F_feq (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ω : ℂ} (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) :
    d ^ 2 * n23_F s ω d = -(ω ^ 2 / (s ^ 2 * s ^ 4)) * n23_F s ω (s ^ 2 * d) +
      ω ^ 2 / (s ^ 2 * (s ^ 4) ^ 2) * n23_F s ω ((s ^ 2) ^ 2 * d) := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hsd : s * d ≠ 0 := mul_ne_zero hs0 hd0
  have hζ : ω / (s * d) ≠ 0 := div_ne_zero hω0 hsd
  have hrd0 : s ^ 2 * d ≠ 0 := mul_ne_zero hr0 hd0
  -- the conditions at `rd`
  have hd' : ∀ k : ℤ, s ^ 2 * d ≠ (s ^ 2) ^ k := fun k h ↦ hd (k - 1) (by
    rw [zpow_sub_one₀ hr0, ← h]; field_simp)
  have hμ' : ∀ k : ℤ, (s ^ 2 * d) ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k := fun k h ↦ hμ (k - 1) (by
    rw [zpow_sub_one₀ hQ0, ← h]; field_simp)
  -- the poles
  have hθ : ∀ d' : ℂ, d' ≠ 0 →
      n20_theta (s ^ 4) (d' ^ 2 * s ^ 2 * -(ω / (s * d')) ^ 2) ≠ 0 := fun d' hd' ↦ by
    rw [n23_curve_mul hs0 hd', n20_theta, neg_neg]; exact hω
  have hθ0 := hθ d hd0
  have hθ1 : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -(ω / (s * d) / s ^ 2) ^ 2) ≠ 0 := by
    have h := n20c_theta_div_ne hQ0 hQ
      (mul_ne_zero (pow_ne_zero 2 hd0) hr0) (neg_ne_zero.mpr (pow_ne_zero 2 hζ)) hθ0
    rwa [show -(ω / (s * d)) ^ 2 / s ^ 4 = -(ω / (s * d) / s ^ 2) ^ 2 by field_simp] at h
  have hθ2 : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -(ω / (s * d) / s ^ 4) ^ 2) ≠ 0 := by
    have h := n20c_theta_div_ne hQ0 hQ
      (mul_ne_zero (pow_ne_zero 2 hd0) hr0)
      (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hζ hr0))) hθ1
    rwa [show -(ω / (s * d) / s ^ 2) ^ 2 / s ^ 4 = -(ω / (s * d) / s ^ 4) ^ 2 by
      field_simp] at h
  have hθ3 : n20_theta (s ^ 4) ((s ^ 2 * d) ^ 2 * s ^ 2 * -(ω / (s * d) / s ^ 4) ^ 2) ≠ 0 := by
    have h := hθ (s ^ 2 * d) hrd0
    rw [show ω / (s * (s ^ 2 * d)) = ω / (s * d) / s ^ 2 by field_simp] at h
    have h' := n20c_theta_div_ne hQ0 hQ
      (mul_ne_zero (pow_ne_zero 2 hrd0) hr0)
      (neg_ne_zero.mpr (pow_ne_zero 2 (div_ne_zero hζ hr0))) h
    rwa [show -(ω / (s * d) / s ^ 2) ^ 2 / s ^ 4 = -(ω / (s * d) / s ^ 4) ^ 2 by
      field_simp] at h'
  have hL := n23_L_D hs0 hs hd0 hd hμ hζ hθ0
  have p1 := n23_D_mul hs0 hs hd0 hd hμ (div_ne_zero hζ hr0) hθ1
  have p2 := n23_D_mul hs0 hs hd0 hd hμ (div_ne_zero hζ hQ0) hθ2
  have p3 := n23_D_mul hs0 hs hrd0 hd' hμ' (div_ne_zero hζ hQ0) hθ3
  have e1 : ω / (s * (s ^ 2 * d)) = ω / (s * d) / s ^ 2 := by field_simp
  have e2 : ω / (s * ((s ^ 2) ^ 2 * d)) = ω / (s * d) / s ^ 4 := by field_simp
  have e3 : (s ^ 2) ^ 2 * d = s ^ 2 * (s ^ 2 * d) := by ring
  simp only [n23_F]
  rw [e1, e2, e3, p3, p1, p2]
  have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd0
  generalize n23_D s d (ω / (s * d)) = D0 at hL ⊢
  generalize n23_D s d (ω / (s * d) / s ^ 2) = D1 at hL ⊢
  generalize n23_D s d (ω / (s * d) / s ^ 4) = D2 at hL ⊢
  have hD0 : D0 = -(ω / (s * d)) ^ 2 / s ^ 4 * D1 - -(ω / (s * d)) ^ 2 / (s ^ 4) ^ 2 * D2 := by
    linear_combination hL
  rw [hD0]
  field_simp
  ring

end MockTheta.N23
