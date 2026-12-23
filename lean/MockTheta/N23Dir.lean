module

public import MockTheta.N23Defs
import Mathlib.Tactic

/-!
# The regularised sum `𝒰_μ + t·R_μ` in terms of a second direction (v89, v90)

Notation of `MockTheta.N20T90`, `MockTheta.N20T90P51`. For the proof of Theorem 92 of v90 the
solutions `𝒰_μ + t·R_μ` are needed as functions of the direction `μ`. Lemma P51 (ii) of v83
expresses `K(z; μ, E)` by `K(z; μ′, E)` for a fixed second direction `μ′` and a theta quotient
(`n20c_K_sub`); here this is carried to `R_μ`, `K₁`, `z∂_zR_μ` and to the combination
`K₁ − (z∂_z + λ(−μz) − ℓ + 1)·R_μ = 𝒰_μ + (ℓ − ½ − λ(μ))·R_μ` (`n23_U_add_change`).

* `n23_X`: `X(z; μ, μ′) = μ′J³·j(μ/μ′)·j(−μμ′z)/(j(−μz)·j(−μ′z)·j(μ)·j(μ′))`, which is
  `𝔢(z; μ, μ′)/j(−z)` (`n20_ee`);
* `n23_K_mul`, `n23_R_mul`, `n23_K1_mul`, `n23_U_mul`: the period `μ → Bμ`;
* `n23_R_sub`, `n23_K1_sub`, `n23_deriv_R_sub`: the change of direction for `R_μ`, `K₁`,
  `∂_zR_μ`, without the condition `j(−z) ≠ 0` of `n20_R_sub`, `n20_K1_sub`;
* `n23_U_add_change`: the change of direction for `𝒰_μ + (ℓ − ½ − λ(μ))·R_μ`.
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.N20 MockTheta.V89

variable {B μ μ' : ℂ}

/-- `X(z; μ, μ′) = μ′J³·j(μ/μ′)·j(−μμ′z)/(j(−μz)·j(−μ′z)·j(μ)·j(μ′))`: the theta quotient of
Lemma P51 (ii) of v83 without the factor `j(−z)`. -/
noncomputable def n23_X (B μ μ' z : ℂ) : ℂ :=
  μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ') * jTheta B (-(μ * μ' * z)) /
    (jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ')

/-! ### The period in the direction -/

/-- `K(z; Bμ, E) = K(z; μ, E)`: the sum over the spiral `μB^ℤ` does not depend on the point of
the spiral. -/
theorem n23_K_mul (hB0 : B ≠ 0) (E μ z : ℂ) : n20_K B E (B * μ) z = n20_K B E μ z := by
  rw [n20_K, n20_K]
  congr 1
  rw [← (Equiv.subRight (1 : ℤ)).tsum_eq
    (fun n : ℤ ↦ n20_phiHat B E (μ * B ^ (-n)) / n20_theta B (μ * B ^ (-n) * z))]
  refine tsum_congr fun n ↦ ?_
  have e : μ * B ^ (-((Equiv.subRight (1 : ℤ)) n)) = B * μ * B ^ (-n) := by
    rw [Equiv.subRight_apply, show -(n - 1) = -n + 1 by ring, zpow_add_one₀ hB0]
    ring
  rw [e]

/-- `R_{Bμ} = R_μ`. -/
theorem n23_R_mul (hB0 : B ≠ 0) (μ z : ℂ) : n20_R B (B * μ) z = n20_R B μ z := by
  rw [n20_R, n20_R, n23_K_mul hB0]

/-- `K₁(z; Bμ) = K₁(z; μ)`. -/
theorem n23_K1_mul (hB0 : B ≠ 0) (μ z : ℂ) : n20_K1 B (B * μ) z = n20_K1 B μ z := by
  simp only [n20_K1, n23_K_mul hB0]

/-- `λ(Bt) = λ(t) − 1` for `t ∉ B^ℤ`. -/
theorem n23_lam_mul (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0) (hj : jTheta B t ≠ 0) :
    n20_lam B (B * t) = n20_lam B t - 1 := by
  have hBt : B * t ≠ 0 := mul_ne_zero hB0 ht
  have hj' : jTheta B (B * t) ≠ 0 := by
    rw [jTheta_mul_q hB0 hB ht]
    exact neg_ne_zero.mpr (div_ne_zero hj ht)
  have h := n20_lam_div hB0 hB hBt hj'
  rw [mul_div_cancel_left₀ t hB0] at h
  linear_combination -h

/-- `𝒰_{Bμ} = 𝒰_μ` off the poles (v89, Theorem 90, Remark 3). -/
theorem n23_U_mul (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) :
    n20_U B (B * μ) z = n20_U B μ z := by
  have hR : n20_R B (B * μ) = n20_R B μ := funext fun w ↦ n23_R_mul hB0 μ w
  have h1 := n23_lam_mul hB0 hB (neg_ne_zero.mpr (mul_ne_zero hμ0 hz)) hθ
  have h2 := n23_lam_mul hB0 hB hμ0 (jTheta_ne_zero hB0 hB hμ0 hμ)
  rw [n20_U, n20_U, hR, n23_K1_mul hB0, show -(B * μ * z) = B * -(μ * z) by ring, h1, h2]
  ring

/-! ### The change of direction -/

/-- `R_μ − R_μ′ = X·ρ(1/z)/J` off the two spirals (also on the lattice). -/
theorem n23_R_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0) :
    n20_R B μ z - n20_R B μ' z = n23_X B μ μ' z * n20_rho B (1 / z) / qPochhammerInf B B := by
  have h := n20c_K_sub hB0 hB (-1) hμ0 hμ hμ'0 hμ' hz hθ hθ'
  rw [neg_neg] at h
  rw [n20_R, n20_R, ← sub_div, h, n23_X]

/-- `K₁(μ) − K₁(μ′) = −X·ρ′(1/z)/(zJ)` off the two spirals (also on the lattice). -/
theorem n23_K1_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0) :
    n20_K1 B μ z - n20_K1 B μ' z =
      -(n23_X B μ μ' z * deriv (n20_rho B) (1 / z) / z) / qPochhammerInf B B := by
  have d0 := (n20c_differentiable_K hB0 hB hμ0 hμ hz (-1)).hasDerivAt
  have d0' := (n20c_differentiable_K hB0 hB hμ'0 hμ' hz (-1)).hasDerivAt
  have hsub := d0.fun_sub d0'
  have hρ' : HasDerivAt (n20_rho B) (deriv (n20_rho B) (1 / z)) (-(-1 : ℂ) / z) := by
    rw [neg_neg]; exact (n20c_differentiable_rho hB0 hB (1 / z)).hasDerivAt
  have hρ := (HasDerivAt.comp (h := fun E : ℂ ↦ -E / z) (-1) hρ'
    ((hasDerivAt_id' (-1 : ℂ)).fun_neg.div_const z)).const_mul
    (μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ') * jTheta B (-(μ * μ' * z)) /
      (jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ'))
  have key := hsub.unique (hρ.congr_of_eventuallyEq (Eventually.of_forall fun E ↦
    n20c_K_sub hB0 hB E hμ0 hμ hμ'0 hμ' hz hθ hθ'))
  rw [n20_K1, n20_K1, ← sub_div, key, n23_X]
  ring

/-- The conditions on `z` are open. -/
theorem n23_eventually_pt (hB : ‖B‖ < 1) {c : ℂ} (hc : c ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (h : jTheta B (-(c * z)) ≠ 0) : ∀ᶠ w in 𝓝 z, jTheta B (-(c * w)) ≠ 0 :=
  (n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.const_mul c).neg
    (neg_ne_zero.mpr (mul_ne_zero hc hz))).continuousAt.eventually_ne h

/-- `z∂_zX = X·[λ(−μμ′z) − λ(−μz) − λ(−μ′z)]`. -/
theorem n23_hasDerivAt_X (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ'0 : μ' ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (h1 : jTheta B (-(μ * z)) ≠ 0) (h2 : jTheta B (-(μ' * z)) ≠ 0)
    (h5 : jTheta B (-(μ * μ' * z)) ≠ 0) (h3 : jTheta B μ ≠ 0) (h4 : jTheta B μ' ≠ 0) :
    HasDerivAt (n23_X B μ μ')
      (n23_X B μ μ' z * (n20_lam B (-(μ * μ' * z)) - n20_lam B (-(μ * z)) -
        n20_lam B (-(μ' * z))) / z) z := by
  have d5 := n20c_hasDerivAt_jTheta_neg_mul hB (mul_ne_zero hμ0 hμ'0) hz h5
  have d1 := n20c_hasDerivAt_jTheta_neg_mul hB hμ0 hz h1
  have d2 := n20c_hasDerivAt_jTheta_neg_mul hB hμ'0 hz h2
  have hnum := d5.const_mul (μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ'))
  have hden := ((d1.fun_mul d2).mul_const (jTheta B μ)).mul_const (jTheta B μ')
  have h := hnum.fun_div hden (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)
  refine (show HasDerivAt (n23_X B μ μ') _ z from h).congr_deriv ?_
  rw [n23_X]
  generalize n20_lam B (-(μ * μ' * z)) = l5
  generalize n20_lam B (-(μ * z)) = l1
  generalize n20_lam B (-(μ' * z)) = l2
  generalize jTheta B (-(μ * μ' * z)) = j5 at h5 ⊢
  generalize jTheta B (-(μ * z)) = j1 at h1 ⊢
  generalize jTheta B (-(μ' * z)) = j2 at h2 ⊢
  generalize jTheta B μ = j3 at h3 ⊢
  generalize jTheta B μ' = j4 at h4 ⊢
  field_simp
  ring

/-- `∂_zR_μ − ∂_zR_μ′ = [X·(λ(−μμ′z) − λ(−μz) − λ(−μ′z))·ρ(1/z) − X·ρ′(1/z)/z]/(zJ)`. -/
theorem n23_deriv_R_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (h5 : jTheta B (-(μ * μ' * z)) ≠ 0) :
    deriv (n20_R B μ) z - deriv (n20_R B μ') z =
      (n23_X B μ μ' z * (n20_lam B (-(μ * μ' * z)) - n20_lam B (-(μ * z)) -
          n20_lam B (-(μ' * z))) * n20_rho B (1 / z) -
        n23_X B μ μ' z * deriv (n20_rho B) (1 / z) / z) / (z * qPochhammerInf B B) := by
  have hJ := qPochhammerInf_self_ne_zero hB
  have h3 := jTheta_ne_zero hB0 hB hμ0 hμ
  have h4 := jTheta_ne_zero hB0 hB hμ'0 hμ'
  have dR := (n20c_differentiableAt_R hB0 hB hμ0 hμ hz hθ).hasDerivAt
  have dR' := (n20c_differentiableAt_R hB0 hB hμ'0 hμ' hz hθ').hasDerivAt
  have dX := n23_hasDerivAt_X hB hμ0 hμ'0 hz hθ hθ' h5 h3 h4
  have hinv : HasDerivAt (fun w : ℂ ↦ 1 / w) (-(z ^ 2)⁻¹) z := by
    simpa [one_div] using hasDerivAt_inv hz
  have dρ := HasDerivAt.comp (h := fun w : ℂ ↦ 1 / w) z
    (n20c_differentiable_rho hB0 hB (1 / z)).hasDerivAt hinv
  have hprod := (dX.fun_mul dρ).div_const (qPochhammerInf B B)
  have hev : (fun w ↦ n20_R B μ w - n20_R B μ' w) =ᶠ[𝓝 z]
      fun w ↦ n23_X B μ μ' w * (n20_rho B ∘ fun w : ℂ ↦ 1 / w) w / qPochhammerInf B B := by
    filter_upwards [eventually_ne_nhds hz, n23_eventually_pt hB hμ0 hz hθ,
      n23_eventually_pt hB hμ'0 hz hθ'] with w hw hw1 hw2
    exact n23_R_sub hB0 hB hμ0 hμ hμ'0 hμ' hw hw1 hw2
  have key := (dR.fun_sub dR').unique (hprod.congr_of_eventuallyEq hev)
  rw [key, Function.comp_apply]
  field_simp
  ring

/-- **The change of direction for the solutions with poles on one spiral.** For a constant `ℓ`,
`𝒰_μ + (ℓ − ½ − λ(μ))·R_μ = K₁ − (z∂_z + λ(−μz) − ℓ + 1)·R_μ` is, in terms of a second
direction `μ′`,
`K₁(μ′) − z∂_zR_μ′ − (λ(−μz) − ℓ + 1)·R_μ′ − (ρ(1/z)/J)·X·[λ(−μμ′z) − λ(−μ′z) − ℓ + 1]`,
for `z ≠ 0` off the two spirals and with `j(−μμ′z) ≠ 0`. -/
theorem n23_U_add_change (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (h5 : jTheta B (-(μ * μ' * z)) ≠ 0) (ℓ : ℂ) :
    n20_U B μ z + (ℓ - 1 / 2 - n20_lam B μ) * n20_R B μ z =
      n20_K1 B μ' z - z * deriv (n20_R B μ') z -
        (n20_lam B (-(μ * z)) - ℓ + 1) * n20_R B μ' z -
        n20_rho B (1 / z) / qPochhammerInf B B * n23_X B μ μ' z *
          (n20_lam B (-(μ * μ' * z)) - n20_lam B (-(μ' * z)) - ℓ + 1) := by
  have hJ := qPochhammerInf_self_ne_zero hB
  have e1 := n23_R_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ'
  have e2 := n23_K1_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ'
  have e3 := n23_deriv_R_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ' h5
  have e1' : n20_R B μ z = n20_R B μ' z +
      n23_X B μ μ' z * n20_rho B (1 / z) / qPochhammerInf B B := by linear_combination e1
  have e2' : n20_K1 B μ z = n20_K1 B μ' z +
      -(n23_X B μ μ' z * deriv (n20_rho B) (1 / z) / z) / qPochhammerInf B B := by
    linear_combination e2
  have e3' : deriv (n20_R B μ) z = deriv (n20_R B μ') z +
      (n23_X B μ μ' z * (n20_lam B (-(μ * μ' * z)) - n20_lam B (-(μ * z)) -
          n20_lam B (-(μ' * z))) * n20_rho B (1 / z) -
        n23_X B μ μ' z * deriv (n20_rho B) (1 / z) / z) / (z * qPochhammerInf B B) := by
    linear_combination e3
  rw [n20_U, e1', e2', e3']
  field_simp
  ring

end MockTheta.N23
