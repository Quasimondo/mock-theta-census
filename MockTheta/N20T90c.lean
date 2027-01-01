module

public import MockTheta.N20T90b
public import QSeries.AppellLerch.ThetaLog
public import Mathlib.Analysis.Complex.Cardinality
import Mathlib.Tactic

/-!
# Theorem 90 (c), (d) (v89): the identities

Notation of `MockTheta.N20T90`, `MockTheta.N20T90P51`. New: `n20_SB`,
`S_B(ν) = Σ_{n∈ℤ} νBⁿ/(1 − νBⁿ)²` (v84); it is `−P(ν; B)` with `QSeries.AppellLerch.weierP`.

Results (the identities of Theorem 90 (c), (d); the statements about poles are not here):

* `n20_U_eq_Gt`: `𝒰_μ = 𝒢̃_μ + [λ(−z) − λ(−μz) + λ(μ) − ½]·R_μ − μ∂_μR_μ`;
* `n20_dR_closed`: `μ∂_μR_μ = −μJ⁵·j(−μ²z)·j(−z)·n(z)/(j(−μz)²·j(μ)²)`;
* `n20_K1_sub`: `K₁(μ) − K₁(μ′) = (𝔢/J)·(z∂_z + λ(−z))n`;
* `n20_lemmaP52_a`: Lemma P52 (a) of v84, `m(1, B, ν) − m(1, B, ν′) = [S_B(ν′) − S_B(ν)]/J³`;
* `n20_Gt_sub`: `𝒢̃_μ − 𝒢̃_μ′ = [S_B(μ′) − S_B(μ)]·n/J`;
* `n20_Gt_inv`: `𝒢̃_μ = 𝒢̃_{1/μ}`; `n20_Gcirc`: `𝒢̃_μ + S_B(μ)·n/J` does not depend on `μ`;
* `n20_lam_inv`: (λ2) of v89; `n20_ee_beta`: the product `𝔢β` is the constant
  `μ′J⁶·j(μ/μ′)·j(μμ′)/(j(μ)²·j(μ′)²) = J³[m(1, B, μ) − m(1, B, μ′)] = S_B(μ′) − S_B(μ)`.

The proof of `n20_Gt_sub` is not the argument of the text (the elliptic function `𝔢β` is
constant): with `λ = L` (`n20c_lam_eq_thetaL`, `QSeries.AppellLerch.thetaL`) the three terms
`−z∂_z𝔢`, `μ∂_μR_μ·J/n`, `−μ′∂_μ′R_μ′·J/n` are `P(−μz) − P(−μ′z)`, `P(μ) − P(−μz)`,
`P(−μ′z) − P(μ′)` by `thetaEll_sub` and `weierP_sub`, for `j(−μμ′z) ≠ 0`; this condition is
removed with a third direction.
-/

@[expose] public section

namespace MockTheta.N20

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.V89

variable {B μ μ' : ℂ}

/-- `S_B(ν) = Σ_{n∈ℤ} νBⁿ/(1 − νBⁿ)²` (v84). -/
noncomputable def n20_SB (B ν : ℂ) : ℂ := ∑' n : ℤ, ν * B ^ n / (1 - ν * B ^ n) ^ 2

/-- `S_B = −P(·; B)`. -/
theorem n20c_SB_eq (B ν : ℂ) : n20_SB B ν = -weierP B ν := by
  rw [weierP, neg_neg]
  rfl

/-! ### (d) -/

/-- **Theorem 90 (d)** (v89), the relation of the two regularised sums:
`𝒰_μ = 𝒢̃_μ + [λ(−z) − λ(−μz) + λ(μ) − ½]·R_μ − μ∂_μR_μ` (the definitions). -/
theorem n20_U_eq_Gt (B μ z : ℂ) :
    n20_U B μ z = n20_Gt B μ z +
      (n20_lam B (-z) - n20_lam B (-(μ * z)) + n20_lam B μ - 1 / 2) * n20_R B μ z -
      μ * deriv (fun m ↦ n20_R B m z) μ := by
  simp only [n20_U, n20_Gt]
  ring

/-- **Theorem 90 (d)** (v89), the closed form:
`μ∂_μR_μ = −μJ⁵·j(−μ²z)·j(−z)·n(z)/(j(−μz)²·j(μ)²)`, off the poles and off the lattice. -/
theorem n20_dR_closed (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) (hz1 : jTheta B (-z) ≠ 0) :
    μ * deriv (fun m ↦ n20_R B m z) μ =
      -(μ * qPochhammerInf B B ^ 5 * jTheta B (-(μ ^ 2 * z)) * jTheta B (-z) * n20_flat B z /
        (jTheta B (-(μ * z)) ^ 2 * jTheta B μ ^ 2)) := by
  rw [(n20c_hasDerivAt_R_dir hB0 hB hμ0 hμ hz hθ).deriv, n20_flat, pow_two μ]
  generalize jTheta B (-z) = jz at hz1 ⊢
  generalize jTheta B (-(μ * z)) ^ 2 * jTheta B μ ^ 2 = d
  field_simp

/-! ### `ρ` and `n` are holomorphic -/

/-- `ρ` is entire. -/
theorem n20c_differentiable_rho (hB0 : B ≠ 0) (hB : ‖B‖ < 1) : Differentiable ℂ (n20_rho B) := by
  intro u₀
  have hU : IsOpen (Metric.ball (0 : ℂ) (‖u₀‖ + 1)) := Metric.isOpen_ball
  have hu₀ : u₀ ∈ Metric.ball (0 : ℂ) (‖u₀‖ + 1) := by simp
  have hd : DifferentiableOn ℂ (n20_rho B) (Metric.ball 0 (‖u₀‖ + 1)) := by
    change DifferentiableOn ℂ
      (fun u ↦ ∑' j : ℕ, (-1) ^ j * B ^ (j ^ 2) * u ^ j / qPochhammer B B j) _
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun j ↦ ‖eulerCoeff B j * ((‖u₀‖ + 1 : ℝ) : ℂ) ^ j‖)
      (summable_norm_eulerCoeff_mul_pow hB0 hB _) (fun j ↦ ?_) hU fun j u hu ↦ ?_
    · exact (((differentiable_id.pow j).const_mul _).div_const _).differentiableOn
    · have hu' : ‖u‖ ≤ ‖u₀‖ + 1 := (mem_ball_zero_iff.mp hu).le
      have h1 : ‖B‖ ^ (j + 1).choose 2 ≤ 1 := pow_le_one₀ (norm_nonneg _) hB.le
      rw [n20c_rho_term, norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      calc ‖eulerCoeff B j‖ * ‖u‖ ^ j * ‖B‖ ^ (j + 1).choose 2
          ≤ ‖eulerCoeff B j‖ * ‖u‖ ^ j * 1 := by gcongr
        _ ≤ ‖eulerCoeff B j‖ * (‖u₀‖ + 1) ^ j := by rw [mul_one]; gcongr
  exact (hd u₀ hu₀).differentiableAt (hU.mem_nhds hu₀)

/-- The derivative of the flat solution `n(z) = ρ(1/z)/j(−z)`. -/
theorem n20c_hasDerivAt_flat (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {z : ℂ} (hz : z ≠ 0)
    (hz1 : jTheta B (-z) ≠ 0) :
    HasDerivAt (n20_flat B)
      ((deriv (n20_rho B) (1 / z) * (-(z ^ 2)⁻¹) * jTheta B (-z) -
        n20_rho B (1 / z) * (deriv (jTheta B) (-z) * -1)) / jTheta B (-z) ^ 2) z := by
  have hinv : HasDerivAt (fun w : ℂ ↦ 1 / w) (-(z ^ 2)⁻¹) z := by
    simpa [one_div] using hasDerivAt_inv hz
  have hnum := HasDerivAt.comp (h := fun w : ℂ ↦ 1 / w) z
    (n20c_differentiable_rho hB0 hB (1 / z)).hasDerivAt hinv
  have hden := HasDerivAt.comp (h := fun w : ℂ ↦ -w) z
    (differentiableAt_jTheta hB (neg_ne_zero.mpr hz)).hasDerivAt (hasDerivAt_id' z).fun_neg
  exact hnum.fun_div hden hz1

/-- **Theorem 90 (c)** (v89), the difference of the finite parts:
`K₁(μ) − K₁(μ′) = (𝔢/J)·(z∂_z + λ(−z))n`, off the poles and off the lattice. -/
theorem n20_K1_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (hz1 : jTheta B (-z) ≠ 0) :
    n20_K1 B μ z - n20_K1 B μ' z = n20_ee B μ μ' z / qPochhammerInf B B *
      (z * deriv (n20_flat B) z + n20_lam B (-z) * n20_flat B z) := by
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
  rw [n20_K1, n20_K1, ← sub_div, key, (n20c_hasDerivAt_flat hB0 hB hz hz1).deriv, n20_ee,
    n20_lam, n20_flat]
  have hJ := qPochhammerInf_self_ne_zero hB
  generalize jTheta B (-z) = jz at hz1 ⊢
  generalize jTheta B (-(μ * z)) * jTheta B (-(μ' * z)) * jTheta B μ * jTheta B μ' = d
  generalize deriv (n20_rho B) (1 / z) = ρ'
  generalize deriv (jTheta B) (-z) = j'
  generalize n20_rho B (1 / z) = ρ
  field_simp
  ring

/-! ### `λ = L` -/

/-- `λ(t) = L(t; B)`, the Lambert series of the logarithmic derivative of `j`. -/
theorem n20c_lam_eq_thetaL (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0)
    (hj : ∀ k : ℤ, t ≠ B ^ k) : n20_lam B t = thetaL B t := by
  have h1 : ∀ i : ℕ, t * B ^ i ≠ 1 := fun i h ↦ hj (-(i : ℤ)) (by
    rw [zpow_neg, zpow_natCast]; exact eq_inv_of_mul_eq_one_left h)
  have h2 : ∀ i : ℕ, B / t * B ^ i ≠ 1 := fun i h ↦ hj (i + 1) (by
    rw [zpow_add_one₀ hB0, zpow_natCast]
    field_simp at h
    linear_combination -h)
  have d1 := n20c_hasDerivAt_qPochhammerInf hB h1
  have d2 := n20c_hasDerivAt_qPochhammerInf hB h2
  have dinv : HasDerivAt (fun w : ℂ ↦ B / w) (B * -(t ^ 2)⁻¹) t := by
    simpa [div_eq_mul_inv] using (hasDerivAt_inv ht).const_mul B
  have d3 : HasDerivAt (fun w : ℂ ↦ qPochhammerInf (B / w) B)
      (-(qPochhammerInf (B / t) B * ∑' i : ℕ, B ^ i / (1 - B / t * B ^ i)) *
        (B * -(t ^ 2)⁻¹)) t := HasDerivAt.comp (h := fun w : ℂ ↦ B / w) t d2 dinv
  have hd : HasDerivAt (jTheta B) _ t := (d1.fun_mul d3).mul_const (qPochhammerInf B B)
  have e1 : (∑' k : ℕ, t * B ^ k / (1 - t * B ^ k)) =
      t * ∑' i : ℕ, B ^ i / (1 - t * B ^ i) := by
    rw [← tsum_mul_left (f := fun i : ℕ ↦ B ^ i / (1 - t * B ^ i)) (a := t)]
    exact tsum_congr fun k ↦ by ring
  have e2 : (∑' k : ℕ, B ^ (k + 1) / t / (1 - B ^ (k + 1) / t)) =
      B / t * ∑' i : ℕ, B ^ i / (1 - B / t * B ^ i) := by
    rw [← tsum_mul_left (f := fun i : ℕ ↦ B ^ i / (1 - B / t * B ^ i)) (a := B / t)]
    refine tsum_congr fun k ↦ ?_
    rw [pow_succ, show B ^ k * B / t = B / t * B ^ k by ring]
    ring
  have hP1 : qPochhammerInf t B ≠ 0 := qPochhammerInf_ne_zero t hB h1
  have hP2 : qPochhammerInf (B / t) B ≠ 0 := qPochhammerInf_ne_zero _ hB h2
  have hJ := qPochhammerInf_self_ne_zero hB
  rw [n20_lam, hd.deriv, jTheta, thetaL, e1, e2]
  generalize (∑' i : ℕ, B ^ i / (1 - t * B ^ i)) = S1
  generalize (∑' i : ℕ, B ^ i / (1 - B / t * B ^ i)) = S2
  generalize qPochhammerInf t B = P1 at hP1 ⊢
  generalize qPochhammerInf (B / t) B = P2 at hP2 ⊢
  generalize qPochhammerInf B B = J at hJ ⊢
  field_simp

/-! ### The derivative of `𝔢` in `z` -/

/-- `z·(d/dz) j(−cz) = λ(−cz)·j(−cz)`. -/
theorem n20c_hasDerivAt_jTheta_neg_mul (hB : ‖B‖ < 1) {c z : ℂ} (hc : c ≠ 0) (hz : z ≠ 0)
    (hj : jTheta B (-(c * z)) ≠ 0) :
    HasDerivAt (fun w ↦ jTheta B (-(c * w)))
      (n20_lam B (-(c * z)) * jTheta B (-(c * z)) / z) z := by
  have h0 : -(c * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hc hz)
  have h := HasDerivAt.comp (h := fun w : ℂ ↦ -(c * w)) z
    (differentiableAt_jTheta hB h0).hasDerivAt ((hasDerivAt_id' z).const_mul c).fun_neg
  refine h.congr_deriv ?_
  have hj' : jTheta B (-(c * z)) ≠ 0 := hj
  simp only [n20_lam]
  generalize jTheta B (-(c * z)) = jc at hj' ⊢
  field_simp

/-- `z∂_z𝔢 = 𝔢·[λ(−μμ′z) + λ(−z) − λ(−μz) − λ(−μ′z)]`. -/
theorem n20c_hasDerivAt_ee (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ'0 : μ' ≠ 0) {z : ℂ} (hz : z ≠ 0)
    (h1 : jTheta B (-(μ * z)) ≠ 0) (h2 : jTheta B (-(μ' * z)) ≠ 0)
    (h5 : jTheta B (-(μ * μ' * z)) ≠ 0) (h0 : jTheta B (-z) ≠ 0) (h3 : jTheta B μ ≠ 0)
    (h4 : jTheta B μ' ≠ 0) :
    HasDerivAt (n20_ee B μ μ')
      (n20_ee B μ μ' z * (n20_lam B (-(μ * μ' * z)) + n20_lam B (-z) - n20_lam B (-(μ * z)) -
        n20_lam B (-(μ' * z))) / z) z := by
  have d5 := n20c_hasDerivAt_jTheta_neg_mul hB (mul_ne_zero hμ0 hμ'0) hz h5
  have d0 := n20c_hasDerivAt_jTheta_neg_mul hB one_ne_zero hz (by rwa [one_mul])
  simp only [one_mul] at d0
  have d1 := n20c_hasDerivAt_jTheta_neg_mul hB hμ0 hz h1
  have d2 := n20c_hasDerivAt_jTheta_neg_mul hB hμ'0 hz h2
  have hnum := (d5.const_mul (μ' * qPochhammerInf B B ^ 3 * jTheta B (μ / μ'))).fun_mul d0
  have hden := ((d1.fun_mul d2).mul_const (jTheta B μ)).mul_const (jTheta B μ')
  have h := hnum.fun_div hden (mul_ne_zero (mul_ne_zero (mul_ne_zero h1 h2) h3) h4)
  refine (show HasDerivAt (n20_ee B μ μ') _ z from h).congr_deriv ?_
  rw [n20_ee]
  generalize n20_lam B (-(μ * μ' * z)) = l5
  generalize n20_lam B (-z) = l0
  generalize n20_lam B (-(μ * z)) = l1
  generalize n20_lam B (-(μ' * z)) = l2
  generalize jTheta B (-(μ * μ' * z)) = j5 at h5 ⊢
  generalize jTheta B (-z) = j0 at h0 ⊢
  generalize jTheta B (-(μ * z)) = j1 at h1 ⊢
  generalize jTheta B (-(μ' * z)) = j2 at h2 ⊢
  generalize jTheta B μ = j3 at h3 ⊢
  generalize jTheta B μ' = j4 at h4 ⊢
  field_simp
  ring

/-- `j(t) ≠ 0` gives `t ∉ B^ℤ`. -/
theorem n20c_ne_zpow_of_jTheta (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {t : ℂ} (h : jTheta B t ≠ 0)
    (k : ℤ) : t ≠ B ^ k := fun e ↦ h (by rw [e, jTheta_zpow hB0 hB])

/-- `𝔢·[λ(−μμ′z) + λ(−z) − λ(−μz) − λ(−μ′z)] = P(−μ′z) − P(−μz)`. -/
theorem n20c_ee_bracket (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ'0 : μ' ≠ 0) {z : ℂ}
    (hz : z ≠ 0) (h1 : jTheta B (-(μ * z)) ≠ 0) (h2 : jTheta B (-(μ' * z)) ≠ 0)
    (h5 : jTheta B (-(μ * μ' * z)) ≠ 0) (h0 : jTheta B (-z) ≠ 0) (h3 : jTheta B μ ≠ 0)
    (h4 : jTheta B μ' ≠ 0) :
    n20_ee B μ μ' z * (n20_lam B (-(μ * μ' * z)) + n20_lam B (-z) - n20_lam B (-(μ * z)) -
      n20_lam B (-(μ' * z))) = weierP B (-(μ' * z)) - weierP B (-(μ * z)) := by
  have n0 : -z ≠ 0 := neg_ne_zero.mpr hz
  have n1 : -(μ * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ0 hz)
  have n2 : -(μ' * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ'0 hz)
  have n5 : -(μ * μ' * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 hμ'0) hz)
  have k0 := n20c_ne_zpow_of_jTheta hB0 hB h0
  have k1 := n20c_ne_zpow_of_jTheta hB0 hB h1
  have k2 := n20c_ne_zpow_of_jTheta hB0 hB h2
  have k5 := n20c_ne_zpow_of_jTheta hB0 hB h5
  have k3 := n20c_ne_zpow_of_jTheta hB0 hB h3
  have e1 : μ * -z = -(μ * z) := by ring
  have e5 : μ * -(μ' * z) = -(μ * μ' * z) := by ring
  have k1' : ∀ k : ℤ, μ * -z ≠ B ^ k := fun k ↦ by rw [e1]; exact k1 k
  have k5' : ∀ k : ℤ, μ * -(μ' * z) ≠ B ^ k := fun k ↦ by rw [e5]; exact k5 k
  have hE := thetaEll_sub hB0 hB hμ0 k3 n0 n2 k0 k2 k1' k5'
  rw [thetaEll_eq_sub hB0 hB hμ0 n2 k2 k5', thetaEll_eq_sub hB0 hB hμ0 n0 k0 k1', e1, e5,
    show -(μ' * z) / -z = μ' by field_simp,
    show -(μ * z) * -(μ' * z) = μ * μ' * z ^ 2 by ring] at hE
  have hW := weierP_sub hB0 hB n2 n1 k2 k1
  rw [show -(μ * z) / -(μ' * z) = μ / μ' by field_simp,
    show -(μ' * z) * -(μ * z) = μ * μ' * z ^ 2 by ring] at hW
  rw [n20c_lam_eq_thetaL hB0 hB n5 k5, n20c_lam_eq_thetaL hB0 hB n0 k0,
    n20c_lam_eq_thetaL hB0 hB n1 k1, n20c_lam_eq_thetaL hB0 hB n2 k2, n20_ee]
  generalize thetaL B (-(μ * μ' * z)) = l5 at hE ⊢
  generalize thetaL B (-z) = l0 at hE ⊢
  generalize thetaL B (-(μ * z)) = l1 at hE ⊢
  generalize thetaL B (-(μ' * z)) = l2 at hE ⊢
  generalize weierP B (-(μ' * z)) = W2 at hW ⊢
  generalize weierP B (-(μ * z)) = W1 at hW ⊢
  generalize jTheta B (-(μ * μ' * z)) = j5 at h5 hE ⊢
  generalize jTheta B (-z) = j0 at h0 hE ⊢
  generalize jTheta B (-(μ * z)) = j1 at h1 hE hW ⊢
  generalize jTheta B (-(μ' * z)) = j2 at h2 hE hW ⊢
  generalize jTheta B μ = j3 at h3 hE ⊢
  generalize jTheta B μ' = j4 at h4 hE ⊢
  generalize jTheta B (μ / μ') = j6 at hW ⊢
  generalize jTheta B (μ * μ' * z ^ 2) = j7 at hE hW
  have hl : l5 + l0 - l1 - l2 = -(l2 - l5 - (l0 - l1)) := by ring
  rw [hl, hE, show W2 - W1 = -(W1 - W2) by ring, hW]
  field_simp

/-! ### `𝒢̃_μ − 𝒢̃_μ′` -/

/-- `μ∂_μR_μ = [P(μ) − P(−μz)]·n/J`. -/
theorem n20c_dR_weierP (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) (hz1 : jTheta B (-z) ≠ 0) :
    μ * deriv (fun m ↦ n20_R B m z) μ =
      (weierP B μ - weierP B (-(μ * z))) * n20_flat B z / qPochhammerInf B B := by
  have n1 : -(μ * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hμ0 hz)
  have k1 := n20_neg_ne_zpow hB0 hB hθ
  have hW := weierP_sub hB0 hB hμ0 n1 hμ k1
  rw [show -(μ * z) / μ = -z by field_simp, show μ * -(μ * z) = -(μ ^ 2 * z) by ring] at hW
  have hJ := qPochhammerInf_self_ne_zero hB
  have hj3 := jTheta_ne_zero hB0 hB hμ0 hμ
  have hj1 : jTheta B (-(μ * z)) ≠ 0 := hθ
  rw [n20_dR_closed hB0 hB hμ0 hμ hz hθ hz1,
    show weierP B μ - weierP B (-(μ * z)) = -(weierP B (-(μ * z)) - weierP B μ) by ring, hW]
  generalize jTheta B (-(μ * z)) = j1 at hj1 ⊢
  generalize jTheta B μ = j3 at hj3 ⊢
  generalize qPochhammerInf B B = J at hJ ⊢
  field_simp

/-- `𝒢̃_μ − 𝒢̃_μ′ = [P(μ) − P(μ′)]·n/J` for `j(−μμ′z) ≠ 0`. -/
theorem n20c_Gt_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (hz1 : jTheta B (-z) ≠ 0) (h5 : jTheta B (-(μ * μ' * z)) ≠ 0) :
    n20_Gt B μ z - n20_Gt B μ' z =
      (weierP B μ - weierP B μ') * n20_flat B z / qPochhammerInf B B := by
  have hJ := qPochhammerInf_self_ne_zero hB
  have h3 := jTheta_ne_zero hB0 hB hμ0 hμ
  have h4 := jTheta_ne_zero hB0 hB hμ'0 hμ'
  have hK1 := n20_K1_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1
  have hRs := n20_R_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1
  have hee := n20c_hasDerivAt_ee hB hμ0 hμ'0 hz hθ hθ' h5 hz1 h3 h4
  have hn := (n20c_hasDerivAt_flat hB0 hB hz hz1).differentiableAt.hasDerivAt
  have hprod := (hee.fun_mul hn).div_const (qPochhammerInf B B)
  have hev : (fun w ↦ n20_R B μ w - n20_R B μ' w) =ᶠ[𝓝 z]
      fun w ↦ n20_ee B μ μ' w * n20_flat B w / qPochhammerInf B B := by
    have c1 : ContinuousAt (fun w ↦ jTheta B (-(μ * w))) z :=
      (n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.const_mul μ).neg
        (neg_ne_zero.mpr (mul_ne_zero hμ0 hz))).continuousAt
    have c2 : ContinuousAt (fun w ↦ jTheta B (-(μ' * w))) z :=
      (n20c_differentiableAt_jTheta_comp hB (differentiableAt_id.const_mul μ').neg
        (neg_ne_zero.mpr (mul_ne_zero hμ'0 hz))).continuousAt
    have c0 : ContinuousAt (fun w ↦ jTheta B (-w)) z :=
      (n20c_differentiableAt_jTheta_comp hB differentiableAt_id.neg
        (neg_ne_zero.mpr hz)).continuousAt
    filter_upwards [eventually_ne_nhds hz, c1.eventually_ne hθ, c2.eventually_ne hθ',
      c0.eventually_ne hz1] with w hw0 hw1 hw2 hw3
    exact n20_R_sub hB0 hB hμ0 hμ hμ'0 hμ' hw0 hw1 hw2 hw3
  have hRd := (n20c_differentiableAt_R hB0 hB hμ0 hμ hz hθ).hasDerivAt.fun_sub
    (n20c_differentiableAt_R hB0 hB hμ'0 hμ' hz hθ').hasDerivAt
  have hd := hRd.unique (hprod.congr_of_eventuallyEq hev)
  have hbr := n20c_ee_bracket hB0 hB hμ0 hμ'0 hz hθ hθ' h5 hz1 h3 h4
  have hdμ := n20c_dR_weierP hB0 hB hμ0 hμ hz hθ hz1
  have hdμ' := n20c_dR_weierP hB0 hB hμ'0 hμ' hz hθ' hz1
  simp only [n20_Gt]
  generalize n20_lam B (-(μ * μ' * z)) + n20_lam B (-z) - n20_lam B (-(μ * z)) -
    n20_lam B (-(μ' * z)) = Br at hd hbr
  generalize n20_ee B μ μ' z = e at hK1 hRs hd hbr
  generalize deriv (n20_flat B) z = n' at hK1 hd
  generalize n20_flat B z = n at hK1 hRs hd hdμ hdμ' ⊢
  generalize n20_lam B (-z) = l0 at hK1 ⊢
  generalize qPochhammerInf B B = J at hJ hK1 hRs hd hdμ hdμ' ⊢
  have hd' : z * (deriv (n20_R B μ) z - deriv (n20_R B μ') z) =
      (e * Br * n + z * e * n') / J := by
    rw [hd]; field_simp
  linear_combination hK1 - hd' + hdμ - hdμ' - l0 * hRs - n / J * hbr

/-- A direction off five spirals. -/
theorem n20c_exists_dir (B c₁ c₂ c₃ : ℂ) :
    ∃ m : ℂ, m ≠ 0 ∧ (∀ k : ℤ, m ≠ B ^ k) ∧ (∀ k : ℤ, m ≠ c₁ * B ^ k) ∧
      (∀ k : ℤ, m ≠ c₂ * B ^ k) ∧ ∀ k : ℤ, m ≠ c₃ * B ^ k := by
  have hZ := countable_zpow B
  have hSc : (({0} ∪ {u : ℂ | ∃ k : ℤ, u = B ^ k} ∪
      (fun u ↦ c₁ * u) '' {u : ℂ | ∃ k : ℤ, u = B ^ k} ∪
      (fun u ↦ c₂ * u) '' {u : ℂ | ∃ k : ℤ, u = B ^ k} ∪
      (fun u ↦ c₃ * u) '' {u : ℂ | ∃ k : ℤ, u = B ^ k} : Set ℂ)).Countable :=
    ((((Set.countable_singleton 0).union hZ).union (hZ.image _)).union (hZ.image _)).union
      (hZ.image _)
  obtain ⟨m, hm⟩ : ∃ m : ℂ, m ∉ ({0} ∪ {u : ℂ | ∃ k : ℤ, u = B ^ k} ∪
      (fun u ↦ c₁ * u) '' {u : ℂ | ∃ k : ℤ, u = B ^ k} ∪
      (fun u ↦ c₂ * u) '' {u : ℂ | ∃ k : ℤ, u = B ^ k} ∪
      (fun u ↦ c₃ * u) '' {u : ℂ | ∃ k : ℤ, u = B ^ k} : Set ℂ) := by
    by_contra h
    exact not_countable_complex (hSc.mono fun m _ ↦ by_contra fun hm ↦ h ⟨m, hm⟩)
  exact ⟨m, fun h ↦ hm (Or.inl (Or.inl (Or.inl (Or.inl h)))),
    fun k h ↦ hm (Or.inl (Or.inl (Or.inl (Or.inr ⟨k, h⟩)))),
    fun k h ↦ hm (Or.inl (Or.inl (Or.inr ⟨B ^ k, ⟨k, rfl⟩, h.symm⟩))),
    fun k h ↦ hm (Or.inl (Or.inr ⟨B ^ k, ⟨k, rfl⟩, h.symm⟩)),
    fun k h ↦ hm (Or.inr ⟨B ^ k, ⟨k, rfl⟩, h.symm⟩)⟩

/-- **Lemma P52 (a)** (v84): for every base `B`,
`m(1, B, ν) − m(1, B, ν′) = [S_B(ν′) − S_B(ν)]/J_B³`.

Scope: `B, ν, ν′ ∈ ℂ`, `0 < |B| < 1`, `ν, ν′ ≠ 0`, `ν, ν′ ∉ B^ℤ`; `m` is `n14_m`
(`appellLerch`), `S_B(ν) = Σ_{n∈ℤ} νBⁿ/(1 − νBⁿ)²` is `n20_SB` (a `tsum`), `J_B = (B; B)∞`. The
proof is `QSeries.AppellLerch.appellLerch_one_sub_eq_weierP`.
[formalises: v84 Lemma P52 (a)] -/
theorem n20_lemmaP52_a (hB0 : B ≠ 0) (hB : ‖B‖ < 1) {ν ν' : ℂ} (hν0 : ν ≠ 0)
    (hν : ∀ k : ℤ, ν ≠ B ^ k) (hν'0 : ν' ≠ 0) (hν' : ∀ k : ℤ, ν' ≠ B ^ k) :
    n14_m 1 B ν - n14_m 1 B ν' = (n20_SB B ν' - n20_SB B ν) / qPochhammerInf B B ^ 3 := by
  rw [n20c_SB_eq, n20c_SB_eq,
    show -weierP B ν' - -weierP B ν = weierP B ν - weierP B ν' by ring]
  exact appellLerch_one_sub_eq_weierP hB0 hB hν'0 hν0 hν' hν

/-- **Theorem 90 (c)** (v89), the dependence on the direction:
`𝒢̃_μ − 𝒢̃_μ′ = [S_B(μ′) − S_B(μ)]·n/J`, for `z ≠ 0` off the two spirals (`θ₁(μz), θ₁(μ′z) ≠ 0`)
and off the lattice (`θ₁(z) ≠ 0`). -/
theorem n20_Gt_sub (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (hz1 : n20_theta B z ≠ 0) :
    n20_Gt B μ z - n20_Gt B μ' z =
      (n20_SB B μ' - n20_SB B μ) * n20_flat B z / qPochhammerInf B B := by
  obtain ⟨m, hm0, hm1, hm2, hm3, hm4⟩ :=
    n20c_exists_dir B (-1 / z) (-1 / (μ * z)) (-1 / (μ' * z))
  have hmz : n20_theta B (m * z) ≠ 0 :=
    jTheta_ne_zero hB0 hB (neg_ne_zero.mpr (mul_ne_zero hm0 hz)) fun k h ↦ hm2 k (by
      rw [← h]; field_simp)
  have h5 : jTheta B (-(μ * m * z)) ≠ 0 :=
    jTheta_ne_zero hB0 hB (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 hm0) hz))
      fun k h ↦ hm3 k (by rw [← h]; field_simp)
  have h5' : jTheta B (-(m * μ' * z)) ≠ 0 :=
    jTheta_ne_zero hB0 hB (neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hμ'0) hz))
      fun k h ↦ hm4 k (by rw [← h]; field_simp)
  have h1 := n20c_Gt_sub hB0 hB hμ0 hμ hm0 hm1 hz hθ hmz hz1 h5
  have h2 := n20c_Gt_sub hB0 hB hm0 hm1 hμ'0 hμ' hz hmz hθ' hz1 h5'
  rw [n20c_SB_eq, n20c_SB_eq]
  linear_combination h1 + h2

/-- **Theorem 90 (c)** (v89): `𝒢̃_μ = 𝒢̃_{1/μ}`, off both spirals and off the lattice. -/
theorem n20_Gt_inv (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0) (hμ : ∀ k : ℤ, μ ≠ B ^ k)
    {z : ℂ} (hz : z ≠ 0) (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ⁻¹ * z) ≠ 0)
    (hz1 : n20_theta B z ≠ 0) : n20_Gt B μ z = n20_Gt B μ⁻¹ z := by
  have hμ' : ∀ k : ℤ, μ⁻¹ ≠ B ^ k := fun k h ↦ hμ (-k) (by rw [zpow_neg, ← h, inv_inv])
  have h := n20_Gt_sub hB0 hB hμ0 hμ (inv_ne_zero hμ0) hμ' hz hθ hθ' hz1
  rw [n20c_SB_eq, n20c_SB_eq, weierP_inv hB0 hμ0, sub_self, zero_mul, zero_div] at h
  exact sub_eq_zero.mp h

/-- **Theorem 90 (c)** (v89): `𝒢^∘ = 𝒢̃_μ + S_B(μ)·n/J` does not depend on the direction (off
the two spirals and off the lattice). -/
theorem n20_Gcirc (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0)
    (hθ : n20_theta B (μ * z) ≠ 0) (hθ' : n20_theta B (μ' * z) ≠ 0)
    (hz1 : n20_theta B z ≠ 0) :
    n20_Gt B μ z + n20_SB B μ * n20_flat B z / qPochhammerInf B B =
      n20_Gt B μ' z + n20_SB B μ' * n20_flat B z / qPochhammerInf B B := by
  linear_combination n20_Gt_sub hB0 hB hμ0 hμ hμ'0 hμ' hz hθ hθ' hz1

/-! ### (λ2) and the constant `𝔢β` -/

/-- (λ2) of v89: `λ(t) + λ(1/t) = 1` for `t ∉ B^ℤ`. -/
theorem n20_lam_inv (hB : ‖B‖ < 1) {t : ℂ} (ht : t ≠ 0) (hj : jTheta B t ≠ 0) :
    n20_lam B t + n20_lam B t⁻¹ = 1 := by
  have hd := (differentiableAt_jTheta hB (inv_ne_zero ht)).hasDerivAt
  have h1 := HasDerivAt.comp (h := fun w : ℂ ↦ w⁻¹) t hd (hasDerivAt_inv ht)
  have h2 := ((differentiableAt_jTheta hB ht).hasDerivAt.fun_div (hasDerivAt_id' t) ht).fun_neg
  have hev : (jTheta B ∘ fun w : ℂ ↦ w⁻¹) =ᶠ[𝓝 t] fun w ↦ -(jTheta B w / w) := by
    filter_upwards [eventually_ne_nhds ht] with w hw
    exact jTheta_inv hB hw
  have key := h1.unique (h2.congr_of_eventuallyEq hev)
  rw [n20_lam, n20_lam, jTheta_inv hB ht]
  generalize deriv (jTheta B) t⁻¹ = d' at key ⊢
  generalize deriv (jTheta B) t = d at key ⊢
  generalize jTheta B t = j0 at hj key ⊢
  field_simp at key ⊢
  linear_combination key

/-- **The product `𝔢β` is constant** (v89, proof of Theorem 90 (c)): with
`β(z) = 1 + λ(−μμ′z) − λ(−z) − λ(μ) − λ(μ′)`,
`𝔢·β = μ′J⁶·j(μ/μ′)·j(μμ′)/(j(μ)²·j(μ′)²) = J³·[m(1, B, μ) − m(1, B, μ′)] = S_B(μ′) − S_B(μ)`,
for `μμ′ ∉ B^ℤ` and `z ≠ 0` off the zeros of `j(−z)`, `j(−μz)`, `j(−μ′z)`, `j(−μμ′z)`. The proof
is `thetaEll_sub` (the text argues with elliptic functions). -/
theorem n20_ee_beta (hB0 : B ≠ 0) (hB : ‖B‖ < 1) (hμ0 : μ ≠ 0)
    (hμ : ∀ k : ℤ, μ ≠ B ^ k) (hμ'0 : μ' ≠ 0) (hμ' : ∀ k : ℤ, μ' ≠ B ^ k)
    (hμμ' : ∀ k : ℤ, μ * μ' ≠ B ^ k) {z : ℂ} (hz : z ≠ 0) (h1 : jTheta B (-(μ * z)) ≠ 0)
    (h2 : jTheta B (-(μ' * z)) ≠ 0) (h0 : jTheta B (-z) ≠ 0)
    (h5 : jTheta B (-(μ * μ' * z)) ≠ 0) :
    n20_ee B μ μ' z * (1 + n20_lam B (-(μ * μ' * z)) - n20_lam B (-z) - n20_lam B μ -
        n20_lam B μ') =
      μ' * qPochhammerInf B B ^ 6 * jTheta B (μ / μ') * jTheta B (μ * μ') /
        (jTheta B μ ^ 2 * jTheta B μ' ^ 2) ∧
    μ' * qPochhammerInf B B ^ 6 * jTheta B (μ / μ') * jTheta B (μ * μ') /
        (jTheta B μ ^ 2 * jTheta B μ' ^ 2) =
      qPochhammerInf B B ^ 3 * (n14_m 1 B μ - n14_m 1 B μ') ∧
    qPochhammerInf B B ^ 3 * (n14_m 1 B μ - n14_m 1 B μ') = n20_SB B μ' - n20_SB B μ := by
  have hJ := qPochhammerInf_self_ne_zero hB
  have h3 := jTheta_ne_zero hB0 hB hμ0 hμ
  have h4 := jTheta_ne_zero hB0 hB hμ'0 hμ'
  have n0 : -z ≠ 0 := neg_ne_zero.mpr hz
  have n5 : -(μ * μ' * z) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hμ0 hμ'0) hz)
  have k0 := n20c_ne_zpow_of_jTheta hB0 hB h0
  have k5 := n20c_ne_zpow_of_jTheta hB0 hB h5
  have hμi : ∀ k : ℤ, μ⁻¹ ≠ B ^ k := fun k h ↦ hμ (-k) (by rw [zpow_neg, ← h, inv_inv])
  have e5 : μ * μ' * -z = -(μ * μ' * z) := by ring
  have e4 : μ * μ' * μ⁻¹ = μ' := by field_simp
  have k5' : ∀ k : ℤ, μ * μ' * -z ≠ B ^ k := fun k ↦ by rw [e5]; exact k5 k
  have k4' : ∀ k : ℤ, μ * μ' * μ⁻¹ ≠ B ^ k := fun k ↦ by rw [e4]; exact hμ' k
  have hx : μ * μ' ≠ 0 := mul_ne_zero hμ0 hμ'0
  have hE := thetaEll_sub hB0 hB hx hμμ' (inv_ne_zero hμ0) n0 hμi k0 k4' k5'
  rw [thetaEll_eq_sub hB0 hB hx n0 k0 k5', thetaEll_eq_sub hB0 hB hx (inv_ne_zero hμ0) hμi k4',
    e5, e4, show -z / μ⁻¹ = -(μ * z) by field_simp,
    show μ' * -z = -(μ' * z) by ring, jTheta_inv hB hμ0,
    ← n20c_lam_eq_thetaL hB0 hB n0 k0, ← n20c_lam_eq_thetaL hB0 hB n5 k5,
    ← n20c_lam_eq_thetaL hB0 hB (inv_ne_zero hμ0) hμi, ← n20c_lam_eq_thetaL hB0 hB hμ'0 hμ']
    at hE
  have hl2 := n20_lam_inv hB hμ0 h3
  have hW := weierP_sub hB0 hB hμ'0 hμ0 hμ' hμ
  have hm := appellLerch_one_sub_eq_weierP hB0 hB hμ'0 hμ0 hμ' hμ
  rw [show μ' * μ = μ * μ' by ring] at hW
  refine ⟨?_, ?_, ?_⟩
  · have hβ : 1 + n20_lam B (-(μ * μ' * z)) - n20_lam B (-z) - n20_lam B μ - n20_lam B μ' =
        -(n20_lam B (-z) - n20_lam B (-(μ * μ' * z)) - (n20_lam B μ⁻¹ - n20_lam B μ')) := by
      linear_combination -hl2
    rw [hβ, hE, n20_ee]
    generalize jTheta B (-(μ * μ' * z)) = j5 at h5 ⊢
    generalize jTheta B (-z) = j0 at h0 ⊢
    generalize jTheta B (-(μ * z)) = j1 at h1 ⊢
    generalize jTheta B (-(μ' * z)) = j2 at h2 ⊢
    generalize jTheta B μ = j3 at h3 ⊢
    generalize jTheta B μ' = j4 at h4 ⊢
    field_simp
  · change _ = qPochhammerInf B B ^ 3 * (appellLerch 1 B μ - appellLerch 1 B μ')
    rw [hm, hW]
    field_simp
  · change qPochhammerInf B B ^ 3 * (appellLerch 1 B μ - appellLerch 1 B μ') = _
    rw [hm, n20c_SB_eq, n20c_SB_eq]
    field_simp
    ring

end MockTheta.N20
