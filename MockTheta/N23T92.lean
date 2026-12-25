module

public import MockTheta.N23Local
public import MockTheta.N23N22
public import MockTheta.N23P66
public import MockTheta.N23Tau
import Mathlib.Tactic

/-!
# Theorem 92 (v90) and Observation M7 (v89): `Ĝ_d = 𝒰_μ + τ(d)·R_μ`

Notation: `Q = s⁴`, `r = Q^{1/2} = s²`, `z = −ζ²`, `μ = d²r`, `λ = n20_lam`,
`τ(d) = λ_r(d) − ½ − λ(μ)` (`n23_tau`), `Ĝ_d` the solution of v86 (`n22_Ghat`).

The proof is the one of v90 §3, with Lemma P66 used on one curve `d²rz = −w` at a time
(`n23_P66_removable`): on the curve the difference `D` of the two sides is
`F(d) = D(d, ω/(sd))`, `w = ω²`, which satisfies `d²F(d) = −(w/(rQ))F(rd) + (w/(rQ²))F(r²d)`
(`n23_F_feq`) and has only removable singularities (`n23_F_removable`). So `F = 0` wherever
`F` is continuous (`n23_F_eq_zero`), and every `(d, ζ)` of the theorem lies on the curve
`ω = sdζ`.

* `n23_theorem92`: Theorem 92;
* `n23_obsM7`: Observation M7, with the statements on `τ` of `n23_obsM7_tau`;
* `n23_Ghat_sub_neg`: `Ĝ_d − Ĝ_{−d} = [λ_r(d) − λ_r(−d)]·R_μ` (v90 §0 item 2, the connection
  formula in every direction, first equation).
-/

@[expose] public section

namespace MockTheta.N23

open Finset Filter Topology QSeries.AppellLerch QSeries.Identities QSeries.Analytic
  MockTheta.N14 MockTheta.N20 MockTheta.V89 MockTheta.N22

variable {s : ℂ}

/-- `F` is analytic at the `d₀ ≠ 0` with `d₀ ∉ r^ℤ`, `d₀²r ∉ Q^ℤ`. -/
theorem n23_analyticAt_F (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ω : ℂ} (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) {d₀ : ℂ} (hd0 : d₀ ≠ 0)
    (hj : jTheta (s ^ 2) d₀ ≠ 0) (hJ : jTheta (s ^ 4) (d₀ ^ 2 * s ^ 2) ≠ 0) :
    AnalyticAt ℂ (n23_F s ω) d₀ := by
  have hr := n23_norm_sq_lt hs
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hz := n23_cz_ne hs0 hω0 hd0
  have hω2 : ω ^ 2 ≠ 0 := pow_ne_zero 2 hω0
  obtain ⟨μ', hμ'0, hμ', hc1, hc2, -⟩ :=
    n20c_exists_dir (s ^ 4) (-1 / n23_cz s ω d₀) (1 / ω ^ 2) 1
  have hθ' : n20_theta (s ^ 4) (μ' * n23_cz s ω d₀) ≠ 0 := by
    refine jTheta_ne_zero hQ0 hQ (neg_ne_zero.mpr (mul_ne_zero hμ'0 hz)) fun k h ↦ hc1 k ?_
    rw [← h]; field_simp
  have h5 : jTheta (s ^ 4) (μ' * ω ^ 2) ≠ 0 := by
    refine jTheta_ne_zero hQ0 hQ (mul_ne_zero hμ'0 hω2) fun k h ↦ hc2 k ?_
    rw [← h]; field_simp
  have aG1 := n23_analyticAt_cG1 hs0 hs hω0 hω hd0
  have aG2 := n23_analyticAt_cG2 hs0 hs hd0 ω
  have aA := n23_analyticAt_cA hs0 hs hω0 hμ'0 hμ' hd0 hθ'
  have aB := n23_analyticAt_cB hs0 hs hω0 hμ'0 hμ' hd0 hθ'
  have aE := n23_analyticAt_cE hs0 hs hω0 hd0
  have aX := n23_analyticAt_cXn hs0 hs hω0 hω hμ'0 hμ' hd0 hθ'
  have aC := n23_analyticAt_cC hs0 hs hω0 hμ'0 hd0 hθ'
  have aJ := n23_analyticAt_jmu_one hs0 hs hd0
  have aj := analyticAt_jTheta hr hd0
  have aL : AnalyticAt ℂ (n20_lam (s ^ 2)) d₀ := n23_analyticAt_lam hr hd0 hj
  have hθc : ContinuousAt (fun d ↦ jTheta (s ^ 4) (-(μ' * n23_cz s ω d))) d₀ :=
    ((n23_analyticAt_theta_mul hQ hμ'0 hz).comp (n23_analyticAt_cz hs0 hd0 ω)).continuousAt
  have hF : ∀ᶠ d in 𝓝 d₀, n23_F s ω d =
      n23_cG1 s ω d / jTheta (s ^ 2) d - n23_cG2 s ω d - n23_cA s ω μ' d -
      n20_lam (s ^ 2) d * n23_cB s ω μ' d +
      n23_cE s ω d * (n23_cXn s ω μ' d / jTheta (s ^ 4) (d ^ 2 * s ^ 2)) *
        (n23_cC s ω μ' d - n20_lam (s ^ 2) d) := by
    filter_upwards [hθc.eventually_ne hθ', continuousAt_id.eventually_ne hd0,
      aJ.continuousAt.eventually_ne hJ] with d h1 h2 h3
    exact n23_F_eq hs0 hs hω0 hω hμ'0 hμ' h5 h2
      (fun k hk ↦ h3 (hk ▸ jTheta_zpow hQ0 hQ k)) h1
  exact (((((aG1.fun_div aj hj).fun_sub aG2).fun_sub aA).fun_sub (aL.fun_mul aB)).fun_add
    ((aE.fun_mul (aX.fun_div aJ hJ)).fun_mul (aC.fun_sub aL))).congr
    (hF.mono fun d h ↦ h.symm)

/-- `F = 0` on the curve `d²rz = −ω²` (Lemma P66 on this curve). -/
theorem n23_F_eq_zero (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {ω : ℂ} (hω0 : ω ≠ 0)
    (hω : jTheta (s ^ 4) (ω ^ 2) ≠ 0) {d : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) :
    n23_F s ω d = 0 := by
  have hr0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0
  have hr := n23_norm_sq_lt hs
  have hQ0 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs0
  have hQ := n23_norm_four_lt hs
  have hβ : ω ^ 2 / (s ^ 2 * (s ^ 4) ^ 2) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 hω0) (mul_ne_zero hr0 (pow_ne_zero 2 hQ0))
  refine n23_P66_removable hr0 hr hβ (α := -(ω ^ 2 / (s ^ 2 * s ^ 4)))
    (fun d₀ hd₀ ↦ n23_F_removable hs0 hs hω0 hω hd₀) (fun d₀ hd₀ ↦ ?_) d hd0
    (n23_analyticAt_F hs0 hs hω0 hω hd0 (jTheta_ne_zero hr0 hr hd0 hd)
      (jTheta_ne_zero hQ0 hQ (mul_ne_zero (pow_ne_zero 2 hd0) hr0) hμ)).continuousAt
  have ev3 : ∀ᶠ d in 𝓝[≠] d₀, jTheta (s ^ 4) (d ^ 2 * s ^ 2) ≠ 0 := by
    refine (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (n23_analyticAt_jmu_one hs0 hs hd₀).meromorphicAt).mp fun h ↦ ?_
    have := n23_order_jmu_le hs0 hs hd₀
    rw [h] at this
    exact absurd this (by simp)
  filter_upwards [eventually_ne_zpow hr0 hr hd₀, ev3] with d' h1 h2
  exact n23_F_feq hs0 hs hω0 hω h1.1 h1.2 fun k hk ↦ h2 (hk ▸ jTheta_zpow hQ0 hQ k)

/-- `D = 0` (the proof of Theorem 92 of v90), with the `Ĝ_d` of `MockTheta.N23Defs`. -/
theorem n23_D_eq_zero (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -ζ ^ 2) ≠ 0) : n23_D s d ζ = 0 := by
  have hω0 : s * d * ζ ≠ 0 := mul_ne_zero (mul_ne_zero hs0 hd0) hζ
  have hω : jTheta (s ^ 4) ((s * d * ζ) ^ 2) ≠ 0 := by
    have h : jTheta (s ^ 4) (-(d ^ 2 * s ^ 2 * -ζ ^ 2)) ≠ 0 := hθ
    rwa [show -(d ^ 2 * s ^ 2 * -ζ ^ 2) = (s * d * ζ) ^ 2 by ring] at h
  have h := n23_F_eq_zero hs0 hs hω0 hω hd0 hd hμ
  rwa [n23_F, show s * d * ζ / (s * d) = ζ by field_simp] at h

/-- **Theorem 92 of v90** (Observation M7 of v89): for `d ∉ r^ℤ` with `μ = d²r ∉ Q^ℤ`,
`Ĝ_d(z) = 𝒰_μ(z) + τ(d)·R_μ(z)`, `τ(d) = λ_r(d) − ½ − λ(μ)`; equivalently
`Ĝ_d = K₁ − (z∂_z + λ(−μz) − λ_r(d) + 1)·R_μ`.

Scope: `Q = s⁴` with `0 < |s| < 1`, so `Q^{1/4} = s` and `r = Q^{1/2} = s²`; `z = −ζ²`, and
`Ĝ_d` is the function `n22_Ghat s d` of `ζ` (even in `ζ`). "All `z`" is `ζ ≠ 0` off the spiral
of the direction, `θ₁(μz) ≠ 0`: there both sides have poles (v89 Theorem 90 (d)) and the Lean
functions have junk values; `d ≠ 0` is explicit. `𝒰_μ`, `R_μ`, `K₁`, `λ` are `n20_U`, `n20_R`,
`n20_K1`, `n20_lam` of `MockTheta.N20T90` (defined with `deriv`), `τ` is `n23_tau`.

[formalises: v90 Theorem 92] -/
theorem n23_theorem92 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -ζ ^ 2) ≠ 0) :
    n22_Ghat s d ζ = n20_U (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) +
        n23_tau s d * n20_R (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) ∧
      n22_Ghat s d ζ = n20_K1 (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) -
        (-ζ ^ 2 * deriv (n20_R (s ^ 4) (d ^ 2 * s ^ 2)) (-ζ ^ 2) +
          (n20_lam (s ^ 4) (-(d ^ 2 * s ^ 2 * -ζ ^ 2)) - n20_lam (s ^ 2) d + 1) *
            n20_R (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2)) := by
  have h := n23_D_eq_zero hs0 hs hd0 hd hμ hζ hθ
  rw [n23_D, n23_Ghat_eq_n22] at h
  have h1 : n22_Ghat s d ζ = n20_U (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) +
      n23_tau s d * n20_R (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) := by
    linear_combination h
  refine ⟨h1, ?_⟩
  rw [h1, n20_U, n23_tau]
  ring

/-- **Observation M7 of v89**: the solutions of v86 are `Ĝ_d = 𝒰_μ + τ(d)·R_μ`, `μ = d²Q^{1/2}`,
`τ(d) = λ_{Q^{1/2}}(d) − ½ − λ_Q(μ)`; `τ` is an elliptic function of `d` for the base `Q^{1/2}`,
with `τ(1/d) = −τ(d)`; `τ(−1) = 0`, `τ(±i) ≠ 0`.

Scope: as for `n23_theorem92` and `n23_obsM7_tau`: `Q = s⁴`, `0 < |s| < 1`, `z = −ζ²` with
`ζ ≠ 0` off the spiral `θ₁(μz) = 0`; "elliptic for the base `r = s²`" is the period
`τ(rd) = τ(d)`, stated with `τ(1/d) = −τ(d)` for `d ≠ 0`, `d ∉ r^ℤ`, `d²r ∉ Q^ℤ` (off the poles
of `τ`, where `n20_lam` has junk values). That `τ` is meromorphic in `d` is not stated.

[formalises: v89 Observation M7] -/
theorem n23_obsM7 (hs0 : s ≠ 0) (hs : ‖s‖ < 1) :
    (∀ d ζ : ℂ, d ≠ 0 → (∀ k : ℤ, d ≠ (s ^ 2) ^ k) → (∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) →
      ζ ≠ 0 → n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -ζ ^ 2) ≠ 0 →
      n22_Ghat s d ζ = n20_U (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) +
        n23_tau s d * n20_R (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2)) ∧
    (∀ d : ℂ, d ≠ 0 → (∀ k : ℤ, d ≠ (s ^ 2) ^ k) → (∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) →
      n23_tau s (s ^ 2 * d) = n23_tau s d ∧ n23_tau s d⁻¹ = -n23_tau s d) ∧
    n23_tau s (-1) = 0 ∧ n23_tau s Complex.I ≠ 0 ∧ n23_tau s (-Complex.I) ≠ 0 :=
  ⟨fun _ _ hd0 hd hμ hζ hθ ↦ (n23_theorem92 hs0 hs hd0 hd hμ hζ hθ).1, n23_obsM7_tau hs0 hs⟩

/-- `Ĝ_d − Ĝ_{−d} = [λ_r(d) − λ_r(−d)]·R_μ` (v90 §0 item 2: the connection formula in every
direction, its first equation), for `±d ∉ r^ℤ`. -/
theorem n23_Ghat_sub_neg (hs0 : s ≠ 0) (hs : ‖s‖ < 1) {d ζ : ℂ} (hd0 : d ≠ 0)
    (hd : ∀ k : ℤ, d ≠ (s ^ 2) ^ k) (hd' : ∀ k : ℤ, -d ≠ (s ^ 2) ^ k)
    (hμ : ∀ k : ℤ, d ^ 2 * s ^ 2 ≠ (s ^ 4) ^ k) (hζ : ζ ≠ 0)
    (hθ : n20_theta (s ^ 4) (d ^ 2 * s ^ 2 * -ζ ^ 2) ≠ 0) :
    n22_Ghat s d ζ - n22_Ghat s (-d) ζ =
      (n20_lam (s ^ 2) d - n20_lam (s ^ 2) (-d)) * n20_R (s ^ 4) (d ^ 2 * s ^ 2) (-ζ ^ 2) := by
  have h1 := (n23_theorem92 hs0 hs hd0 hd hμ hζ hθ).1
  have h2 := (n23_theorem92 hs0 hs (neg_ne_zero.mpr hd0) hd' (by rwa [neg_sq]) hζ
    (by rwa [neg_sq])).1
  rw [neg_sq] at h2
  rw [h1, h2, n23_tau, n23_tau, neg_sq]
  ring

end MockTheta.N23
