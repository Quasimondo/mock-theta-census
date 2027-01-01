module

public import MockTheta.N77Q16Jh
public import MockTheta.N77Q14Refl1
public import QSeries.Borel.ConjDeriv
import Mathlib.Tactic

/-!
# Theorem 316 (1) for `ψ₀*` with the Schwarz reflection; Theorem 316 (1) and Theorem 316 whole

* `n77_q16_a0_real`: the coefficients `a⁰_k` of `Φ₀` are real (the `τ⁰_n` commute with
  conjugation, `QSeries.Borel.iteratedDeriv_real_of_conj_symm`);
* `n77_q16_refl`: Schwarz reflection of `n77_q16_BS` (reflected statement `n77_q16_BSR`);
* `n77_q16_thm316_one_psi0` (tagged), `n77_q16_thm316_one` (tagged whole), `n77_q16_thm316`
  (tagged whole).
-/

@[expose] public section

open Complex Set Filter Topology Metric MeasureTheory QSeries.Analytic QSeries.Borel
open scoped Real Nat ComplexConjugate

noncomputable section

namespace MockTheta.N77

open MockTheta.N43 MockTheta.N62

lemma n77_q16_poch_conj (t : ℂ) (n : ℕ) : n43_poch (conj t) n = conj (n43_poch t n) := by
  unfold n43_poch
  rw [map_prod]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [map_add, map_one, ← Complex.exp_conj]
  congr 2
  simp

lemma n77_q16_tau0_conj (n : ℕ) (t : ℂ) : n43_tau0 n (conj t) = conj (n43_tau0 n t) := by
  unfold n43_tau0
  rw [map_div₀, map_mul, map_ofNat, n77_q16_poch_conj, ← Complex.exp_conj]
  congr 2
  simp

/-- **The coefficients `a⁰_k` of `Φ₀` are real.** -/
theorem n77_q16_a0_real (k : ℕ) : conj (n62_s_a0 k) = n62_s_a0 k := by
  have htk : ∀ n, conj (n62_s_tk0 n k) = n62_s_tk0 n k := by
    intro n
    set U : Set ℂ := {t : ℂ | n43_poch t n ≠ 0}
    have hU : IsOpen U := isOpen_ne_fun (n43_differentiable_poch n).continuous continuous_const
    have hUc : ∀ u ∈ U, conj u ∈ U := by
      intro u hu h
      apply hu
      have := congrArg conj h
      rwa [n77_q16_poch_conj, Complex.conj_conj, map_zero] at this
    have hf : DifferentiableOn ℂ (n43_tau0 n) U := by
      intro t ht
      refine DifferentiableAt.differentiableWithinAt ?_
      unfold n43_tau0
      refine DifferentiableAt.div (by fun_prop) ?_ (mul_ne_zero two_ne_zero ht)
      exact ((n43_differentiable_poch n) t).const_mul 2
    have h0 : (0 : ℂ) ∈ U := n43_poch_ne (by simp [Real.pi_pos])
    have h := iteratedDeriv_real_of_conj_symm hU hUc hf (fun u _ ↦ n77_q16_tau0_conj n u) k h0
      (by simp)
    unfold n62_s_tk0
    rw [map_div₀, h, map_natCast]
  unfold n62_s_a0
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [map_mul, htk, map_pow, map_neg, map_one]

/-- The Nevanlinna–Sokal statement on `[θ₋, θ₊]` for the reflected function `t ↦ conj G(it̄/2π)`,
the Borel transform built on `a⁰_k`. -/
def n77_q16_BSR (G : ℂ → ℂ) (θm θp : ℝ) : Prop :=
  ∃ A σ R : ℝ, 0 < A ∧ 0 < σ ∧ 0 < R ∧ ∃ B : ℂ → ℂ,
    DifferentiableOn ℂ B {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} ∧
    (∀ ξ ∈ ball (0 : ℂ) σ⁻¹, HasSum (fun k ↦ n62_s_a0 k * ξ ^ k / (k ! : ℂ)) (B ξ)) ∧
    (∀ σ' > σ, ∀ θ ∈ Icc θm θp, ∀ ξ : ℂ, cexp (-(θ * I)) * ξ ∈ borelStrip σ'⁻¹ →
      ‖B ξ‖ ≤ sokalConst A σ σ' R * Real.exp (‖ξ‖ / R)) ∧
    (∀ θ ∈ Icc θm θp, ∀ t : ℂ, cexp (-(θ * I)) * t ∈ borelDisc R →
      conj (G (I * conj t / (2 * π))) = borelSum θ B t)

/-- **Schwarz reflection** of `n77_q16_BS` (the `a⁰_k` are real). -/
theorem n77_q16_refl {G : ℂ → ℂ} {θm θp : ℝ} (h : n77_q16_BS G θm θp) :
    n77_q16_BSR G (-θp) (-θm) := by
  obtain ⟨A, σ, R, hA, hσ, hR, B, hBd, hBs, hBb, hBe⟩ := h
  refine ⟨A, σ, R, hA, hσ, hR, ?_⟩
  have hU : IsOpen {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} := by
    have : {ξ : ℂ | ∃ θ ∈ Icc θm θp, cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} =
        ⋃ θ ∈ Icc θm θp, {ξ : ℂ | cexp (-(θ * I)) * ξ ∈ borelStrip σ⁻¹} := by
      ext ξ; simp
    rw [this]; exact isOpen_biUnion fun θ _ ↦ isOpen_rot_borelStrip θ _
  refine ⟨borelConj B, (differentiableOn_borelConj hU hBd).mono ?_,
    hasSum_conj_borel n77_q16_a0_real hBs, ?_, ?_⟩
  · rintro ξ ⟨θ, hθ, hξ⟩
    refine ⟨-θ, ⟨by linarith [hθ.2], by linarith [hθ.1]⟩, ?_⟩
    rw [n77_q14_rot_strip, neg_neg, Complex.conj_conj]; exact hξ
  · intro σ' hσ' θ hθ ξ hξ
    have h1 := hBb σ' hσ' (-θ) ⟨by linarith [hθ.2], by linarith [hθ.1]⟩ (conj ξ)
      (by rw [n77_q14_rot_strip, neg_neg, Complex.conj_conj]; exact hξ)
    rw [Complex.norm_conj] at h1
    unfold borelConj; rwa [Complex.norm_conj]
  · intro θ hθ t ht
    have hθ' : -θ ∈ Icc θm θp := ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hd : cexp (-(((-θ : ℝ) : ℂ) * I)) * conj t ∈ borelDisc R :=
      (conj_mem_rot_borelDisc (θ := θ) (R := R) (z := t)).2 ht
    have e := hBe (-θ) hθ' (conj t) hd
    rw [show θ = -(-θ) by ring, borelSum_conj, ← e]

/-- The reflection of the `ψ₀*` `J` part: directions `[19°, 164°]`. -/
theorem n77_q16_J0_refl : n77_q16_BSR n77_q16_GJ (n77_m9_deg 19) (n77_m9_deg 164) := by
  have h := n77_q16_refl n77_q16_thm316_one_J0
  have e1 : -n77_m9_deg (-19) = n77_m9_deg 19 := by unfold n77_m9_deg; push_cast; ring
  have e2 : -n77_m9_deg (-164) = n77_m9_deg 164 := by unfold n77_m9_deg; push_cast; ring
  rwa [e1, e2] at h

/-- The reflection of the `ψ₀*` `J − I` part: directions `[10.5°, 16°]`. -/
theorem n77_q16_JI0_refl : n77_q16_BSR n77_q16_GJI (n77_q10_hd 21) (n77_m9_deg 16) := by
  have h := n77_q16_refl n77_q16_thm316_one_JI0
  have e1 : -n77_q10_hd (-21) = n77_q10_hd 21 := by unfold n77_q10_hd; push_cast; ring
  have e2 : -n77_m9_deg (-16) = n77_m9_deg 16 := by unfold n77_m9_deg; push_cast; ring
  rwa [e1, e2] at h

/-- **v280 Theorem 316 (1) for `ψ₀*`** (`Φ₀`, coefficients `a⁰_k`): Borel summability of `Φ₀` to
`P q^{1/2} J(b + 1/(2b))` on `[−164°, −19°]` and to `P q^{1/2}(J − I)(b + 1/(2b))` on
`[−16°, −10.5°]` (continuation of the Borel transform to the strips around the rays,
Nevanlinna–Sokal bound, the function `= 𝒮_θ[B]` on `C_R(θ)`, `x = it/(2π)`), the
Schwarz-reflected sectors `[10.5°, 16°]`, `[19°, 164°]`, and `a⁰_k` real.
Scope: the targets are the cut-plane functions `n77_q16_GJ`, `n77_q16_GJI` (the `ψ₀*` sums are
`q^{1/2}` times the text's `H^{(0)}`-integrals, `n77_q16_shift`); the real-axis identification is
the restriction of the cut-plane identity.
[formalises: v280 Theorem 316 (1, the ψ₀* part)] -/
theorem n77_q16_thm316_one_psi0 :
    n77_q16_BS n77_q16_GJ (n77_m9_deg (-164)) (n77_m9_deg (-19)) ∧
    n77_q16_BS n77_q16_GJI (n77_m9_deg (-16)) (n77_q10_hd (-21)) ∧
    n77_q16_BSR n77_q16_GJI (n77_q10_hd 21) (n77_m9_deg 16) ∧
    n77_q16_BSR n77_q16_GJ (n77_m9_deg 19) (n77_m9_deg 164) ∧
    ∀ k, conj (n62_s_a0 k) = n62_s_a0 k :=
  ⟨n77_q16_thm316_one_J0, n77_q16_thm316_one_JI0, n77_q16_JI0_refl, n77_q16_J0_refl,
    n77_q16_a0_real⟩

/-- **v280 Theorem 316 (1)**: the `ψ₁*` part (`n77_q14_thm316_one_psi1`) and the `ψ₀*` part
(`n77_q16_thm316_one_psi0`).
Scope: as in the two parts (patch functions `n77_q10_Fp` for `ψ₁*`, cut-plane targets for `ψ₀*`).
[formalises: v280 Theorem 316 (1)] -/
theorem n77_q16_thm316_one :
    (n77_q10_T308F n77_q14_PJ n77_q13_Sh (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-164)) (n77_m9_deg (-19)) ∧
      n77_q10_T308F (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1) n77_m9_tgtJI
        (n77_m9_deg (-16)) (n77_q10_hd (-21)) ∧
      n77_q14_T308R (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1)
        (n77_q10_hd 21) (n77_m9_deg 16) ∧
      n77_q14_T308R n77_q14_PJ n77_q13_Sh (fun a ↦ a) (n77_m9_deg 19) (n77_m9_deg 164) ∧
      ∀ k, conj (n77_m9_c k (-1)) = n77_m9_c k (-1)) ∧
    (n77_q16_BS n77_q16_GJ (n77_m9_deg (-164)) (n77_m9_deg (-19)) ∧
    n77_q16_BS n77_q16_GJI (n77_m9_deg (-16)) (n77_q10_hd (-21)) ∧
    n77_q16_BSR n77_q16_GJI (n77_q10_hd 21) (n77_m9_deg 16) ∧
    n77_q16_BSR n77_q16_GJ (n77_m9_deg 19) (n77_m9_deg 164) ∧
    ∀ k, conj (n62_s_a0 k) = n62_s_a0 k) :=
  ⟨n77_q14_thm316_one_psi1, n77_q16_thm316_one_psi0⟩

/-- **v280 Theorem 316**: part (1) (`n77_q16_thm316_one`) and part (2) (`n77_q14_thm316_two`).
Scope: as in the parts.
[formalises: v280 Theorem 316] -/
theorem n77_q16_thm316 :
    (((n77_q10_T308F n77_q14_PJ n77_q13_Sh (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-164)) (n77_m9_deg (-19)) ∧
      n77_q10_T308F (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1) n77_m9_tgtJI
        (n77_m9_deg (-16)) (n77_q10_hd (-21)) ∧
      n77_q14_T308R (n77_q13_P (-32) 339) n77_q13_Sh (fun a ↦ a + 1)
        (n77_q10_hd 21) (n77_m9_deg 16) ∧
      n77_q14_T308R n77_q14_PJ n77_q13_Sh (fun a ↦ a) (n77_m9_deg 19) (n77_m9_deg 164) ∧
      ∀ k, conj (n77_m9_c k (-1)) = n77_m9_c k (-1)) ∧
    (n77_q16_BS n77_q16_GJ (n77_m9_deg (-164)) (n77_m9_deg (-19)) ∧
    n77_q16_BS n77_q16_GJI (n77_m9_deg (-16)) (n77_q10_hd (-21)) ∧
    n77_q16_BSR n77_q16_GJI (n77_q10_hd 21) (n77_m9_deg 16) ∧
    n77_q16_BSR n77_q16_GJ (n77_m9_deg 19) (n77_m9_deg 164) ∧
    ∀ k, conj (n62_s_a0 k) = n62_s_a0 k)) ∧
    ((n77_q10_T308F n77_q10_bJ1 {a : ℝ | 1 / 20 ≤ a ∧ a ≤ 3 / 25} (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-169)) (n77_m9_deg (-138)) ∧
      n77_q10_T308F n77_q10_bJ2 {a : ℝ | 1 / 10 ≤ a ∧ a ≤ 11 / 50} (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-167)) (n77_m9_deg (-102)) ∧
      n77_q10_T308F n77_q10_bJ3 {a : ℝ | 1 / 5 ≤ a ∧ a ≤ 2 / 5} (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-164)) (n77_m9_deg (-66)) ∧
      n77_q10_T308F n77_q10_bJ4 {a : ℝ | 7 / 20 ≤ a ∧ a ≤ 17 / 25} (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-156)) (n77_m9_deg (-42)) ∧
      n77_q10_T308F n77_q10_bJ5 {a : ℝ | 16 / 25 ≤ a ∧ a ≤ 22 / 25} (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-128)) (n77_m9_deg (-26)) ∧
      n77_q10_T308F n77_q10_bJ6 {a : ℝ | 17 / 20 ≤ a ∧ a ≤ 1} (fun a ↦ a) n77_m9_tgtJ
        (n77_m9_deg (-84)) (n77_m9_deg (-18))) ∧
      (n77_q10_T308F (n77_q13_P (-60) 328) {a : ℝ | 0 ≤ a ∧ a ≤ 3 / 20} (fun a ↦ a + 1)
        n77_m9_tgtJI (n77_m9_deg (-30)) (n77_m9_deg (-16)) ∧
      n77_q10_T308F (n77_q13_P (-46) 332) {a : ℝ | 3 / 25 ≤ a ∧ a ≤ 3 / 10} (fun a ↦ a + 1)
        n77_m9_tgtJI (n77_m9_deg (-23)) (n77_m9_deg (-14)) ∧
      n77_q10_T308F (n77_q13_P (-36) 334) {a : ℝ | 7 / 25 ≤ a ∧ a ≤ 11 / 25} (fun a ↦ a + 1)
        n77_m9_tgtJI (n77_m9_deg (-18)) (n77_m9_deg (-13)) ∧
      n77_q10_T308F (n77_q13_P (-26) 337) {a : ℝ | 21 / 50 ≤ a ∧ a ≤ 11 / 20} (fun a ↦ a + 1)
        n77_m9_tgtJI (n77_m9_deg (-13)) (n77_q10_hd (-23))) ∧
      (∀ k, conj (n77_m9_c k 1) = n77_m9_c k 1) ∧
      n77_q14_T308R n77_q10_bJ6 {a : ℝ | a = 1} (fun a ↦ a) (n77_m9_deg 18) (n77_m9_deg 84))) :=
  ⟨n77_q16_thm316_one, n77_q14_thm316_two⟩

end MockTheta.N77
