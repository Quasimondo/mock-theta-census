module

public import MockTheta.N75KZLap
public import MockTheta.N75IC84
import Mathlib.Tactic

/-!
# v219 Lemma P273, Theorem 232, Corollary 84 and v220 Corollary 85

Lemma P273 (a), (b) of v219 for `c = ±z` (`n75_k_H273b`, `N75KZLap.lean`) discharges the
hypothesis `n75_i_H273b` of `N75IH273.lean` and `N75IC84.lean`.
-/

@[expose] public section

open Complex Set Metric
open scoped Real

noncomputable section

namespace MockTheta.N75

open MockTheta.V210 MockTheta.V215 MockTheta.N44

lemma n75_k_cc_eq (B : V211.BD) {g : ℂ → ℂ} {t₀ : ℝ} (ht₀ : 0 < t₀) {w : ℂ} {b : ℕ → ℂ}
    (hb : b 0 = 1) (hF : n75_i_HForm B g (I * Vcl / 8) t₀ 0.0392)
    (hE : n75_i_RealExp g (I * Vcl / 8) (fun k ↦ n44_cc w * b k)) :
    ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * B.b 0 * Real.Gamma (1 / 2) = n44_cc w := by
  have h := n75_i_coeff_eq B ht₀ (by norm_num) hF hE 0
  simp only [hb, mul_one] at h
  rw [h, V211.BD.dK]
  simp [V211.BD.cB, V211.BD.bj]

lemma n75_k_bdd (B : V211.BD) :
    DifferentiableOn ℂ B.b (closedBall 0 B.ρ) ∧ ∃ M : ℝ, ∀ ξ ∈ closedBall (0 : ℂ) B.ρ,
      ‖B.b ξ‖ ≤ M := by
  have hd := B.diff.mono (closedBall_subset_ball B.hρ')
  refine ⟨hd, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) B.ρ).exists_bound_of_continuousOn
    hd.continuousOn
  exact ⟨M, hM⟩

/-- **Lemma P273 (a), (b)** of v219 for `c = ±z`: functions `𝔟_±` holomorphic and bounded on
`|ξ| ≤ ρ⁽⁴⁾ = 0.096` with `𝔟_±(0)Γ(½)/(2π)^{1/2} = 𝔠_±`, and the Laplace form
`G_{±z}(τ) = (2πτ)^{−1/2}e^{τ/8}e^{iV/(8τ)}(∫₀^{0.05} e^{−ξ/τ}ξ^{−1/2}𝔟_±(ξ)dξ + ε)`,
`|ε| ≤ C·t^{−1}e^{−0.0392ϰ}`, for `0 < t ≤ t₀`, `0 ≤ σ ≤ √15`.

Scope: `t^{−1}` for the `t^{−C}` of the text and `κ₀⁽⁴⁾ = 0.0392` (the text: `κ₀/4 = 0.03927`);
`t₀ = 1/200`. `𝔟_±(ξ) = 𝔟̂(4ξ)` where `𝔟̂` is the function of Lemma P244 (a) of v211 for the
amplitude and kernel of `𝔦_{±z}` in the variable `û = 2ũ + π/2`, `τ′ = 4τ` (the text's
`Φ⁽⁴⁾(u) = ¼Φ_i(2u)` used through this change of scale; the Morse map of v212/v218 at `q = i`).
The value `𝔟_±(0)` is obtained from the comparison with Lemma P259 (a) of v215 (the coefficient
`j = 0` of the proof of (c)), not by the computation `√2·A_c(ũ₀)u⁽⁴⁾′(0)` of the text.
[formalises: v219 Lemma P273 (a and b)] -/
theorem n75_k_P273ab :
    ∃ Bp Bm : V211.BD, Bp.ρ = 0.096 ∧ Bp.s1 = 0.05 ∧ Bm.ρ = 0.096 ∧ Bm.s1 = 0.05 ∧
      DifferentiableOn ℂ Bp.b (closedBall 0 0.096) ∧
      DifferentiableOn ℂ Bm.b (closedBall 0 0.096) ∧
      (∃ M : ℝ, ∀ ξ ∈ closedBall (0 : ℂ) 0.096, ‖Bp.b ξ‖ ≤ M ∧ ‖Bm.b ξ‖ ≤ M) ∧
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * Bp.b 0 * Real.Gamma (1 / 2) = n44_cc n44_w6 ∧
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * Bm.b 0 * Real.Gamma (1 / 2) = n44_cc (-n44_w6) ∧
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧
        n75_i_HForm Bp (Gx (-1) zq) (I * Vcl / 8) t₀ 0.0392 ∧
        n75_i_HForm Bm (Gx (-1) (-zq)) (I * Vcl / 8) t₀ 0.0392 := by
  obtain ⟨Bp, Bm, hρp, hsp, hρm, hsm, t₀, ht₀, ht₀1, hFp, hFm⟩ := n75_k_H273b
  obtain ⟨dp, Mp, hMp⟩ := n75_k_bdd Bp
  obtain ⟨dm, Mm, hMm⟩ := n75_k_bdd Bm
  rw [hρp] at dp hMp
  rw [hρm] at dm hMm
  refine ⟨Bp, Bm, hρp, hsp, hρm, hsm, dp, dm, ⟨max Mp Mm, fun ξ hξ ↦
    ⟨(hMp ξ hξ).trans (le_max_left _ _), (hMm ξ hξ).trans (le_max_right _ _)⟩⟩,
    n75_k_cc_eq Bp ht₀ (N48.n48_cb_zero _ _ _) hFp n75_i_realExp_p,
    n75_k_cc_eq Bm ht₀ (N48.n48_cb_zero _ _ _) hFm n75_i_realExp_m,
    t₀, ht₀, ht₀1, hFp, hFm⟩

/-- **Lemma P273** of v219: (a), (b) as in `n75_k_P273ab`, and (c) (`n75_g_H273c`: the factorial
bounds for `b^±_j`, `d^±_j` and the remainder bound of the expansion of `G_{±z}`).

Scope: as in `n75_k_P273ab` and `N75.n75_g_H273c`.
[formalises: v219 Lemma P273] -/
theorem n75_k_P273 :
    (∃ Bp Bm : V211.BD, Bp.ρ = 0.096 ∧ Bp.s1 = 0.05 ∧ Bm.ρ = 0.096 ∧ Bm.s1 = 0.05 ∧
      DifferentiableOn ℂ Bp.b (closedBall 0 0.096) ∧
      DifferentiableOn ℂ Bm.b (closedBall 0 0.096) ∧
      (∃ M : ℝ, ∀ ξ ∈ closedBall (0 : ℂ) 0.096, ‖Bp.b ξ‖ ≤ M ∧ ‖Bm.b ξ‖ ≤ M) ∧
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * Bp.b 0 * Real.Gamma (1 / 2) = n44_cc n44_w6 ∧
      ((2 * π : ℝ) : ℂ) ^ (-(1 / 2 : ℂ)) * Bm.b 0 * Real.Gamma (1 / 2) = n44_cc (-n44_w6) ∧
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ ≤ 1 / 2 ∧
        n75_i_HForm Bp (Gx (-1) zq) (I * Vcl / 8) t₀ 0.0392 ∧
        n75_i_HForm Bm (Gx (-1) (-zq)) (I * Vcl / 8) t₀ 0.0392) ∧ n75_g_H273c :=
  ⟨n75_k_P273ab, n75_i_H273c n75_k_H273b⟩

/-- **Theorem 232** of v219: with `J = ⌊√n/2⌋`, `J₄ = ⌊√n/8⌋`,
`c(n) = C_J(n) + C⁽⁴⁾_{J₄}(n) + O(e^{0.4999√n})`.

Scope: as in `N75.n75_g_T232`, with Lemma P273 proved (`n75_k_P273`).
[formalises: v219 Theorem 232] -/
theorem n75_k_T232 : n75_b2_T232 := n75_i_T232 n75_k_H273b

/-- **Corollary 84** of v219, given (L1): for every `c′ ≥ 0.4999`,
`(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{c′√n})` if and only if `−2p(n) = C_{J(n)}(n) + O(e^{c′√n})`.

Scope: as in `N75.n75_g_C84`, with Lemma P273 proved.
[formalises: v219 Corollary 84 (given L1)] -/
theorem n75_k_C84 (V1 p : ℕ → ℝ) (hL1 : n75_b2_L1 V1 p) {c : ℝ} (hc : 0.4999 ≤ c) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (c * √(n : ℝ))) ↔
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |-2 * p n - N71.n71_f_C n| ≤ K * Real.exp (c * √(n : ℝ)) :=
  n75_i_C84 V1 p hL1 n75_k_H273b hc

/-- **Corollary 85 (b)** of v220, given (L1): `(−1)ⁿV₁(n) = C⁽⁴⁾_{J₄(n)}(n) + O(e^{0.4999√n})`.

Scope: as in `N75.n75_g_C85b`, with Lemma P273 proved.
[formalises: v220 Corollary 85 (b, given L1)] -/
theorem n75_k_C85b (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) :
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_i_C85b V1 p hp hv hL1 n75_k_H273b

/-- **Corollary 85** of v220, both parts, given (L1).

Scope: as in `N75.n75_g_C85`, with Lemma P273 proved.
[formalises: v220 Corollary 85 (given L1)] -/
theorem n75_k_C85 (V1 p : ℕ → ℝ) (hp : n75_b3_coeff p n75_b1_P)
    (hv : n75_b3_coeff V1 n75_b1_v1) (hL1 : n75_b1_L1) :
    (∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |N55.n55_c n - N71.n71_f_C n - (-1) ^ n * V1 n| ≤ K * Real.exp (0.4999 * √(n : ℝ))) ∧
    ∃ K : ℝ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      |(-1) ^ n * V1 n - n75_b2_C4 (n75_b2_J4 n) n| ≤ K * Real.exp (0.4999 * √(n : ℝ)) :=
  n75_i_C85 V1 p hp hv hL1 n75_k_H273b

end MockTheta.N75
