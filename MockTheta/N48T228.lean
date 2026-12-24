module

public import MockTheta.N48Line
public import MockTheta.N48Star
public import MockTheta.N48Amp
public import MockTheta.N44T228
import Mathlib.Tactic

/-!
# v216 Lemma P264 and Theorem 228 without hypotheses

The saddle point on the line `ℝ + iL/3` (`n48_line_saddle`, with the amplitude expansion
`n48_amp_hyp`) gives Lemma P264 (a) for `ξ = ω²`, `c = ω^k`; with the bound (b) (`n48_P264b`)
this is the hypothesis `n44_Hyp264` of `N44.n44_T228`, so Theorem 228 of v216 holds outright.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V215 MockTheta.V216 MockTheta.N44

/-- `C·t^{−C} ≤ D·t^{−D}` for `0 < t ≤ 1` and `|C| ≤ D`. -/
lemma n48_rpow_mono {t C D : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) (hD : |C| ≤ D) :
    C * t ^ (-C) ≤ D * t ^ (-D) := by
  refine (n44_rpow_abs ht ht1).trans ?_
  have h1 : t ^ (-|C|) ≤ t ^ (-D) := Real.rpow_le_rpow_of_exponent_ge ht ht1 (by linarith)
  exact mul_le_mul hD h1 (Real.rpow_pos_of_pos ht _).le ((abs_nonneg C).trans hD)

/-- The constants `𝔠_k` of Lemma P264 (a) for `ξ = ω²`, `c = ω^k`. -/
def n48_cc264 (k : Fin 3) : ℂ := n48_dK (om ^ 2) (om ^ (k : ℕ))

/-- The coefficients `c⁽³⁾_j(ω², ω^k)` of Lemma P264 (a). -/
def n48_b264 (k : Fin 3) (j : ℕ) : ℂ := n48_db (om ^ 2) (om ^ (k : ℕ)) j

lemma n48_line_om2 (k : ℕ) (J : ℕ) :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ 1 →
      ∃ ε : ℂ, Gx (om ^ 2) (om ^ k) (n44_tau t σ) =
        cexp (π ^ 2 / (180 * n44_tau t σ)) * n48_dK (om ^ 2) (om ^ k) *
          (∑ j ∈ range J, n48_db (om ^ 2) (om ^ k) j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J :=
  n48_line_saddle n48_bom2_cube n48_prim_om2 (norm_om_pow k)
    (by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow])
    (fun _ hδ ↦ n48_amp_hyp three_pos n48_bom2_cube hδ) J

/-- **Lemma P264 (a)** of v216 for `ξ = ω²`: for `c = ω^k` and every `J` there are `t₀`, `C`
(uniform in `k`) such that for `0 < t ≤ t₀`, `|σ| ≤ 1`, `τ = t(1 + iσ)`:
`G^{ω²}_c(τ) = e^{π²/(180τ)}·𝔠_k·(Σ_{j<J} b_{k,j}τ^j + ε)`, `|ε| ≤ C|τ|^J`, with
`𝔠_k = (1 + φ/2)^{−1/2}e^{iu₀/2}Π_r(1 − w₀ξ^r)^{r/3−1/2}`, `w₀ = cφ^{−1/3}`, and `b_{k,0} = 1`.

[formalises: v216 Lemma P264 (a)]

Scope: only `ξ = ω²` (the case used by Theorem 228; `ξ = ω` is the same proof with
`n48_prim_om`); `𝔠_k` is `n48_dK`, written as `(1 + φ/2)^{−1/2}e^{iu₀/2}e^{q₀(w₀)}` with
`q₀(w) = Σ_r (r/3 − 1/2)log(1 − wξ^r)` (`n48_dK_eq`); the coefficients are Laplace coefficients
(`lapCoef`) of the amplitude `e^{iũ/2}e^{q₀}Σ e_kτ^k`, the recipe `(R₃)` is not formalised. -/
theorem n48_P264a : ∀ J : ℕ, ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    |σ| ≤ 1 → ∃ ε : ℂ, Gx (om ^ 2) (om ^ (k : ℕ)) (n44_tau t σ) =
      cexp (π ^ 2 / (180 * n44_tau t σ)) * n48_cc264 k *
        (∑ j ∈ range J, n48_b264 k j * n44_tau t σ ^ j + ε) ∧ ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J := by
  intro J
  obtain ⟨a0, C0, ha0, h0⟩ := n48_line_om2 0 J
  obtain ⟨a1, C1, ha1, h1⟩ := n48_line_om2 1 J
  obtain ⟨a2, C2, ha2, h2⟩ := n48_line_om2 2 J
  refine ⟨min (min a0 a1) a2, max (max C0 C1) C2, by positivity, fun k t σ ht htt hσ ↦ ?_⟩
  have e0 : t ≤ a0 := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e1 : t ≤ a1 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e2 : t ≤ a2 := htt.trans (min_le_right _ _)
  have hp : 0 ≤ ‖n44_tau t σ‖ ^ J := by positivity
  fin_cases k
  · obtain ⟨ε, he, hb⟩ := h0 t σ ht e0 hσ
    exact ⟨ε, he, hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hp)⟩
  · obtain ⟨ε, he, hb⟩ := h1 t σ ht e1 hσ
    exact ⟨ε, he, hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hp)⟩
  · obtain ⟨ε, he, hb⟩ := h2 t σ ht e2 hσ
    exact ⟨ε, he, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩

lemma n48_b264_zero (k : Fin 3) : n48_b264 k 0 = 1 := n48_db_zero _ _

/-- **Lemma P264** of v216 for `ξ = ω²`: (a) and (b) together, in the form of the hypothesis
`n44_Hyp264` of Theorem 228, with `b_{k,0} = 1`.

[formalises: v216 Lemma P264]

Scope: only `ξ = ω²`, `c = ω^k` (the case used by Theorem 228; `ξ = ω` is the same proof);
(a) is `n48_P264a`, (b) is `n48_P264b`; `t₀`, `C` uniform in `k`; the text's `t^{−C}` with the
same `C`; the coefficients are Laplace coefficients, the recipe `(R₃)` is not formalised. -/
theorem n48_P264 : n44_Hyp264 n48_cc264 n48_b264 ∧ ∀ k, n48_b264 k 0 = 1 := by
  refine ⟨fun J _ ↦ ?_, n48_b264_zero⟩
  obtain ⟨a, Ca, ha, hA⟩ := n48_P264a J
  obtain ⟨b, Cb, hb, hB⟩ := n48_P264b
  set D := max (max Ca |Cb|) 0
  refine ⟨min (min a b) 1, D, by positivity, fun k t σ ht htt ↦ ⟨fun hσ ↦ ?_, fun h1 h2 ↦ ?_⟩⟩
  · obtain ⟨ε, he, hε⟩ := hA k t σ ht (htt.trans ((min_le_left _ _).trans (min_le_left _ _))) hσ
    exact ⟨ε, he, hε.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) (by positivity))⟩
  · have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
    refine (hB k t σ ht (htt.trans ((min_le_left _ _).trans (min_le_right _ _))) h1 h2).trans ?_
    exact mul_le_mul_of_nonneg_right (n48_rpow_mono ht ht1
      ((le_max_right _ _).trans (le_max_left _ _))) (Real.exp_pos _).le

/-- **Theorem 228** of v216: for every `J ≥ 1` there are `t₀`, `C` such that for `0 < t ≤ t₀`:
(a) for `|σ| ≤ 1`: `𝒪(ω·e^{−τ}) = e^{π²/(180τ)}(Σ_{j<J} d_jτ^j + ε)`, `|ε| ≤ C|τ|^J`;
(b) for `1 ≤ |σ| ≤ λ`: `|𝒪(ω·e^{−τ})| ≤ C·t^{−C}·e^{0.0537/t}`;
(c) `𝒪(ω²·e^{−τ}) = conj 𝒪(ω·e^{−τ̄})`.

[formalises: v216 Theorem 228]

Scope: `N44.n44_T228` with its hypothesis Lemma P264 discharged by `n48_P264`;
`d_j = Σ_k a_k𝔠_k b_{k,j}` (`n44_d3`) with the constants `𝔠_k` (`n48_cc264`) and Laplace
coefficients `b_{k,j}` (`n48_b264`, `b_{k,0} = 1`) of Lemma P264 (a); `λ = √15`, `𝒪` is
`V215.oeF`; (c) for every complex `τ`. -/
theorem n48_T228 :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (|σ| ≤ 1 → ∃ ε : ℂ, oeF (om * cexp (-n44_tau t σ)) =
        cexp (π ^ 2 / (180 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d3 n48_cc264 n48_b264 j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
      (1 ≤ |σ| → |σ| ≤ √15 →
        ‖oeF (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (0.0537 / t))) ∧
    ∀ τ : ℂ, oeF (om ^ 2 * cexp (-τ)) = starRingEnd ℂ (oeF (om * cexp (-starRingEnd ℂ τ))) :=
  n44_T228 n48_P264.1

end MockTheta.N48
