module

public import MockTheta.N48T227
public import MockTheta.N48T228
public import MockTheta.N44T229
public import MockTheta.N44C80
import Mathlib.Tactic

/-!
# v216 Lemma P263, Theorem 229 and Corollary 80 without hypotheses

The saddle point on the real line (`n48_real_saddle` for `N = 3`, `ξ ∈ {ω, ω²}`, `c³ = i`) gives
Lemma P263 (a) for the six functions of Theorem 229; with (b) (`n48_P263b`) this is the
hypothesis of `N44.n44_T229`. With Theorem 228 (`n48_T228`) Corollary 80 follows.
-/

@[expose] public section

open Complex Finset
open scoped Real

noncomputable section

namespace MockTheta.N48

open MockTheta.V215 MockTheta.V216 MockTheta.V210 MockTheta.N44

/-- The constants `𝔠⁺_k = 𝔠(ω, −iω^k)` of Lemma P263 (a). -/
def n48_ccp263 (k : Fin 3) : ℂ := n48_cK 3 om (-I * om ^ (k : ℕ))

/-- The constants `𝔠⁻_k = 𝔠(ω², −i(ω²)^k)` of Lemma P263 (a). -/
def n48_ccm263 (k : Fin 3) : ℂ := n48_cK 3 (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ))

/-- The coefficients `c⁽³⁾_j(ω, −iω^k)`. -/
def n48_bp263 (k : Fin 3) (j : ℕ) : ℂ := n48_cb 3 om (-I * om ^ (k : ℕ)) j

/-- The coefficients `c⁽³⁾_j(ω², −i(ω²)^k)`. -/
def n48_bm263 (k : Fin 3) (j : ℕ) : ℂ := n48_cb 3 (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) j

/-- The saddle point for `N = 3`, `ξ` a primitive cube root of unity, `c = −iζ^k`. -/
lemma n48_saddle_three {ξ : ℂ} (hξ : ξ ^ 3 = 1) (hP : n48_Prim 3 ξ) (hn : ‖ξ‖ = 1) (k : ℕ)
    (J : ℕ) : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ → σ ≤ √15 →
      ∃ ε : ℂ, Gx ξ (-I * ξ ^ k) (n44_tau t σ) = cexp (I * Vcl / (18 * n44_tau t σ)) *
        n48_cK 3 ξ (-I * ξ ^ k) *
          (∑ j ∈ range J, n48_cb 3 ξ (-I * ξ ^ k) j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J := by
  obtain ⟨t₀, C, ht₀, h⟩ := n48_real_saddle (c := -I * ξ ^ k) three_pos hξ hP
    (n48_bc_norm hn k) (n48_bc_cube hξ k)
    (fun _ hδ ↦ n48_amp_hyp three_pos hξ hδ) (n48_bAA three_pos hξ) J
  refine ⟨t₀, C, ht₀, fun t σ ht htt h0 h1 ↦ ?_⟩
  obtain ⟨ε, he, hε⟩ := h t σ ht htt h0 h1
  refine ⟨ε, ?_, hε⟩
  rw [he]
  congr 3; push_cast; ring

/-- The three `k` together, with `t₀`, `C` uniform in `k`. -/
lemma n48_saddle_three_unif {ξ : ℂ} (hξ : ξ ^ 3 = 1) (hP : n48_Prim 3 ξ) (hn : ‖ξ‖ = 1)
    (J : ℕ) : ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ → 0 ≤ σ →
      σ ≤ √15 → ∃ ε : ℂ, Gx ξ (-I * ξ ^ (k : ℕ)) (n44_tau t σ) =
        cexp (I * Vcl / (18 * n44_tau t σ)) * n48_cK 3 ξ (-I * ξ ^ (k : ℕ)) *
          (∑ j ∈ range J, n48_cb 3 ξ (-I * ξ ^ (k : ℕ)) j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J := by
  obtain ⟨a0, C0, ha0, h0⟩ := n48_saddle_three hξ hP hn 0 J
  obtain ⟨a1, C1, ha1, h1⟩ := n48_saddle_three hξ hP hn 1 J
  obtain ⟨a2, C2, ha2, h2⟩ := n48_saddle_three hξ hP hn 2 J
  refine ⟨min (min a0 a1) a2, max (max C0 C1) C2, by positivity,
    fun k t σ ht htt hσ hσ1 ↦ ?_⟩
  have e0 : t ≤ a0 := htt.trans ((min_le_left _ _).trans (min_le_left _ _))
  have e1 : t ≤ a1 := htt.trans ((min_le_left _ _).trans (min_le_right _ _))
  have e2 : t ≤ a2 := htt.trans (min_le_right _ _)
  have hp : 0 ≤ ‖n44_tau t σ‖ ^ J := by positivity
  fin_cases k
  · obtain ⟨ε, he, hb⟩ := h0 t σ ht e0 hσ hσ1
    exact ⟨ε, he, hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_left _ _).trans (le_max_left _ _)) hp)⟩
  · obtain ⟨ε, he, hb⟩ := h1 t σ ht e1 hσ hσ1
    exact ⟨ε, he, hb.trans (mul_le_mul_of_nonneg_right
      ((le_max_right _ _).trans (le_max_left _ _)) hp)⟩
  · obtain ⟨ε, he, hb⟩ := h2 t σ ht e2 hσ hσ1
    exact ⟨ε, he, hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp)⟩

/-- **Lemma P263 (a)** of v216 for the six functions of Theorem 229: for `ξ ∈ {ω, ω²}`,
`c = −iξ^k` (so `c³ = i`) and every `J` there are `t₀`, `C` (uniform in `ξ`, `k`) such that for
`0 < t ≤ t₀`, `0 ≤ σ ≤ λ`: `G^ξ_c(τ) = e^{iV/(18τ)}·𝔠(ξ, c)·(Σ_{j<J} c⁽³⁾_j(ξ, c)τ^j + ε)`,
`|ε| ≤ C|τ|^J`, `c⁽³⁾_0 = 1`, `𝔠 = (2/√3)^{1/2}e^{−iπ/12}e^{iu₀/2}Π_r(1 − w₀ξ^r)^{r/3−1/2}`.

[formalises: v216 Lemma P263 (a)]

Scope: the six functions `c = −iξ^k` used by Theorem 229 (the text: all `c³ = i`, the proof is
the same, `n48_real_saddle`); `𝔠` is `n48_cK` (`n48_cK_eq`: `e^{q₀(w₀)}`,
`q₀(w) = Σ_r (r/3 − 1/2)log(1 − wξ^r)`, `w₀ = c·e^{iu₀}`, `u₀ = −π/18`); the coefficients are
the Laplace coefficients `n48_cb` (`lapCoef`), the recipe `(R₃)` is not formalised. -/
theorem n48_P263a : ∀ J : ℕ, ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ k : Fin 3, ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
    0 ≤ σ → σ ≤ √15 →
      (∃ ε : ℂ, Gx om (-I * om ^ (k : ℕ)) (n44_tau t σ) = cexp (I * Vcl / (18 * n44_tau t σ)) *
        n48_ccp263 k * (∑ j ∈ range J, n48_bp263 k j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) ∧
      (∃ ε : ℂ, Gx (om ^ 2) (-I * (om ^ 2) ^ (k : ℕ)) (n44_tau t σ) =
        cexp (I * Vcl / (18 * n44_tau t σ)) * n48_ccm263 k *
          (∑ j ∈ range J, n48_bm263 k j * n44_tau t σ ^ j + ε) ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J) := by
  intro J
  obtain ⟨a, Ca, ha, hA⟩ := n48_saddle_three_unif om_cube n48_prim_om norm_om J
  obtain ⟨b, Cb, hb, hB⟩ := n48_saddle_three_unif n48_bom2_cube n48_prim_om2 n48_bnorm_om2 J
  refine ⟨min a b, max Ca Cb, lt_min ha hb, fun k t σ ht htt h0 h1 ↦ ⟨?_, ?_⟩⟩
  · obtain ⟨ε, he, hε⟩ := hA k t σ ht (htt.trans (min_le_left _ _)) h0 h1
    exact ⟨ε, he, hε.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · obtain ⟨ε, he, hε⟩ := hB k t σ ht (htt.trans (min_le_right _ _)) h0 h1
    exact ⟨ε, he, hε.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))⟩

/-- **Lemma P263** of v216 for the six functions of Theorem 229: (a) and (b) together, in the
form of the hypothesis `n44_Hyp263` of Theorem 229, with `c⁽³⁾_0 = 1`.

[formalises: v216 Lemma P263]

Scope: only the six functions `G^ω_{−iω^k}`, `G^{ω²}_{−i(ω²)^k}` used by Theorem 229 (the text:
`ξ ∈ {ω, ω²}`, all `c³ = i`); (a) is `n48_P263a`, (b) is `n48_P263b`; `t₀`, `C` uniform; the
text's `t^{−C}` with the same `C`; Laplace coefficients, the recipe `(R₃)` is not formalised. -/
theorem n48_P263 : n44_Hyp263 n48_ccp263 n48_bp263 n48_ccm263 n48_bm263 ∧
    (∀ k, n48_bp263 k 0 = 1) ∧ ∀ k, n48_bm263 k 0 = 1 := by
  refine ⟨fun J _ ↦ ?_, fun _ ↦ n48_cb_zero _ _ _, fun _ ↦ n48_cb_zero _ _ _⟩
  obtain ⟨a, Ca, ha, hA⟩ := n48_P263a J
  obtain ⟨b, Cb, hb, hB⟩ := n48_P263b
  set D := max (max Ca |Cb|) 0
  refine ⟨min (min a b) 1, D, by positivity, fun k t σ ht htt ↦
    ⟨fun h0 h1 ↦ ?_, fun h0 h1 ↦ ?_⟩⟩
  · obtain ⟨⟨ε, he, hε⟩, ⟨ε2, he2, hε2⟩⟩ :=
      hA k t σ ht (htt.trans ((min_le_left _ _).trans (min_le_left _ _))) h0 h1
    have hD : Ca ≤ D := (le_max_left _ _).trans (le_max_left _ _)
    exact ⟨⟨ε, he, hε.trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩,
      ⟨ε2, he2, hε2.trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩⟩
  · have ht1 : t ≤ 1 := htt.trans (min_le_right _ _)
    obtain ⟨hb1, hb2⟩ := hB k t σ ht (htt.trans ((min_le_left _ _).trans (min_le_right _ _))) h0 h1
    have hm := n48_rpow_mono ht ht1 ((le_max_right Ca |Cb|).trans (le_max_left _ (0 : ℝ)))
    have he := (Real.exp_pos (Vcl / (72 * t))).le
    exact ⟨hb1.trans (mul_le_mul_of_nonneg_right hm he),
      hb2.trans (mul_le_mul_of_nonneg_right hm he)⟩

/-- **Theorem 229** of v216: with `ζ = e^{iπ/3}`, for every `J ≥ 1` there are `t₀`, `C` such
that for `0 < t ≤ t₀`: (a) for `0 ≤ σ ≤ λ`:
`𝒪(ζe^{−τ}) = e^{iV/(18τ)}(Σ_{j<J} d⁺_jτ^j + ε) + 𝔈`, `|ε| ≤ C|τ|^J`,
`|𝔈| ≤ C·t^{−C}·e^{V/(72t)}`; (b) for `−λ ≤ σ ≤ 0` the same with `e^{−iV/(18τ)}` and `d⁻_j`;
(c) `𝒪(ζe^{−t}) = e^{iV/(18t)}Σ_{j<J} d⁺_jt^j + e^{−iV/(18t)}Σ_{j<J} d⁻_jt^j + O(t^J)`;
(d) `𝒪(ζ̄e^{−τ}) = conj 𝒪(ζe^{−τ̄})`.

[formalises: v216 Theorem 229]

Scope: `N44.n44_T229` with its hypothesis Lemma P263 discharged by `n48_P263`; `d^±_j` are
`n44_d6p`, `n44_d6m` of the constants `n48_ccp263`, `n48_ccm263` and the Laplace coefficients
`n48_bp263`, `n48_bm263` of Lemma P263 (a); `λ = √15`, `V = Cl₂(π/3)` (`V210.Vcl`), `𝒪` is
`V215.oeF`; (d) for every complex `τ`. -/
theorem n48_T229 :
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ →
      (0 ≤ σ → σ ≤ √15 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (I * Vcl / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6p n48_ccp263 n48_bp263 j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t))) ∧
      (-√15 ≤ σ → σ ≤ 0 → ∃ ε E : ℂ, oeF (n44_z6 * cexp (-n44_tau t σ)) =
        cexp (-(I * Vcl) / (18 * n44_tau t σ)) *
          (∑ j ∈ range J, n44_d6m n48_ccm263 n48_bm263 j * n44_tau t σ ^ j + ε) + E ∧
        ‖ε‖ ≤ C * ‖n44_tau t σ‖ ^ J ∧ ‖E‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (72 * t)))) ∧
    (∀ J : ℕ, 1 ≤ J → ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t : ℝ, 0 < t → t ≤ t₀ →
      ‖oeF (n44_z6 * cexp (-(t : ℂ))) -
        (cexp (I * Vcl / (18 * (t : ℂ))) *
            ∑ j ∈ range J, n44_d6p n48_ccp263 n48_bp263 j * (t : ℂ) ^ j +
          cexp (-(I * Vcl) / (18 * (t : ℂ))) *
            ∑ j ∈ range J, n44_d6m n48_ccm263 n48_bm263 j * (t : ℂ) ^ j)‖ ≤ C * t ^ J) ∧
    ∀ τ : ℂ, oeF (starRingEnd ℂ n44_z6 * cexp (-τ)) =
      starRingEnd ℂ (oeF (n44_z6 * cexp (-starRingEnd ℂ τ))) :=
  n44_T229 n48_P263.1

/-- **Corollary 80** of v216: there are `t₀`, `C` such that for `0 < t ≤ t₀` and
`|σ| ≤ λ = √15`, `τ = t(1 + iσ)`: `|𝒪(ζe^{−τ})| ≤ C·t^{−C}·e^{π²/(180t)}` for `ζ = ω, ω²` and
`|𝒪(ζe^{−τ})| ≤ C·t^{−C}·e^{V/(36t)}` for `ζ = e^{±iπ/3}`.

[formalises: v216 Corollary 80]

Scope: `N44.n44_C80` with its hypotheses (Theorems 228 and 229) discharged by `n48_T228` and
`n48_T229`; `𝒪` is `V215.oeF`, `V = Cl₂(π/3)` is `V210.Vcl`, `t^{−C}` the real power. -/
theorem n48_C80 :
    ∃ t₀ C : ℝ, 0 < t₀ ∧ ∀ t σ : ℝ, 0 < t → t ≤ t₀ → |σ| ≤ √15 →
      ‖oeF (om * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (π ^ 2 / (180 * t)) ∧
      ‖oeF (om ^ 2 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (π ^ 2 / (180 * t)) ∧
      ‖oeF (n44_z6 * cexp (-n44_tau t σ))‖ ≤ C * t ^ (-C) * Real.exp (Vcl / (36 * t)) ∧
      ‖oeF (starRingEnd ℂ n44_z6 * cexp (-n44_tau t σ))‖ ≤
        C * t ^ (-C) * Real.exp (Vcl / (36 * t)) :=
  n44_C80 (d := n44_d3 n48_cc264 n48_b264) n48_T228.1 n48_T229.1

end MockTheta.N48
