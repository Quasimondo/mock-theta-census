module

public import MockTheta.N71FThm231
public import MockTheta.N71GT230
import Mathlib.Tactic

/-!
# Theorem 231 of v218 with Lemma P267 (b) and Corollary 81 of v217 discharged

Lemma P267 (b) at `Λ = √224` (`n71_a_P267b1_224`, `n71_a2_P267b2_224`) and Corollary 81
(`n71_g_C81`) are proved in `N71AP267.lean`, `N71A2P267.lean`, `N71GT230.lean`; this file
plugs them into `n71_f_thm231`, `n71_f_cor82b` and `n71_f_cor83`, which leaves Lemma P271 (b),
the bound on `β_j` (v218) and Lemma P250 (v212) as hypotheses.
-/

@[expose] public section

open Complex Real

noncomputable section

namespace MockTheta.N71

lemma n71_f_H267b1_holds : n71_f_H267b1 := fun J _ ↦ by
  obtain ⟨C, hC⟩ := n71_a_P267b1_224 J
  exact ⟨1 / 75, by norm_num, C, hC⟩

lemma n71_f_H267b2_holds : n71_f_H267b2 := by
  obtain ⟨C, hC⟩ := n71_a2_P267b2_224
  exact ⟨1 / 2, by norm_num, C, 2, hC⟩

lemma n71_f_H81_holds : n71_f_H81 := by
  obtain ⟨t₀, ht₀, C, hC⟩ := n71_g_C81
  refine ⟨t₀, ht₀, C, fun t θ ht htt h1 h2 ↦ ?_⟩
  rw [Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  exact hC t θ ht htt h1 h2

/-- **Theorem 231 of v218**:
`c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J(n)} β_j𝔅^{½}_j(A₁, n)] + F₄(n) + O(n^{−1}e^{w})`,
`J(n) = ⌊√n/2⌋`, `w = √(Vn)/2`, with an explicit constant for all `n ≥ 1`.
Scope: `c(n) = n55_c n`, the cut series is `n71_f_C n`. Lemma P271 (b) and the bound
`|β_j| ≤ K·j!·0.385^{−j}` of v218 (`n71_f_H271`, `n71_f_H271a`) and Lemma P250 of v212 with
`ρ = 0.28`, `σ₁ = 0.2`, `κ₀ ≥ 0.157` (`n71_f_H250`) are hypotheses; Lemma P267 (b) and
Corollary 81 of v217 are proved. At `q = ±i` the sectors use Theorem 227 (exponent
`V/16 + V/32`) instead of Theorem 230 (b), and the Hankel contour the horizontal ray
`Im τ = 8t` instead of arcs (harmless: every exponent stays `≤ 0.1265 < V/8`).
[formalises: v218 Theorem 231 (given Lemmas P271 and P250)] -/
theorem n71_f_theorem231 (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250) :
    ∃ K, ∀ n : ℕ, 1 ≤ n → |N55.n55_c n - n71_f_C n - N44.n44_F4 n| ≤
      K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_f_thm231 h271 h271a h250 n71_f_H267b1_holds n71_f_H267b2_holds n71_f_H81_holds

/-- **Corollary 82 (b)** of v218: under `(L1)` `−2p(n) = c(n) − (−1)ⁿV₁(n)` (for arbitrary
sequences `p`, `V₁`), `−2p(n) = C_{J(n)}(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.
Scope: the hypotheses of `n71_f_theorem231`; explicit constant for `n ≥ 1`.
[formalises: v218 Corollary 82 (b, given Lemmas P271 and P250)] -/
theorem n71_f_corollary82b (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (V1 p : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n) :
    ∃ K, ∀ n : ℕ, 1 ≤ n →
      |-2 * p n - (n71_f_C n + N44.n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_f_cor82b h271 h271a h250 n71_f_H267b1_holds n71_f_H267b2_holds n71_f_H81_holds V1 p hL1

/-- **Corollary 83** of v219, both parts: (a) `(−1)ⁿM(n) = F₄(n)` for `n ≥ 1`;
(b) `−2p(n) = C_{J(n)}(n) + O(n^{−1}e^{w})`.
Scope: `n52_ca_C83_whole` with `c = n55_c`, `C = n71_f_C` and `hT231` discharged by
`n71_f_theorem231`. `(L1)` (Ramanujan's identity) and the theorem of Folsom, Males, Rolen and
Storzer (`hFMRS`) stay hypotheses on arbitrary sequences `p`, `V₁`, as in the text (both
literature); so do Lemmas P271 (b) and P250 behind Theorem 231.
[formalises: v219 Corollary 83 (given Lemmas P271 and P250)] -/
theorem n71_f_corollary83 (h271 : n71_f_H271) (h271a : n71_f_H271a) (h250 : n71_f_H250)
    (V1 p : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n)
    (hFMRS : ∃ K, ∀ n, 1 ≤ n → |V1 n - N44.n44_M n| ≤
      K * ((√n)⁻¹ * |N44.n44_M n| + (√n)⁻¹ * Real.exp (N44.n44_wn n / 2))) :
    (∀ n, 1 ≤ n → (-1 : ℝ) ^ n * N44.n44_M n = N44.n44_F4 n) ∧
    ∃ K, ∀ n, 1 ≤ n → |-2 * p n - n71_f_C n| ≤ K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_f_cor83 h271 h271a h250 n71_f_H267b1_holds n71_f_H267b2_holds n71_f_H81_holds V1 p hL1
    hFMRS

end MockTheta.N71
