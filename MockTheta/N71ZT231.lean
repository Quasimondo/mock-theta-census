module

public import MockTheta.N71ZFinal
public import MockTheta.N71HP250
import Mathlib.Tactic

/-!
# v218 Theorem 231, Corollary 82 (b) and v219 Corollary 83 without hypotheses

The last open input, Lemma P250 (c) of v212 (`n71_f_H250`), is `n71_h_H250` (`ρ_i = 0.28`,
`σ₁ = 0.2`, `κ₀ = 0.158 ≥ 0.157`).
-/

@[expose] public section

noncomputable section

namespace MockTheta.N71

/-- **Theorem 231** of v218 (the coefficients of `θ₄·𝒪` down to the fourth roots of unity): with
`J(n) = ⌊√n/2⌋`, `c(n) = (−1)ⁿ√π·Re[(1 + i)(2/√3)^{1/2}Σ_{j<J} β_j𝔅^{½}_j(A₁, n)] + F₄(n) +
O(n^{−1}e^{(√V/2)√n})`, as `|c(n) − C(n) − F₄(n)| ≤ K·n^{−1}e^{w}` for all `n ≥ 1`.

Scope: `c(n) = N55.n55_c n`, the cut series `n71_f_C n` (with `β_j = V190.bP j` by Theorem 226
of v213, `𝔅^{½}_j = n60d_B`), `F₄ = N44.n44_F4`, `w = √(Vn)/2`; at `q = ±i` the proof uses
Theorem 227 of v215 (error `e^{V/(32t)}`) instead of Theorem 230 (b) of v217, which suffices.
[formalises: v218 Theorem 231] -/
theorem n71_z_T231 :
    ∃ K, ∀ n : ℕ, 1 ≤ n → |N55.n55_c n - n71_f_C n - N44.n44_F4 n| ≤
      K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_z_theorem231 n71_h_H250

/-- **Corollary 82 (b)** of v218: under Ramanujan's identity `(L1)`
`−2p(n) = c(n) − (−1)ⁿV₁(n)`, `−2p(n) = C_J(n) + F₄(n) − (−1)ⁿV₁(n) + O(n^{−1}e^{w})`.

Scope: `(L1)` is a hypothesis on arbitrary sequences `p`, `V₁` (the text: "given the identity
(L1) of v192"); explicit constant for `n ≥ 1`.
[formalises: v218 Corollary 82 (b)] -/
theorem n71_z_C82b (V1 p : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n) :
    ∃ K, ∀ n : ℕ, 1 ≤ n →
      |-2 * p n - (n71_f_C n + N44.n44_F4 n - (-1) ^ n * V1 n)| ≤
        K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  n71_z_corollary82b n71_h_H250 V1 p hL1

/-- **Corollary 83 (b)** of v219: under `(L1)` and the theorem of Folsom, Males, Rolen and
Storzer, `−2p(n) = C_{J(n)}(n) + O(n^{−1}e^{(√V/2)√n})`.

Scope: `N52.n52_ca_C83b` with `c = n55_c`, `C = n71_f_C` and Theorem 231 (`n71_z_T231`);
`(L1)` and the literature theorem are hypotheses on arbitrary sequences `p`, `V₁`, exactly the
sources the text names besides Theorem 231.
[formalises: v219 Corollary 83 (b)] -/
theorem n71_z_C83b (V1 p : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n)
    (hFMRS : ∃ K, ∀ n, 1 ≤ n → |V1 n - N44.n44_M n| ≤
      K * ((√n)⁻¹ * |N44.n44_M n| + (√n)⁻¹ * Real.exp (N44.n44_wn n / 2))) :
    ∃ K, ∀ n, 1 ≤ n → |-2 * p n - n71_f_C n| ≤ K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  N52.n52_ca_C83b N55.n55_c V1 p n71_f_C hL1 n71_z_T231 hFMRS

/-- **Corollary 83** of v219, both parts: (a) `(−1)ⁿM(n) = F₄(n)` (`N44.n44_C83a`); (b)
`n71_z_C83b`.

Scope: as the two parts; `(L1)` and the theorem of Folsom, Males, Rolen and Storzer are
hypotheses on arbitrary sequences.
[formalises: v219 Corollary 83] -/
theorem n71_z_C83 (V1 p : ℕ → ℝ) (hL1 : ∀ n, -2 * p n = N55.n55_c n - (-1) ^ n * V1 n)
    (hFMRS : ∃ K, ∀ n, 1 ≤ n → |V1 n - N44.n44_M n| ≤
      K * ((√n)⁻¹ * |N44.n44_M n| + (√n)⁻¹ * Real.exp (N44.n44_wn n / 2))) :
    (∀ n, 1 ≤ n → (-1 : ℝ) ^ n * N44.n44_M n = N44.n44_F4 n) ∧
    ∃ K, ∀ n, 1 ≤ n → |-2 * p n - n71_f_C n| ≤ K * ((n : ℝ)⁻¹ * Real.exp (N44.n44_wn n)) :=
  ⟨fun _ hn ↦ N44.n44_C83a hn, n71_z_C83b V1 p hL1 hFMRS⟩

end MockTheta.N71
