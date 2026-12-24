module

public import MockTheta.N25P332
public import MockTheta.N25C107
public import MockTheta.N25T266
public import MockTheta.N25C111
public import QSeries.Arithmetic.SqrtNegFive
import Mathlib.Tactic

/-!
# v245 Theorems 264, 266, Corollary 107 and v247 Corollary 111 for `φ₁₀`, `ψ₁₀`

The files `N25T264`, `N25C107`, `N25T266`, `N25C111` prove these results for an abstract
coefficient sequence `c` with the convolution identity `(θ₄c)[n] = n25_cone5 (M n)` and, for the
mod-4 law, the representation numbers of `s² + 5k²` as a hypothesis. Here both are discharged:

* the convolution identity is v245 Lemma P332 (`n25_a_conv_phi`, `n25_a_conv_psi`, `N25P332`);
* the representation numbers are `QSeries.Arithmetic.SqrtNegFive.card_sq_add_five_sq`
  (`n25_hypNeg5`).

So `n25_theorem264` and `n25_corollary107` hold without hypotheses, `n25_theorem266` is given
v245 Lemma P333 only (`n25_HypP333`), and `n25_corollary111` is given v245 Lemma P333 and the
congruence of v247 Theorem 270 (1) (`n25_HypT270`).
-/

@[expose] public section

open Finset

namespace MockTheta.N25

/-- The number of representations of `M ≡ ±1 (mod 5)` by `s² + 5k²` is `2Σ_{d∣M} χ₋₄(d)χ₅(d)`
(ideal theory of `ℤ[√−5]`, `QSeries.Arithmetic.SqrtNegFive`). -/
theorem n25_hypNeg5 : n25_HypNeg5 :=
  fun _ hM ↦ QSeries.Arithmetic.SqrtNegFive.card_sq_add_five_sq hM

/-- The mod-4 law for `φ₁₀`: `c(φ₁₀; n) ≡ [M = s²](−1)^{⌊2s/5⌋} + 2d₃(M_odd) (mod 4)`,
`M = 5n + 1`. -/
theorem n25_law_phi : n25_Mod4Law n25_cφ (fun n ↦ 5 * n + 1) :=
  n25_t264_law n25_hypNeg5 _ _ (Or.inl fun _ ↦ rfl) n25_a_conv_phi

/-- The mod-4 law for `ψ₁₀`, `M = 5n − 1`. -/
theorem n25_law_psi : n25_Mod4Law n25_cψ (fun n ↦ 5 * n - 1) :=
  n25_t264_law n25_hypNeg5 _ _ (Or.inr fun _ ↦ rfl) n25_a_conv_psi

/-- **v245 Theorem 264.** Let `(c, M)` be `(c(φ₁₀; ·), 5n + 1)` or `(c(ψ₁₀; ·), 5n − 1)`, and
`M = M(n) > 0`.
1. `c(n)` is odd iff `M` is a square, and if `M = s²`, `s > 0`, then
   `c(n) ≡ (−1)^{⌊2s/5⌋}χ₋₄(s_odd) (mod 4)`;
2. if `M` is not a square, then `c(n)` is even, `c(n) ≡ 2 (mod 4)` iff
   `M_odd = p^{4e+1}k²` with a prime `p ≡ 3 (mod 4)`, `e ≥ 0`, `p ∤ k`, and `c(n) ≡ 0 (mod 4)`
   otherwise.

Scope: `c(φ₁₀; n) = n25_cφ n`, `c(ψ₁₀; n) = n25_cψ n` are the coefficients of the series
`n25_phi10`, `n25_psi10` in `ℤ⟦X⟧` (`N25Defs`); `5 * n - 1` is the truncated subtraction, and
`0 < M n` is `n ≥ 1` for `ψ₁₀` and no condition for `φ₁₀`. `M_odd = n25_oddPart (M n)`,
`s_odd = n25_oddPart s`, `χ₋₄ = n25_χ4`. No hypothesis: Lemma P332 is `n25_a_lemmaP332`, and both
ideal counts of the text (`r₊` in `ℤ[φ]`, `r₋` in `ℤ[√−5]`) are proved. The proof evaluates
`N₊ + N₋` modulo 2 by pairing the divisors `d ↔ M/d` instead of the text's case distinction
over the primes modulo 20.

[formalises: v245 Theorem 264] -/
theorem n25_theorem264 (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hcM : (c = n25_cφ ∧ M = fun n ↦ 5 * n + 1) ∨ (c = n25_cψ ∧ M = fun n ↦ 5 * n - 1))
    (n : ℕ) (hn : 0 < M n) :
    ((Odd (c n) ↔ IsSquare (M n)) ∧
      ∀ s : ℕ, 0 < s → M n = s ^ 2 →
        c n ≡ (-1) ^ (2 * s / 5) * n25_χ4 (n25_oddPart s) [ZMOD 4]) ∧
    (¬ IsSquare (M n) → Even (c n) ∧
      (c n ≡ 2 [ZMOD 4] ↔ ∃ p e k : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ p ∣ k ∧
        n25_oddPart (M n) = p ^ (4 * e + 1) * k ^ 2) ∧
      ((¬ ∃ p e k : ℕ, p.Prime ∧ p % 4 = 3 ∧ ¬ p ∣ k ∧
        n25_oddPart (M n) = p ^ (4 * e + 1) * k ^ 2) → c n ≡ 0 [ZMOD 4])) := by
  rcases hcM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact n25_t264 n25_hypNeg5 _ _ (Or.inl fun _ ↦ rfl) n25_a_conv_phi n hn
  · exact n25_t264 n25_hypNeg5 _ _ (Or.inr fun _ ↦ rfl) n25_a_conv_psi n hn

/-- **v245 Corollary 107.** Let `(c, M)` be `(c(φ₁₀; ·), 5n + 1)` or `(c(ψ₁₀; ·), 5n − 1)`.
1. For every prime `p ≡ 1 (mod 4)` and every `n` with `p ∥ M(n)`: `c(n) ≡ 0 (mod 4)`; if
   `p ∥ M(r)`, then `p ∥ M(p²k + r)` for all `k`, and for `p ≠ 5` there are exactly `p − 1`
   such residues `r < p²`.
2. For every prime `p ≡ 3 (mod 4)`: `c(n) ≡ 0 (mod 4)` whenever `p³ ∥ M(n)`; and
   `c(n) ≡ 0 (mod 4)` whenever `M_odd` has two distinct prime factors of odd exponent.

Scope: as in `n25_theorem264`; `p^j ∥ M` is `p ^ j ∣ M ∧ ¬ p ^ (j + 1) ∣ M`, the exponents of
`M_odd` are `(n25_oddPart (M n)).factorization`. The condition `p ≠ 5` of the text is needed only
for the count `p − 1` (`5 ∤ M(n)`). For `ψ₁₀`, `M 0 = 0` satisfies none of the divisibility
hypotheses. No hypothesis.

[formalises: v245 Corollary 107] -/
theorem n25_corollary107 (c : ℕ → ℤ) (M : ℕ → ℕ)
    (hcM : (c = n25_cφ ∧ M = fun n ↦ 5 * n + 1) ∨ (c = n25_cψ ∧ M = fun n ↦ 5 * n - 1)) :
    (∀ p : ℕ, p.Prime → p % 4 = 1 →
      (∀ n, p ∣ M n → ¬ p ^ 2 ∣ M n → c n ≡ 0 [ZMOD 4]) ∧
      (∀ r, p ∣ M r → ¬ p ^ 2 ∣ M r → ∀ k, p ∣ M (p ^ 2 * k + r) ∧
        ¬ p ^ 2 ∣ M (p ^ 2 * k + r) ∧ c (p ^ 2 * k + r) ≡ 0 [ZMOD 4]) ∧
      (p ≠ 5 → ((range (p ^ 2)).filter fun r ↦ p ∣ M r ∧ ¬ p ^ 2 ∣ M r).card = p - 1)) ∧
    (∀ p : ℕ, p.Prime → p % 4 = 3 → ∀ n, p ^ 3 ∣ M n → ¬ p ^ 4 ∣ M n → c n ≡ 0 [ZMOD 4]) ∧
    (∀ n, ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      Odd ((n25_oddPart (M n)).factorization p) → Odd ((n25_oddPart (M n)).factorization q) →
      c n ≡ 0 [ZMOD 4]) := by
  rcases hcM with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact n25_c107 n25_hypNeg5 _ _ (Or.inl fun _ ↦ rfl) n25_a_conv_phi
  · exact n25_c107 n25_hypNeg5 _ _ (Or.inr fun _ ↦ rfl) n25_a_conv_psi

/-- **v245 Theorem 266**, given Lemma P333. For `n = 8k + 6`, `D = 5n + 1 = 40k + 31` and
`f = φ₁₀` (`k ≥ 0`), and for `n = 8k`, `D = 5n − 1 = 40k − 1` and `f = ψ₁₀` (`k ≥ 1`):
`c(f; n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄f)[n] (mod 8)`.

Scope: v245 Lemma P333 (holomorphic projection, valence formula on `X₀(400)`) is the hypothesis
`n25_HypP333`; Lemma P332 and Theorem 264 are proved. `H(D) = n25_H D` is the Hurwitz class
number as a rational number, and its integrality is part of the statement (`n25_H D = h`);
`½σ₁^{χ₅}(D)` is the integer `s` with `n25_σχ5 D = 2s`; `(θ₄f)[n]` is the convolution
`n25_conv n25_θ4c`. The parity of `H(D) + nh₅(D)` is proved through `H(D) ≡ τ(D)/2 (mod 2)` and
an explicit bijection instead of the text's orbit argument modulo `2𝒪₊`.

[formalises: v245 Theorem 266 (given Lemma P333)] -/
theorem n25_theorem266 (hP : n25_HypP333) :
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 31 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 31) = 2 * s ∧
      n25_cφ (8 * k + 6) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 31) +
        n25_conv n25_θ4c n25_cφ (8 * k + 6) [ZMOD 8]) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ h s : ℤ, n25_H ((40 * k - 1 : ℕ) : ℤ) = h ∧
      n25_σχ5 (40 * k - 1) = 2 * s ∧
      n25_cψ (8 * k) ≡ 2 * h + s + 2 * n25_nh5 (40 * k - 1) +
        n25_conv n25_θ4c n25_cψ (8 * k) [ZMOD 8]) := by
  constructor
  · intro k
    have hD : 5 * (8 * k + 6) + 1 = 40 * k + 31 := by ring
    have h := n25_e_theorem266 n25_cφ (fun n ↦ 5 * n + 1) (Or.inl fun _ ↦ rfl) n25_a_conv_phi
      n25_law_phi hP (8 * k + 6) (by show (5 * (8 * k + 6) + 1) % 8 = 7; omega)
    rw [n25_a_conv_phi]
    simpa only [hD] using h
  · intro k hk
    have hD : 5 * (8 * k) - 1 = 40 * k - 1 := by omega
    have h := n25_e_theorem266 n25_cψ (fun n ↦ 5 * n - 1) (Or.inr fun _ ↦ rfl) n25_a_conv_psi
      n25_law_psi hP (8 * k) (by show (5 * (8 * k) - 1) % 8 = 7; omega)
    rw [n25_a_conv_psi]
    simpa only [hD] using h

/-- **v247 Corollary 111**, given v245 Lemma P333 and the congruence of v247 Theorem 270 (1).
The congruence of v245 Theorem 266 also holds for `n = 8k + 2`, `D = 5n + 1 = 40k + 11` and
`f = φ₁₀`, and for `n = 8k + 4`, `D = 5n − 1 = 40k + 19` and `f = ψ₁₀` (`k ≥ 0`):
`c(f; n) ≡ 2H(D) + ½σ₁^{χ₅}(D) + 2nh₅(D) + (θ₄f)[n] (mod 8)`.

Scope: as in `n25_theorem266`. The two inputs from modular forms are hypotheses:
`n25_HypP333` (v245 Lemma P333) and `n25_HypT270` (`3c_D(F₁₀) ≡ 3H(D) (mod 2)` for
`D ≡ 3 (mod 8)`, v247 Theorem 270 (1), with `3c_D(F₁₀)` defined by the formula of that theorem,
`n25_F10`); the text's "unconditionally" means given these. v245 Theorem 264 and v247
Theorem 270 (2) are proved.

[formalises: v247 Corollary 111 (given Lemma P333 and the congruence of Theorem 270 part 1)] -/
theorem n25_corollary111 (hP : n25_HypP333) (hT : n25_HypT270) :
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 11 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 11) = 2 * s ∧
      n25_cφ (8 * k + 2) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 11) +
        n25_conv n25_θ4c n25_cφ (8 * k + 2) [ZMOD 8]) ∧
    (∀ k : ℕ, ∃ h s : ℤ, n25_H ((40 * k + 19 : ℕ) : ℤ) = h ∧ n25_σχ5 (40 * k + 19) = 2 * s ∧
      n25_cψ (8 * k + 4) ≡ 2 * h + s + 2 * n25_nh5 (40 * k + 19) +
        n25_conv n25_θ4c n25_cψ (8 * k + 4) [ZMOD 8]) := by
  constructor
  · intro k
    have hD : 5 * (8 * k + 2) + 1 = 40 * k + 11 := by ring
    have h := n25_e_corollary111 n25_cφ (fun n ↦ 5 * n + 1) (Or.inl fun _ ↦ rfl) n25_a_conv_phi
      n25_law_phi hP hT (8 * k + 2) (by show (5 * (8 * k + 2) + 1) % 8 = 3; omega)
    rw [n25_a_conv_phi]
    simpa only [hD] using h
  · intro k
    have hD : 5 * (8 * k + 4) - 1 = 40 * k + 19 := by omega
    have h := n25_e_corollary111 n25_cψ (fun n ↦ 5 * n - 1) (Or.inr fun _ ↦ rfl) n25_a_conv_psi
      n25_law_psi hP hT (8 * k + 4) (by show (5 * (8 * k + 4) - 1) % 8 = 3; omega)
    rw [n25_a_conv_psi]
    simpa only [hD] using h

end MockTheta.N25
