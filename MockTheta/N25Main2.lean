module

public import MockTheta.N25T246A
public import MockTheta.N25C100
public import MockTheta.N25P313B
import Mathlib.Tactic

/-!
# v235 Theorem 246, Corollary 100 and v244 Corollary 106 for `ψ₀`, `ψ₁`, `f₀`, `f₁`

The mod-4 classification of the coefficients of the fifth order mock theta functions `ψ₀`, `ψ₁`
(and of `f₀` at odd, `f₁` at even indices), assembled from

* part 1 (`n25_theorem246_1`, `N25T246A`: v235 Lemma P312 (c), no hypothesis),
* part 2 and Corollary 100 from named inputs (`n25_k_theorem246_2`, `n25_k_corollary100`,
  `N25T246`, `N25C100`),
* v235 Lemma P313 (d) (`n25_l_hypT`, `N25P313B`: no hypothesis).

Two inputs remain hypotheses:

* `n25_HypP330` (v244 Lemma P330: a class number relation proved in the text by holomorphic
  projection and the valence formula), which gives v244 Theorem 263 = Observation M98;
* `n25_kHypH` (`H(D)` modulo `4` for `D ≡ 11, 59 (mod 60)`: the Hurwitz–Dirichlet formula for
  `H(D₀f²)`, Gauss's genus theory and Rédei's theorem on `h(−pq)` modulo `4`).
-/

@[expose] public section

open Finset PowerSeries

namespace MockTheta.N25

/-- The statement of v235 Theorem 246 for one coefficient `c` with `D = D₀f²`: (1) `c` is odd
iff `D₀ = p` is a prime with `v_p(D) ≡ 1 (mod 4)` (`n25_kOne D`), and a prime squarefree part is
`≡ 11, 59 (mod 60)`; (2) otherwise the law `n25_kLaw246 c D` for `c` modulo `4`. -/
def n25_Law246 (c : ℤ) (D : ℕ) : Prop :=
  (Odd c ↔ n25_kOne D) ∧
    (∀ p f : ℕ, p.Prime → D = p * f ^ 2 → p % 60 = 11 ∨ p % 60 = 59) ∧ n25_kLaw246 c D

/-- Part 1 of Theorem 246 for `ψ₀` in the encoding `n25_kOne`. -/
theorem n25_odd_psi0 (n : ℕ) (hn : 1 ≤ n) : Odd (n25_dcψ0 n) ↔ n25_kOne (60 * n - 1) :=
  (n25_i_T246_1_exists.1 n hn _ (Or.inl rfl)).1

/-- Part 1 of Theorem 246 for `ψ₁` in the encoding `n25_kOne`. -/
theorem n25_odd_psi1 (n : ℕ) : Odd (n25_dcψ1 n) ↔ n25_kOne (60 * n + 11) :=
  (n25_i_T246_1_exists.2 n _ (Or.inl rfl)).1

/-- **v235 Theorem 246, part 2**, given v244 Lemma P330 and `H(D)` modulo 4: let `D = 60n − 1`,
`c(n) = c(ψ₀; n)` (`n ≥ 1`; also `c(f₀; n)` for odd `n`), or `D = 60n + 11`, `c(n) = c(ψ₁; n)`
(also `c(f₁; n)` for even `n`), `D = D₀f²` with `D₀` squarefree. In every case other than
`D₀ = p` prime with `v_p(D) ≡ 1 (mod 4)`, `c(n)` is even, and `c(n) ≡ 2 (mod 4)` iff `D₀ = pq`
with `v_p(D) ≡ v_q(D) ≡ 1 (mod 4)` and either `p, q ≡ ±7, ±17 (mod 60)`, `(p/q) = +1`, or
`p, q ≢ ±7, ±17 (mod 60)`, `(p/q) = −1`; `c(n) ≡ 0 (mod 4)` in all other even cases.

Scope: the statement for one coefficient is `n25_kLaw246 c D` (encodings as described at
`n25_k_theorem246_2`: `n25_kOne`, `n25_kTwo`, `n25_kNP`, `n25_kCond`, the Jacobi symbol
`J(p | q)`), for the four sequences `c(ψ₀; n)` (`n ≥ 1`), `c(ψ₁; n)`, `c(f₀; 2m + 1)`,
`c(f₁; 2m)`. Proved here: v244 Theorem 263 from Lemma P330, v235 Lemmas P311 (a), P312, P313.
Hypotheses: `hP : n25_HypP330` (v244 Lemma P330) and `hH : n25_kHypH` (the class number
`H(D)` modulo `4`: Hurwitz–Dirichlet formula, genus theory, Rédei's theorem, none in Mathlib).

[formalises: v235 Theorem 246 (2, given Lemma P330 and H modulo 4)] -/
theorem n25_theorem246_2 (hP : n25_HypP330) (hH : n25_kHypH) :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw246 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw246 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n25_k_theorem246_2 hP n25_l_hypT hH

/-- **v235 Theorem 246**, given v244 Lemma P330 and `H(D)` modulo 4: for `D = 60n − 1`,
`c(n) = c(ψ₀; n)` (`n ≥ 1`; also `c(f₀; n)` for odd `n`), and for `D = 60n + 11`,
`c(n) = c(ψ₁; n)` (`n ≥ 0`; also `c(f₁; n)` for even `n`), with `D = D₀f²`, `D₀` squarefree:
(1) `c(n)` is odd iff `D₀ = p` is prime (necessarily `p ≡ 11, 59 (mod 60)`) and
`v_p(D) ≡ 1 (mod 4)`; (2) in every other case `c(n)` is even, with `c(n)` modulo `4` as in
`n25_theorem246_2`.

Scope: both parts for the four sequences `c(ψ₀; n)` (`n ≥ 1`), `c(ψ₁; n)`, `c(f₀; 2m + 1)`,
`c(f₁; 2m)`, as `n25_Law246 c D`. Part 1 is stated with `n25_kOne D`
(`∃ p f, p prime, D = pf², v_p(D) ≡ 1 (mod 4)`; the form with an explicit squarefree `D₀` is
`n25_theorem246_1`) and needs no hypothesis. Part 2 rests on the hypotheses
`hP : n25_HypP330` (v244 Lemma P330) and `hH : n25_kHypH` (`H(D)` modulo `4`:
Hurwitz–Dirichlet formula, genus theory, Rédei's theorem); see `n25_theorem246_2`.

[formalises: v235 Theorem 246 (given Lemma P330 and H modulo 4)] -/
theorem n25_theorem246 (hP : n25_HypP330) (hH : n25_kHypH) :
    (∀ n : ℕ, 1 ≤ n → n25_Law246 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_Law246 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_Law246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_Law246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) := by
  obtain ⟨a0, a1, af0, af1⟩ := n25_theorem246_2 hP hH
  obtain ⟨e0, e1⟩ := n25_i_T246_1_exists
  refine ⟨fun n hn ↦ ?_, fun n ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := e0 n hn _ (Or.inl rfl)
    exact ⟨h1, h2, a0 n hn⟩
  · obtain ⟨h1, h2⟩ := e1 n _ (Or.inl rfl)
    exact ⟨h1, h2, a1 n⟩
  · obtain ⟨h1, h2⟩ := e0 (2 * m + 1) (by omega) _ (Or.inr ⟨by omega, rfl⟩)
    exact ⟨h1, h2, af0 m⟩
  · obtain ⟨h1, h2⟩ := e1 (2 * m) _ (Or.inr ⟨by omega, rfl⟩)
    exact ⟨h1, h2, af1 m⟩

/-- **v235 Corollary 100**, given v244 Lemma P330 and `H(D)` modulo 4: with `D(n) = 60n − 1`
(for `ψ₀`, and `f₀` at odd `n`) or `60n + 11` (for `ψ₁`, and `f₁` at even `n`) and a prime
`p ≥ 7` with `p ∥ D(n)`: `c(n) ≡ 0 (mod 4)` if (a) `p ≡ ±7, ±17 (mod 60)` and
`(D(n)/p | p) = −1`; (b) `p ≡ 1, 13, 19, 23, 29, 31, 37, 41, 47, 49 (mod 60)` and
`(D(n)/p | p) = +1`; (c) `p ≡ 11, 59 (mod 60)`, `D(n)/p` not a square and `(D(n)/p | p) = +1`;
and (d) if `ω(D₀) ≥ 3` or `v_p(D(n)) ≡ 3 (mod 4)` for some prime `p`.

Scope: `n25_kLaw100 c D` for the four sequences, with the encodings of `n25_k_corollary100`
(`legendreSym p (D / p)`, `p ∥ D` as `p ∣ D ∧ ¬ p ^ 2 ∣ D`, `ω(D₀) = n25_kω D`; `p ≥ 7` is
implied by the residue classes). Theorem 246, which the text takes as given, is proved up to
the two hypotheses `hP : n25_HypP330` (v244 Lemma P330) and `hH : n25_kHypH` (`H(D)` modulo
`4`); the derivation from Theorem 246 alone is `n25_k_corollary100`.

[formalises: v235 Corollary 100 (given Lemma P330 and H modulo 4)] -/
theorem n25_corollary100 (hP : n25_HypP330) (hH : n25_kHypH) :
    (∀ n : ℕ, 1 ≤ n → n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n25_k_corollary100 (n25_theorem246_2 hP hH)

/-- **v244 Corollary 106**, given Lemma P330 and `H(D)` modulo 4: Theorem 246 and Corollary 100
of v235 hold without the numerical Observation M98; for each of `c(ψ₀; n)` (`n ≥ 1`),
`c(ψ₁; n)`, `c(f₀; n)` (`n` odd), `c(f₁; n)` (`n` even), with `D = 60n − 1`, resp. `60n + 11`:
(1) `c(n)` is odd iff `D₀ = p` is prime and `v_p(D) ≡ 1 (mod 4)`; (2) the law of Theorem 246
(2) modulo `4`; and Corollary 100.

Scope: items 1, 2 and Corollary 100 for the four sequences in the encodings of
`n25_theorem246` and `n25_corollary100` (`n25_kOne`, `n25_kLaw246`, `n25_kLaw100`). Observation
M98 is not used: v244 Theorem 263 replaces it, given `hP : n25_HypP330` (v244 Lemma P330, not
formalised); the class number input of the proof of Theorem 246 is `hH : n25_kHypH` (`H(D)`
modulo `4`: Hurwitz–Dirichlet formula, genus theory, Rédei's theorem), so "unconditionally"
means given these two. v235 Lemmas P311 (a), P312, P313 and v244 Lemmas P329, P331 are proved.

[formalises: v244 Corollary 106 (given Lemma P330 and H modulo 4)] -/
theorem n25_corollary106 (hP : n25_HypP330) (hH : n25_kHypH) :
    (∀ n : ℕ, 1 ≤ n → (Odd (n25_dcψ0 n) ↔ n25_kOne (60 * n - 1)) ∧
      n25_kLaw246 (n25_dcψ0 n) (60 * n - 1) ∧ n25_kLaw100 (n25_dcψ0 n) (60 * n - 1)) ∧
    (∀ n : ℕ, (Odd (n25_dcψ1 n) ↔ n25_kOne (60 * n + 11)) ∧
      n25_kLaw246 (n25_dcψ1 n) (60 * n + 11) ∧ n25_kLaw100 (n25_dcψ1 n) (60 * n + 11)) ∧
    (∀ m : ℕ, (Odd (coeff (2 * m + 1) n25_gf0) ↔ n25_kOne (60 * (2 * m + 1) - 1)) ∧
      n25_kLaw246 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1) ∧
      n25_kLaw100 (coeff (2 * m + 1) n25_gf0) (60 * (2 * m + 1) - 1)) ∧
    ∀ m : ℕ, (Odd (coeff (2 * m) n25_gf1) ↔ n25_kOne (60 * (2 * m) + 11)) ∧
      n25_kLaw246 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) ∧
      n25_kLaw100 (coeff (2 * m) n25_gf1) (60 * (2 * m) + 11) :=
  n25_k_corollary106 hP n25_l_hypT hH n25_odd_psi0 n25_odd_psi1

end MockTheta.N25
