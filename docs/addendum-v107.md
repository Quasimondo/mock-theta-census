# Mock theta search: addendum v107 (Schur's polynomial identities and Rogers' four identities proved in the notes, by Pascal's rule; Theorems 112 and 115 to 117 no longer rest on identities quoted from memory)

Session of 3 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). v104 to v106 used two groups of classical identities quoted from memory: Schur's two polynomial identities (v104 §3) and Rogers' four identities for the series z₀₀, z₀₁, z₁₀, z₁₁ (v104 §4). Both are proved here by elementary means: the two sides of Schur's identities satisfy the same recurrence, and Rogers' identities follow from one finite identity of the same kind with 3 in place of 5. Every step is two applications of Pascal's rule for Gaussian binomial coefficients and a comparison of exponents; all steps are also checked by machine as exact polynomial identities. The only summation used is Cauchy's (Durfee rectangles), with its one-line proof.

**Independent check** (Claude Opus, 3 Dec 2026, `psi_star/v107/check_v107.py`, own code from the text; nothing from the scripts of v107; exact integer polynomials and series). Lemma P87 (a) for N ≤ 80; (R00), (R01), (R10), (R11) for j ≤ 40; Theorem 118, (Q)∞z_ab = T_a for all four, with z summed as q-series, exactly to Q⁴⁰⁰⁰; Lemma P88, D_κ and e_κ from the recurrence against the two Gaussian-binomial sums, κ ≤ 60. Controls (a wrong exponent, a wrong T_a, 5n − 1 for 5n + 1) fail. The derivations by Pascal's rules were read, not checked line by line; Cauchy's summation is classical.

Labels: **proved**, **proved, given …**, **classical**.

Notation. [L; m] is the Gaussian binomial coefficient in Q, zero unless 0 ≤ m ≤ L. ⌊·⌋ is the floor. z₀₀ = Σ_j Q^{j²}/(Q)_{2j}, z₀₁ = Σ_j Q^{j²+j}/(Q)_{2j+1}, z₁₀ = Σ_j Q^{j²+j}/(Q)_{2j}, z₁₁ = Σ_j Q^{j²+2j}/(Q)_{2j+1}; T_a = Σ_n (Q^{15n²+(5−3a)n} − Q^{15n²+(5+3a)n+a}) (v106 §1). Sums over n, m, λ run over all integers; they are finite.

---

## 0. Summary

1. **Lemma P87 (proved).** (a) For N ≥ 0: Σ_λ (−1)^λ Q^{λ(3λ+1)/2}·[N; ⌊(N − 3λ)/2⌋] = 1. (b) Four consequences (R00), (R01), (R10), (R11) of §1.
2. **Theorem 118 (proved, given Cauchy's summation).** Rogers' identities as theta series: (Q)∞z₀₀ = T₂, (Q)∞z₀₁ = T₃, (Q)∞z₁₀ = T₁, (Q)∞z₁₁ = T₄.
3. **Lemma P88 (proved).** Schur's polynomial identities in the form used in v104 and v105: with y_{κ+2} = y_{κ+1} + Q^κ y_κ, e₀ = 1, e₁ = 0, D₀ = 0, D₁ = 1, for κ ≥ 1:

     D_κ = Σ_n (−1)ⁿ Q^{n(5n+1)/2}·[κ−1; ⌊(κ−1−5n)/2⌋],   e_κ = Σ_n (−1)ⁿ Q^{n(5n−3)/2}·[κ−1; ⌊(κ−1−5n)/2⌋ + 1].

4. **Consequences (§4).** Lemma P82 and Theorem 112 of v104, Lemma P84 and Theorem 115 of v105 are now proved given Cauchy's summation only; Corollary 8 of v104 likewise. Theorems 116 and 117 of v106 (Observation M14 and its analogue for α = 3) rest on: these, the theorem on theta series of cosets (v106 §2, source check), Serre's valence formula with Lemma P86, and the exact computation. The quintuple product identity is no longer needed for them.

---

## 1. Pascal's rules and Lemma P87

**Pascal's rules (classical).** For L ≥ 1 and every integer c:

  (P1) [L; c] = [L−1; c] + Q^{L−c}[L−1; c−1],   (P2) [L; c] = [L−1; c−1] + Q^c[L−1; c].

Consequence: (P3) [L; m] − [L; m−1] = Q^m[L−1; m] − Q^{L−m+1}[L−1; m−2].

**Cauchy's summation (classical).** For N ≥ 0: Σ_{n≥0} Q^{n(n+N)}/((Q)ₙ(Q)_{n+N}) = 1/(Q)∞. (Every partition contains a largest rectangle with n rows and n + N columns; to its right is a partition with at most n parts, below it one with parts at most n + N.) With i = n + ρ resp. the same for ρ and −ρ−1 this gives, for every integer ρ,

  (C0) Σ_i Q^{i²}[2i; i−ρ]/(Q)_{2i} = Q^{ρ²}/(Q)∞,   (C1) Σ_i Q^{i²+i}[2i+1; i−ρ]/(Q)_{2i+1} = Q^{ρ²+ρ}/(Q)∞,

since [2i; i−ρ]/(Q)_{2i} = 1/((Q)_{i−ρ}(Q)_{i+ρ}) and [2i+1; i−ρ]/(Q)_{2i+1} = 1/((Q)_{i−ρ}(Q)_{i+ρ+1}).

**Lemma P87 (proved).**

(a) P(N) := Σ_λ (−1)^λ Q^{λ(3λ+1)/2}[N; ⌊(N−3λ)/2⌋] = 1 for N ≥ 0.

(b) For j ≥ 0:

- (R00) 1 = Σ_n (Q^{6n²−n}[2j; j−3n] − Q^{6n²+5n+1}[2j; j−3n−1]),
- (R01) 1 = Σ_n (Q^{6n²−n}[2j+1; j−3n+1] − Q^{6n²+5n+1}[2j+1; j−3n−1]),
- (R10) Q^j = Σ_n Q^{6n²+2n}([2j; j−3n] − [2j; j−3n−1]),
- (R11) Q^j = Σ_n (Q^{6n²−4n}[2j+1; j−3n+1] − Q^{6n²+8n+2}[2j+1; j−3n−1]).

*Proof.* (a) P(0) = 1 (only λ = 0 contributes). P(N+1) = P(N): write λ = 2m or 2m + 1; the exponents are 6m² + m and 6m² + 7m + 2.

N = 2j. For λ = 2m the lower indices are j − 3m for both N + 1 and N, and by (P1) [2j+1; j−3m] − [2j; j−3m] = Q^{j+3m+1}[2j; j−3m−1]. For λ = 2m + 1 they are j − 3m − 1 and j − 3m − 2, and by (P2) [2j+1; j−3m−1] − [2j; j−3m−2] = Q^{j−3m−1}[2j; j−3m−1]. The two contributions to P(N+1) − P(N) are +Q^{6m²+4m+1+j}[2j; j−3m−1] and −Q^{6m²+4m+1+j}[2j; j−3m−1].

N = 2j + 1. For λ = 2m the lower indices are j + 1 − 3m and j − 3m, and by (P2) [2j+2; j+1−3m] − [2j+1; j−3m] = Q^{j+1−3m}[2j+1; j+1−3m]. For λ = 2m + 1 they are j − 3m − 1 for both, and by (P1) [2j+2; j−3m−1] − [2j+1; j−3m−1] = Q^{j+3m+3}[2j+1; j−3m−2]. The contributions are +Q^{6m²−2m+1+j}[2j+1; j+1−3m] and −Q^{6m²+10m+5+j}[2j+1; j−3m−2]; the second at m − 1 is −Q^{6m²−2m+1+j}[2j+1; j+1−3m].

(b) (R00) is P(2j) = 1 with n = −m in the terms λ = 2m and n = −m − 1 in the terms λ = 2m + 1 (using [L; c] = [L; L−c]); (R01) is P(2j+1) = 1 in the same way. (R10): for j = 0 both sides are 1. For j ≥ 1, by (P3) with L = 2j, m = j − 3n the right side is Q^j·Σ_n (Q^{6n²−n}[2j−1; j−3n] − Q^{6n²+5n+1}[2j−1; j−3n−2]), which is Q^j times the right side of (R01) for j − 1. (R11): after n ↦ n + 1 in the first terms the right side is −Σ_n Q^{6n²+8n+2}([2j+1; j−3n−1] − [2j+1; j−3n−2]), and by (P3) with L = 2j + 1, m = j − 3n − 1 this is −Q^j·Σ_n (Q^{6n²+5n+1}[2j; j−3n−1] − Q^{6n²+11n+5}[2j; j−3n−3]); with n ↦ n − 1 in the second terms this is Q^j times the right side of (R00). ∎

---

## 2. Theorem 118: Rogers' identities

**Theorem 118 (proved, given Cauchy's summation).** (Q)∞z₀₀ = T₂, (Q)∞z₀₁ = T₃, (Q)∞z₁₀ = T₁, (Q)∞z₁₁ = T₄.

*Proof.* Insert Lemma P87 (b) into the series and sum over j by (C0), (C1).

- z₀₀ = Σ_j Q^{j²}·1/(Q)_{2j} with (R00) and (C0) (ρ = 3n, 3n + 1): (Q)∞z₀₀ = Σ_n (Q^{6n²−n+9n²} − Q^{6n²+5n+1+(3n+1)²}) = Σ_n (Q^{15n²−n} − Q^{15n²+11n+2}) = T₂.
- z₁₀ = Σ_j Q^{j²}·Q^j/(Q)_{2j} with (R10) and (C0): (Q)∞z₁₀ = Σ_n (Q^{15n²+2n} − Q^{15n²+8n+1}) = T₁.
- z₀₁ = Σ_j Q^{j²+j}·1/(Q)_{2j+1} with (R01) and (C1) (ρ = 3n − 1, 3n + 1; ρ² + ρ = 9n² − 3n, 9n² + 9n + 2): (Q)∞z₀₁ = Σ_n (Q^{15n²−4n} − Q^{15n²+14n+3}) = T₃.
- z₁₁ = Σ_j Q^{j²+j}·Q^j/(Q)_{2j+1} with (R11) and (C1): (Q)∞z₁₁ = Σ_n (Q^{15n²−7n} − Q^{15n²+17n+4}) = T₄.

The interchange of the two sums is justified by absolute convergence for |Q| < 1 (all terms are power series with non-negative coefficients up to sign, and the exponents grow quadratically in n). ∎

With the quintuple product identity (v106 §2, from Carlitz and Subbarao) T_a is the product (Q^a, Q^{10−a}, Q^{10}; Q^{10})∞(Q^{10−2a}, Q^{10+2a}; Q^{20})∞, the usual form of Rogers' identities; this is not needed below.

---

## 3. Lemma P88: Schur's polynomial identities

**Lemma P88 (proved).** The two identities of §0 item 3.

*Proof.* For s = 0, 1 and L ≥ 0 let X_s(L) = Σ_n (−1)ⁿ Q^{c_s(n)}[L; ⌊(L−5n)/2⌋ + s], c_s(n) = n(5n+1)/2 − 2sn. The claim is D_κ = X₀(κ−1), e_κ = X₁(κ−1). Initial values: X₀(0) = X₀(1) = 1 = D₁ = D₂ and X₁(0) = 0 = e₁, X₁(1) = 1 = e₂ (only n = 0 contributes). It remains to show X_s(L+1) = X_s(L) + Q^L·X_s(L−1) for L ≥ 1. Write n = 2m or 2m + 1; c_s(2m) = 10m² + m − 4sm, c_s(2m+1) = 10m² + 11m + 3 − 4sm − 2s.

Case A, L = 2j (j ≥ 1). Lower indices for the tops (2j+1, 2j, 2j−1): n = 2m: (a, a, a − 1) with a = j − 5m + s; n = 2m + 1: (b + 1, b, b) with b = j − 5m − 3 + s.

- n = 2m: by (P1), then (P2): [2j+1; a] − [2j; a] − Q^{2j}[2j−1; a−1] = Q^{2j+1−a}[2j; a−1] − Q^{2j}[2j−1; a−1] = Q^{2j+1−a}[2j−1; a−2].
- n = 2m + 1: by (P2), then (P1): [2j+1; b+1] − [2j; b] − Q^{2j}[2j−1; b] = Q^{b+1}[2j; b+1] − Q^{2j}[2j−1; b] = Q^{b+1}[2j−1; b+1].

Since a − 2 = b + 1 = j − 5m − 2 + s and c_s(2m) + 2j + 1 − a = c_s(2m+1) + b + 1 = 10m² + 6m + 1 − 4sm − s + j, the two contributions cancel for every m.

Case B, L = 2j + 1 (j ≥ 0). Lower indices for the tops (2j+2, 2j+1, 2j): n = 2m: (a + 1, a, a) with a = j − 5m + s; n = 2m + 1: (b, b, b − 1) with b = j − 5m − 2 + s.

- n = 2m: by (P2), then (P1): [2j+2; a+1] − [2j+1; a] − Q^{2j+1}[2j; a] = Q^{a+1}[2j+1; a+1] − Q^{2j+1}[2j; a] = Q^{a+1}[2j; a+1].
- n = 2m + 1: by (P1), then (P2): [2j+2; b] − [2j+1; b] − Q^{2j+1}[2j; b−1] = Q^{2j+2−b}[2j+1; b−1] − Q^{2j+1}[2j; b−1] = Q^{2j+2−b}[2j; b−2].

The second at m − 1 has the lower index j − 5m + 1 + s = a + 1 and the exponent c_s(2m−1) + j + 5m − 1 − s = 10m² − 4m + 1 − 4sm + s + j = c_s(2m) + a + 1. So the contribution of n = 2m − 1 cancels that of n = 2m. ∎

---

## 4. What now rests on what

| statement | before | now |
|---|---|---|
| Lemma P82, Theorem 112 (v104); Lemma P84, Theorem 115 (v105) | given Schur's identities | proved, given Cauchy's summation (Lemma P88) |
| Corollary 8 (v104) | given Schur's and Rogers' identities | proved, given Cauchy's summation (Lemma P88, Theorem 118) |
| Theorems 116, 117 (v106) | given these, the quintuple product, the theorem on theta series of cosets, the valence formula, a computation | given the theorem on theta series of cosets (source check in v106), Serre's valence formula (Lemma P86), the computation; Rogers' series enter as (Q)∞z = T_a by Theorem 118 |

The chain for Observation M14: Theorem 111 (the collapse) → Theorem 112 (characters, by Lemma P88) → Theorem 118 → the twelve identities between theta series → the theorem on theta series of cosets and the valence bound → the computation to Q¹⁸⁵⁰⁰.

---

## 5. Numerics

`psi_star/v107/finite.py` (exact polynomials, python-flint; the Gaussian binomials from the product formula, not from Pascal's rule).

| part | statement | result |
|---|---|---|
| 1 | P(N) = 1, N ≤ 80; the four differences in the proof of Lemma P87 (a) and the two equalities of exponents, j ≤ 14, all m | hold |
| 2 | (R00), (R01), (R10), (R11), j ≤ 40 | hold |
| 3 | D_κ, e_κ from the recurrence against the sums, κ ≤ 80; the four differences of cases A, B for s = 0, 1 and the equalities of indices and exponents, j ≤ 14, all m | hold |
| 4 | (Q)∞z = T_a for the four series; Cauchy's summation for N ≤ 12 | equal to Q³⁰⁰⁰ |

---

## 6. Open

1. An independent check.
2. Not read against sources: the original papers of Schur (1917) and Rogers (1917); nothing in these notes depends on them any more.

---

## 7. Scripts

`psi_star/v107/finite.py`, `run_log.txt` (complete output at the defaults), `README.md`.
