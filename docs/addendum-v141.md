# Mock theta search: addendum v141 (k = 4: the collapse of the rule proved, part (d) of Observation M27; the sixteen coefficient series are the characters of the minimal model M(5,9), with determinant Q⁻¹: found numerically here, proved in v142)

Session of 5 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v140.md`, which with v137 to v139 (joint work with another model, ChatGPT) had left of Observation M27 only the convergence of the sums over s. This addendum was written here without the other model: the convergence (formal, in powers of Q), the coefficients as functions of s in one table, and a numerical identification of the coefficient series.

**Independent check** (Claude Opus, 5 Dec 2026, `psi_star/v141/check_v141.py`, own code written from v101, v136–v138 and this text; nothing from `coeffs.py` or the scripts of v136–v140; exact power series in Q with python-flint). End to end, without the coefficients a_m, b_m, g_m, G_n of Theorems 131–134: h_κ(ℓ) = Σ_s T_ℓ[s, κ] summed from the triple sum of the rule equals the right side of Theorem 136 (c), with K(i, 0), J(i, 0), U_i, V_i from their defining sums and the Λ_{ℓ,j} replaced by the characters of the table of Observation M28 (a), for ℓ = 1, …, 4, κ ≤ 20, below Q²⁹⁸; so Theorem 136 (c) and M28 (a) hold together against the rule. M28 (b), det Λ = Q⁻¹, below Q²⁹⁸; the two minors of Theorem 136 (d) mod Q; Theorem 136 (a): the exponent of every term of the rule is E ≥ 0 (n₂ ≤ 8, m ≤ 11, all j, ℓ). All agree. Control: N(4, 4) replaced by N(3, 4) in Λ_{2,4} fails.

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v141/check_further_v137_141.py`, exact):* Lemma P113 (b): the degrees of K(0, m), K(1, m) are at most 2m²/3 and those of K°(0, m), K°(1, m) at most (2/3)(m + ½)² for m ≤ 14, and the four order bounds hold for i ≤ 14; (a): Q^g·α and Q^g·β solved from the rule at i = 0, 1 for ℓ = 1, …, 4 and s ≤ 12 (52 cases, none singular) are Laurent polynomials, reproduce the rule at i = 2, 3, and have order at least s²/4 − s − 5 (smallest margin 4).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (exact power series to the stated order; no proof), **interpretation**.

Notation of `docs/blr-components-theorems-v1.md` §0.2 and of v136 to v140: k = 4, 1 ≤ ℓ ≤ 4, χ_i = [ℓ > i]; u_j ∈ ℚ[[Q]] the lattice values of k = 1; the rule R_{4,ℓ} and its terms as in v140; T_ℓ[s, κ], F, M as in Theorem 135; K, J, a_m, b_m, c_m, e_m (Theorem 131), K°, U_i, V_i, A_m, B_m, c°_m, e°_m (Theorem 132), g_m, h_m, g°_m, h°_m, G_n, H_n, G°_n, H°_n (Theorems 133, 134). ord is the order in Q of a Laurent series. New here: the four lattice sums

    𝔏₁ = Σ_{i≥0} Q^{i²−i}·K(i, 0)·u_{−2i}/(Q)_{2i},   𝔏₂ = Σ_{i≥0} Q^{i²−i}·J(i, 0)·u_{−2i}/(Q)_{2i},
    𝔏₃ = Σ_{i≥0} Q^{i²}·U_i·u_{−2i−1}/(Q)_{2i+1},   𝔏₄ = Σ_{i≥0} Q^{i²}·(V_i − (1 + Q)U_i)·u_{−2i−1}/(Q)_{2i+1},

and, for the minimal model M(5,9), N(ρ, σ) = Σ_{n∈ℤ} [Q^{n(45n+9ρ−5σ)} − Q^{(5n+ρ)(9n+σ)}], the numerator of its character χ_{ρ,σ} (1 ≤ ρ ≤ 4, 1 ≤ σ ≤ 8; N(ρ, σ) = N(5−ρ, 9−σ)): χ_{ρ,σ} is N(ρ, σ)/(Q)∞ times a power of Q.

In terms of the weights of v136: Q^{i²−i}K(i, 0)/(Q)_{2i} = w_i, Q^{i²−i}J(i, 0)/(Q)_{2i} = w_i − Q⁻¹(Q)₂·w′_i, Q^{i²}U_i/(Q)_{2i+1} = −(Q)₁·v_i, Q^{i²}V_i/(Q)_{2i+1} = −Q⁻²(Q)₃·v′_i.

---

## 0. Summary

1. **Theorem 136 (proved, given Theorems 131 to 135; §1, §2).** In ℚ((Q)): the terms of the rule for F₁(4, ℓ) form a summable family, and R_{4,ℓ} = Λ_{ℓ,1}·𝔏₁ + Λ_{ℓ,2}·𝔏₂ + Λ_{ℓ,3}·𝔏₃ + Λ_{ℓ,4}·𝔏₄ with sixteen coefficient series Λ_{ℓ,j} that are explicit single sums over s. This is part (d) of Observation M27, which is now proved in all its parts; and it is part (d) of Observation M26 for k = 4 (the coefficients of u_{−κ} span a space of dimension exactly 2 for each parity of κ).
2. **Observation M28 (verified here; proved in v142: (a) is Theorem 138 of v142; (b) is Theorem 139 of v142, proved, given the Macdonald identity of type C₄ from the literature; §3).** (a) (Q)∞·Λ_{ℓ,j} = ±Q^c·N(ρ_j, 2ℓ) with ρ_j = 1, 3, 2, 4 for j = 1, 2, 3, 4: the sixteen coefficient series are, up to sign and a power of Q, the sixteen characters of the minimal model M(5,9) at the nome Q. Verified below Q²⁸⁸. (b) det (Λ_{ℓ,j}) = Q⁻¹. Verified below Q²¹⁶.
3. **What it means (M28 (b) is Theorem 139 of v142).** The matrix is invertible, so every statement about the four series R_{4,ℓ}, in particular the conjecture (Observations M11, M15) for F₁(4, 1), …, F₁(4, 4), is equivalent to a statement about the four single sums 𝔏_j over the lattice values. This is the form (★₃) of k = 3, with four sums.
4. **A pattern (interpretation).** k = 2, 3, 4 have 4, 9, 16 coefficient series, and M(k+1, 2k+1) has k² characters; for k = 2 and 3 the proved theta formulas have the moduli 20 and 28, 14 that belong to M(3,5) and M(4,7), and the entries are these characters (proved in v145: Corollary 22, Theorem 142).
5. **Not done.** The same for F₃(4, ℓ) and the middle components; k = 5. (A proof of M28 is in v142. For F₃ and for every k the form of the terms is Observation M29 of v143, proved in v146.)

---

## 1. The statements

**Lemma P113 (proved, given Theorems 131 and 132).**

- (a) With (g, α, β) as in the table of Theorem 136 (b): ord(Q^g·α) and ord(Q^g·β) are at least s²/4 − s − 5.
- (b) The degrees in Q of K(0, m) and K(1, m) are at most 2m²/3, those of K°(0, m) and K°(1, m) at most (2/3)(m + ½)². Hence ord(Q^{i²−i}K(i, 0)), ord(Q^{i²−i}K(i, 1)) ≥ i²/3 − i and ord(Q^{i²}U_i), ord(Q^{i²}V_i) ≥ i²/3 − 2i/3 − 1/6.

**Theorem 136 (proved, given Theorems 131, 132, 133, 134, 135 and Lemma P113).** Let k = 4 and 1 ≤ ℓ ≤ 4.

- (a) *Summability.* The term of the rule with indices n₁, n₂, m, j is Q^E times an element of ℚ[[Q]], with

    E = (n₁² − n₁) + (n₂² − n₂) + (m²/2 − m) + (j − m)²/2 + j/2 + χ₁n₁ + χ₂n₂ + χ₃m ≥ 0.

  Only finitely many terms have E below a given bound. So the terms are a summable family in ℚ[[Q]], R_{4,ℓ} ∈ ℚ[[Q]], and R_{4,ℓ} = Σ_{s,κ} T_ℓ[s, κ]·u_{−κ} in any order of summation.
- (b) *The coefficients as functions of s.* For all s, i ≥ 0:

    T_ℓ[s, 2i] = (−1)ˢ·(Q^g/(Q)_s)·Q^{i²−i}·(α·K(i, 0) + β·J(i, 0))/(Q)_{2i}   (s ≡ χ mod 2),
    T_ℓ[s, 2i+1] = (−1)ˢ·(Q^g/(Q)_s)·Q^{i²}·(α·U_i + β·V_i)/(Q)_{2i+1}   (s ≡ χ + 1 mod 2),

  with

  | ℓ | s (even κ) | g | (α, β) | s (odd κ) | g | (α, β) |
  | --- | --- | --- | --- | --- | --- | --- |
  | 1 | 2m | m² | (a_m, b_m) | 2m + 1 | m² + m | (A_m, B_m) |
  | 2 | 2m + 1 | m² + m + 1 | (g_m, h_m) | 2m | m² | (g°_m, h°_m) |
  | 3 | 2n + 2 | n² + 2n + 3 | (G_n, H_n) | 2n + 1 | n² + n + 1 | (G°_n, H°_n) |
  | 4 | 2n + 3 | n² + 4n + 6 | (G_n, H_n) | 2n + 2 | n² + 3n + 3 | (G°_n, H°_n) |

  (m ≥ 0; n ≥ −1, and n ≥ 0 in the case ℓ = 3 with odd κ). g is the value of F at κ = 0, resp. at κ = 1.
- (c) *The collapse.* The four sums 𝔏_j converge in ℚ((Q)), and so do

    Λ_{ℓ,1} = Σ_s (−1)ˢQ^g·α/(Q)_s,  Λ_{ℓ,2} = Σ_s (−1)ˢQ^g·β/(Q)_s   (s over the column "even κ"),
    Λ_{ℓ,3} = Σ_s (−1)ˢQ^g·(α + (1 + Q)β)/(Q)_s,  Λ_{ℓ,4} = Σ_s (−1)ˢQ^g·β/(Q)_s   (s over the column "odd κ"),

  and R_{4,ℓ} = Λ_{ℓ,1}𝔏₁ + Λ_{ℓ,2}𝔏₂ + Λ_{ℓ,3}𝔏₃ + Λ_{ℓ,4}𝔏₄. Equivalently R_{4,ℓ} = Σ_κ h_κ(ℓ)u_{−κ} with h_{2i}(ℓ) = Q^{i²−i}(Λ_{ℓ,1}K(i, 0) + Λ_{ℓ,2}J(i, 0))/(Q)_{2i} and h_{2i+1}(ℓ) = Q^{i²}(Λ_{ℓ,3}U_i + Λ_{ℓ,4}(V_i − (1 + Q)U_i))/(Q)_{2i+1}.
- (d) *Dimension.* Λ_{1,1}Λ_{2,2} − Λ_{1,2}Λ_{2,1} = 1 + O(Q) and Λ_{1,3}Λ_{2,4} − Λ_{1,4}Λ_{2,3} = −1 + O(Q). So for each parity of κ the vectors (h_κ(ℓ))_κ, ℓ = 1, …, 4, span a space of dimension exactly 2 (with part (c) of Theorems 131, 132).

**Observation M28 (verified here; proved in v142: (a) is Theorem 138 of v142; (b) is Theorem 139 of v142, proved, given the Macdonald identity of type C₄ from the literature).**

- (a) *Characters.* (Q)∞·Λ_{ℓ,j} = ε·Q^c·N(ρ, 2ℓ) with

  | ℓ | j = 1 (ρ = 1) | j = 2 (ρ = 3) | j = 3 (ρ = 2) | j = 4 (ρ = 4) |
  | --- | --- | --- | --- | --- |
  | 1 | N(1, 2) | −Q·N(3, 2) | −N(2, 2) | −Q²·N(4, 2) |
  | 2 | −Q·N(1, 4) | N(3, 4) | N(2, 4) | N(4, 4) |
  | 3 | Q³·N(1, 6) | −N(3, 6) | −Q·N(2, 6) | −Q⁻¹·N(4, 6) |
  | 4 | −Q⁶·N(1, 8) | Q·N(3, 8) | Q³·N(2, 8) | Q⁻¹·N(4, 8) |

  The pairs (ρ, 2ℓ) with 1 ≤ ρ, ℓ ≤ 4 represent each of the sixteen characters of M(5,9) once. Verified as power series below Q²⁸⁸.
- (b) *Determinant.* det (Λ_{ℓ,j})_{ℓ,j=1..4} = Q⁻¹. Verified below Q²¹⁶. Equivalently, the determinant of the 4 × 4 matrix of the numerators in the table is Q⁻¹·(Q)∞⁴.

## 2. Proofs

**Lemma P113 (a).** a_m, b_m, c_m, e_m and A_m, B_m, c°_m, e°_m are in ℤ[Q] (Theorems 131 (b), 132 (b)). So g_m, h_m, g°_m, h°_m ∈ Q^{−m−2}ℤ[Q], G_n, H_n ∈ Q^{−2n−7}ℤ[Q] and G°_n, H°_n ∈ Q^{−2n−6}ℤ[Q]. With the exponents g of the table the orders are at least m² and m² + m (ℓ = 1), m² − 1 and m² − m − 2 (ℓ = 2), n² − 4 and n² − n − 5 (ℓ = 3), n² + 2n − 1 and n² + n − 3 (ℓ = 4); written in s each is at least s²/4 − s − 5.

**(b).** The term (a, d) of K(0, m) = Σ Q^{2(a²−ad+d²)}[d; 2a][m+a; 2d] has degree 2(a²−ad+d²) + 2a(d − 2a) + 2d(m + a − 2d) = 2dm − 2(a² − ad + d²) ≤ 2dm − 3d²/2 ≤ 2m²/3 (a² − ad ≥ −d²/4). For K(1, m) the factor Q^{−2d} and the second binomial [m+a+1; 2d] give the same degree. For K°(0, m) and K°(1, m) the degree is 2dm + d − 2(a² − ad + d²) ≤ 2d(m + ½) − 3d²/2 ≤ (2/3)(m + ½)². By the reflections (Theorems 131 (d), 132 (d)) the lowest exponents of K(i, 0), K(i, 1), U_i, V_i are minus these degrees at m = i. ∎

**Theorem 136 (a).** By v140 §2, e₀ = n₁² + n₂² − n₁ − n₂ + χ₁n₁ + χ₂n₂ + m² + m(χ₃ − 1), and m² − m + j(j−1)/2 + (1 − m)j = m²/2 − m + (j − m)²/2 + j/2. The other factors of a term, [·; ·]·[·; ·]·[c; j]/(Q)_c·u_{j−c}, are in ℚ[[Q]]. E is an integer and m²/2 − m ≥ −½, so E ≥ 0; E → ∞ when max(n₁, n₂, m, j) → ∞. A summable family may be summed in any grouping; T_ℓ[s, κ]·u_{−κ} is the finite group with j = s, c − j = κ.

**(b).** By Theorem 135 and Theorems 131 (b), 132 (b), 133 (b), 134 (b), with K(i, m) = P^{(0,0)}_{i+m,2i}, K°(i, m) = P^{(0,0)}_{i+m+1,2i+1}; the powers of Q are collected as in the proof of Corollary 17: F − (i² − i) − (χ₁ + χ₂)i for κ = 2i, and F − i² − (χ₁ + χ₂)i for κ = 2i + 1, do not depend on i, and at i = 0 they are the values g of the table (M = (s − χ)/2: M² + M(χ₁ + χ₂ + 2χ₃) + χ + χ₁χ₂ + χ₁χ₃ + χ₂χ₃; M = (s + 1 − χ)/2: the same with −M − χ added). The script checks all rows of the table against the sums (group 1).

**(c).** By Lemma P113 (b) and u_j ∈ ℚ[[Q]] the 𝔏_j converge; by Lemma P113 (a) and 1/(Q)_s ∈ ℤ[[Q]] the Λ_{ℓ,j} converge. By (a), R_{4,ℓ} = Σ_{s,i} T_ℓ[s, 2i]u_{−2i} + Σ_{s,i} T_ℓ[s, 2i+1]u_{−2i−1}. By (b) each T is a sum of two products (a factor in s)·(a factor in i); the orders of the factors tend to infinity, so each family of products is summable and its sum is the product of the two sums. For odd κ write αU_i + βV_i = (α + (1 + Q)β)U_i + β(V_i − (1 + Q)U_i).

**(d).** The two minors are computed exactly mod Q (group 3 of the script; only finitely many s contribute to a given power of Q, by Lemma P113 (a)). ∎

## 3. Numerics

`psi_star/v141/coeffs.py`. Groups 1, 2 exact (Laurent polynomials in Q); group 3 power series with python-flint, exact to the stated orders (the sums over s are cut where Lemma P113 (a) puts the terms above the precision).

| Group | What | Range |
| --- | --- | --- |
| 1 | Theorem 136 (b): Q^F·P^{(ℓ)}_{M,κ} against the table | ℓ = 1, …, 4, s ≤ 13, i ≤ 8 (504 cases) |
| 2 | Lemma P113: the orders of the coefficients; the degrees; the orders of the weights | s ≤ 48; m, i ≤ 14 |
| 3 | Observation M28 (a): sixteen series; (b): the determinant; Theorem 136 (d): the two minors | below Q²⁸⁸; below Q²¹⁶; mod Q |

Λ_{1,1} = Σ_m Q^{m²}C_m/(Q)_{2m} = 1 + Q + Q² + 2Q³ + 3Q⁴ + 4Q⁵ + 6Q⁶ + 8Q⁷ + 11Q⁸ + …, and (Q)∞Λ_{1,1} = 1 − Q² − Q²⁸ + Q⁴⁴ + Q⁴⁶ − Q⁶⁶ − Q¹⁴⁴ + … = N(1, 2).

How M28 was found: in the basis K(i, 0), K(i, 1) and U_i, V_i the sixteen series times (Q)∞ have coefficients 0, ±1 with half of them twice as dense as the others; the combinations above make all sixteen sparse (the factor 1 + Q was found by a search over small Laurent polynomials), and the exponents fit (N² − 1)/180 with N ≡ ±1 mod 9, ±1 mod 5, the pattern of M(5,9).

## 4. Remarks

1. **The basis.** The table is clean in the basis K(i, 0), J(i, 0) for even κ and U_i, V_i − (1 + Q)U_i for odd κ; here V₀ − (1 + Q)U₀ = 0 and J(0, 0) = 0, so the second basis sequence starts at i = 1 in both cases. In the basis w, w′, v, v′ of v136 the determinant is −Q⁻⁴(Q)₁(Q)₂(Q)₃ (by M28 (b), which is Theorem 139 of v142).
2. **Fermionic forms (interpretation).** Λ_{1,1} = Σ_{m,a,d} Q^{m²+2(a²−ad+d²)}·[d; 2a]·[m+a; 2d]/(Q)_{2m}; M28 (a) says that this triple sum is N(1, 2)/(Q)∞, and similarly for the other fifteen. These are identities of the kind known for characters of minimal models as sums with q-binomials; they are proved in v142 (Theorems 137, 138): the double sums are finitized characters of M(4,5), and the sum over m is one step of Bailey's lemma.
3. **The pattern in k (interpretation).** For k = 3 the matrix 𝐙 of v125 has determinant −1 (Theorem 126) and entries with theta numerators of modulus 28 in Q^{1/2} and products of modulus 14; for k = 2 the 2 × 2 matrix of Rogers' series has determinant 1. M(3,5), M(4,7), M(5,9) have 4, 9, 16 characters. The entries for k = 2, 3 are the characters of M(3,5), M(4,7) (Corollary 22 and Theorem 142 of v145). For k = 3 the homogeneous parts (the pairings with a_κ, b_κ) are characters of M(5,9) at the nome Q^{1/2} (Theorem 130); here M(5,9) appears at the nome Q in the coefficient series. These are two different families, M(k+1, 2k+1) for the coefficient series and M(5, 2k+3) for the homogeneous parts of k = 2, 3, which meet at (5, 9); nothing found connects them (v145 §4).
4. **What is not understood** is unchanged: the single sums 𝔏_j over the lattice values, that is the remainder; see v125 §4.

## 5. Open

1. (A proof of Observation M28 (a) and (b): done in v142, Theorems 138 and 139.)
2. The homogeneous parts for k = 4: the sums 𝔏_j with a_κ, b_κ in place of u_{−κ} (for k = 2 they are characters of M(5,7); for k = 3 a product times characters of M(5,9) at the nome Q^{1/2}). For k = 4 they are not theta series over (Q)∞; their coefficients are small only over (Q)∞² (Observation M31 of v145). No closed form.
3. F₃(4, ℓ) and the middle components; k = 5 (the terms by the change of variables of v140). By Observation M29 of v143, proved in v146 (Theorem 143), the terms for F₃ and for every k are bilinear in finitized characters of M(k, k+1); the rank for k = 5 is 3 + 2 (Corollary 23 of v146).

## Scripts

`psi_star/v141/coeffs.py` (the three groups of §3), `run_log.txt`, `README.md`.
