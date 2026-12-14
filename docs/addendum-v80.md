# Mock theta search: addendum v80 (the test of F° against the integrals: all lattice points agree; what a test at general z would need)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 2 of `addendum-v79.md` §3: compare F° = ½(f_{Q^{1/2}} + f_{−Q^{1/2}}) with the other side defined by the integrals at other z. Result: at every lattice point z = −qᵏ that was tested (k = −3 … 4, two x) the two agree to the accuracy of the integrals, 10⁻²² relative where the values are not small. For z off the lattice the comparison is not a test of F°: there the integrals involve the other side of the dual function at an argument T ≠ 1, which has not been constructed, and any solution of the functional equation can be matched by a choice of two dual values. What can be tested there is stated in §2. Script and output are in `psi_star/v80/`.

**Independent check** (Claude Opus, 14 Dec 2026, `psi_star/v80/check_v80.py`, 24 digits; own integrals by quadrature and own q-Borel sums from `psi_star/v88/check_lib_v88.py`, Ψ_k, ν_k and α_n from their definitions as in my check of v82; nothing from `lattice_points.py`). **Observation L1** at x = 0.3 − 0.6i, −0.4 − 0.7i and k = −3 … 4: Ψ°_k (with G = the mean of the sums of the pair at −P in the directions −1 and −P) equals F°(−qᵏ) to ≤ 9.7·10⁻²⁵ relative, and F°(−qᵏ) equals −(−1)ᵏQ^{k(k+1)/2}Ψ̂_k/(2(−Q;Q)∞) with Ψ̂_k = Ψ_k − ½[m(1,Q,Q^{1/2}) + m(1,Q,−Q^{1/2})]ν_k to ≤ 8.8·10⁻²⁵; the moduli agree with the table. The proof added on 4 Dec 2026 and the argument of §2 were read; no gap.

**Stress test, round 9** (Claude Fable 5.2, 1 Dec 2026; report `docs/psi-star-stress-test-v9.md`, on the branch `stress-test-v9` when this was written): Observation L1 was tested with the tester's own integrals (its Theorem 37 code and direct quadrature), its own Borel sums and its own G, at 12 values of x and k = −6, …, 6 (item 1.12): it holds to 7·10⁻²⁰ at 22 digits and to 5·10⁻³² at 32 digits. This is the first independent check of this addendum. Since `addendum-v83.md` the statement is a consequence of Theorem 82.

Labels: **verified** (numerics), **derivation**.

Notation of v72, v75, v79. Im x < 0, q = e^{2πix}, Q = 1/q, P = e^{πi/x}; J, I, c_a = i·P₀·e^{−πia}; G = (G₁, G₂) = ½𝔱V₋ + ½WV₊ at the nome −P, the canonical solution of the pair; F°; Ψ̂_k; z = e^{2πia}, T = P⁻¹·e^{2πia/x} (the argument of the dual series in Theorem Z of v18, written with P = 1/p).

---

## 1. The lattice points

For a = ½ + kx, k ∈ ℤ: z = −qᵏ and T = 1. So the formula of Theorem Z, continued below the axis as in v72, uses the same two dual values G₁(−P), G₂(−P) for every k:

  Ψ°_k(x) = c_a·J(a/b) − c_a·I((a−1)/b)·G₁(−P) + c_a·P⁻¹·I(a/b)·G₂(−P),  a = ½ + kx.

Ψ°₀ = Ψ₁° and Ψ°₁ = Ψ₀° are the two functions of v72 (Theorem 67).

**Observation L1 (verified here; for all k and all x with Im x < 0 proved, given Theorem 82 of v83 and Theorem 75 of v77: see the proof below).** Ψ°_k = F°(−qᵏ) = −(−1)ᵏQ^{k(k+1)/2}·Ψ̂_k/(2(−Q;Q)∞) for k = −3, …, 4, at x = 0.3 − 0.6i and −0.4 − 0.7i.

*Proof (added 4 Dec 2026).* The statement holds for every k ∈ ℤ and every x with Im x < 0. *The first equality.* At a = ½ + kx one has T = 1, so Theorem 82 of v83 reads F°(−qᵏ) = c_a·[J(a/b) − I((a−1)/b)·U°(−1) + P⁻¹·I(a/b)·U°(−1/P²)] with U° = ½(g₋₁ + g_R), and (U°(−1), U°(−1/P²)) = G by Theorem 80 of v82 (ε(−1) + ε(R) = 0). The right side is Ψ°_k. The lattice points are not poles of F°, which lie on ±Q^{ℤ+1/2}. *The second equality* does not need the integrals: by Theorem 77 (b) of v79, f_μ(−Q^{−k}) = −(−1)ᵏQ^{k(k+1)/2}·[Ψ_k − m(1, Q, μ)·ν_k]/(2(−Q;Q)∞), and the mean over μ = ±Q^{1/2} has Ψ̂_k in the bracket by Theorem 75 (b) of v77. So L1 is proved, given Theorem 82 (given Theorems 64, 66, 67 of v73 as stated there, and fewer by the remark of 2 Dec 2026 in v83 §2 Remark 1) and Theorem 75 (given Theorems 66, 67 of v73). *A second proof* is the induction over k sketched after the table in §1: the relations of the integrals under a → a + x that it asks for are Lemma P49 (a) of v83, so Ψ°_k solves the recurrence (R) of v78, and the values at k = 0, 1 are Theorem 67 with Theorem 75 (a). These relations have three terms. (A proof attempt by another model, passed on by Mario Klingemann, was this induction with relations of two terms for c_a·J and c_a·I, which do not hold.)

| k | −3 | −2 | −1 | 0 | 1 | 2 | 3 | 4 |
|---|---|---|---|---|---|---|---|---|
| x = 0.3 − 0.6i: relative difference | 2·10⁻¹⁸ | 7·10⁻²⁰ | 4·10⁻²³ | 9·10⁻²³ | 9·10⁻²⁴ | 7·10⁻²³ | 1·10⁻²² | 2·10⁻²² |
| \|value\| | 1.0 | 0.98 | 0.51 | 0.056 | 0.011 | 2.7·10⁻⁴ | 6.1·10⁻⁶ | 1.4·10⁻⁷ |
| x = −0.4 − 0.7i: relative difference | 5·10⁻²⁰ | 4·10⁻²¹ | 6·10⁻²³ | 1·10⁻²² | 3·10⁻²³ | 2·10⁻²⁰ | 3·10⁻¹⁶ | 5·10⁻¹² |
| \|value\| | 1.0 | 0.98 | 0.51 | 0.030 | 0.0058 | 7.6·10⁻⁵ | 9.3·10⁻⁷ | 1.1·10⁻⁸ |

(The integrals are computed to 22 digits by the series of Theorem 37; the loss at the ends is cancellation in those series, and the absolute differences stay below 10⁻¹⁸. The values show the two expansions: → 1 for z → 0 and ≈ −1/(2z) for z → ∞.)

*Why this is expected (derivation).* Above the axis Ψ°_k = F(−qᵏ) for every k, and F satisfies the functional equation of Lemma P47. If the kernel integral c_aJ(a/b) and the row of state integrals (−c_aI((a−1)/b), c_aP⁻¹I(a/b)) satisfy the corresponding relations in a → a + x separately (the first with the term 1, the second without), these relations continue to Im x < 0, and Ψ°_k solves (R) of v78. A solution of (R) is fixed by two neighbouring values, and k = 0, 1 are Theorem 67 with Theorem 75. The relations for J and I are Lemma P49 (a) of v83; with them this argument is the second proof given above.

So on the whole lattice −q^ℤ the other side defined by the integrals is the mean of the two q-Borel sums.

---

## 2. General z

Let a be general, z = e^{2πia}. Theorem Z above the axis is F(z) = c_a·J(a/b) − c_a·I((a−1)/b)·𝒲(T) + c_a·P⁻¹·T·I(a/b)·𝒲(P⁻²T) with the dual series 𝒲 (in the notation of v18, with p = 1/P; the two arguments are neighbours on the dual lattice T·P^{2ℤ}). The steps a → a + x move z along z·q^ℤ and keep T. So on the lattice z·q^ℤ the integrals give, for every k,

  (other side at z·qᵏ) = α_k + β_k·w₀ + γ_k·w₁,

with known α_k, β_k, γ_k and two numbers w₀, w₁ that stand for the other side of the dual function at T and at its neighbour. If the relations of §1 hold, α solves (R) on that lattice and β, γ span the solutions of the homogeneous equation. Hence:

- **Any** solution of the functional equation on z·q^ℤ is of this form for exactly one pair (w₀, w₁). In particular F° is. Agreement cannot fail; a comparison at general z tests nothing about F° until w₀, w₁ are given independently.
- Read the other way, F° **defines** the other side of the dual function at general T: 𝒲°(T) = w₀(a). At T = 1 this is G₁(−P) by §1.

What a real test needs is an independent construction of 𝒲°(T) for T ≠ 1: the dual function is the member y = −q^{1/2} of the family (the pair u, v of v39), with its own functional equation in T, its own two divergent series on the other side, and its own q-Borel sums. The statement to test is then a duality: the integrals of Theorem Z carry the mean of the Borel sums on one side to a definite combination of Borel sums on the dual side, for all z and T at once, and at T = 1 that combination is the solution of slowest growth G of v67. This would also bear on the open question of v79, why the mean of the directions ±Q^{1/2} and not the direction −1: on the dual side the canonical choice is known by a growth condition. This construction is carried out numerically in v81: the q-Borel sums exist for the dual pair too (Theorem 78 there); its canonical solution G is the mean of the sums in the directions −1 and R; and the formula of Theorem Z holds below the axis for all z with F° on one side and that mean on the other (verified to 30 digits at general a), direction by direction at the three points of order two.

---

## 3. Open items

1. The dual construction of §2: the functional equation of U(z) = Σ zⁿr^{n(n+1)}(−r;r²)_n at 1/r, its lattice sums and their generating functions (v57–v67 treat T = 1 only), the q-Borel sums of its series at ∞, and the test of the duality at general z. Carried out numerically in v81 (Theorem 78 there; see §2).
2. The relations of J and I in a → a + x below the axis, written out (§1).
3. Unchanged: why the integrals give the mean (v79); Theorem 66 in the picture of the generating functions; the modular completion (v77); the Borel structure of v74; the bounded remainder at R → +1 (v71).
4. An independent check.

## Scripts

`psi_star/v80/lattice_points.py` (16 seconds), `run_log.txt` (complete output), `README.md`.
