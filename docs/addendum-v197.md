# Mock theta search: addendum v197 (the lattice values of k = 1 at j ≥ 0 are series with Rogers–Szegő polynomials; given Theorem 103, P₁ = −½·Σ Q^{n+1}(Q)_n·G_n and P₃ = ½ − ½·Σ Q^{n+1}(Q)_n·G_{n+1} with the Galois numbers G_n = Σ_k [n; k]; what Lemma P208 does not do for k ≥ 2)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v196.md`. Task: v196 §7 item 4, Lemma P208 for the lattice values of k = 1 and for the sums of the rule for k ≥ 2.

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v197/check_v197.py`, own code from the text; nothing from `lattice1.py`; exact series below Q²²⁰; 21 seconds). The proofs of Theorem 207 (the split of the window at a = N, Lemma P208 (ii) of v196 on the first part, Euler on the second) and Corollary 58 read; no gap. Numerically: Theorem 207 for 0 ≤ j ≤ 6 against the definition of A′_j; h_n(xQ) + x·h_n(x) = h_{n+1}(x) symbolically for n ≤ 12; Corollary 58 (a): A′₀ = 𝔖₀, A′₋₁ = 𝔖₁ − 1, and every A′_j for −7 ≤ j ≤ 6 obtained from 𝔖₀, 𝔖₁ by the three-term relation equals the definition; (b) against the cone sums P₁, P₃; Remark 1; and the two quadratic forms of the derivation in §2 (64(a² + 4ab + b²), and c² = 52 for the symmetric case). All agree. Corollary 58 (c) is a consequence of (a) and Corollary 27 of v151 (checked there) and was only read.

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Theorem 207 and Corollary 58. Independently verified Theorem 207 for `0 ≤ j ≤ 10` (with Rogers–Szegő polynomials built directly from the `q`-Pascal recurrence) and Corollary 58 (a)–(c) identically below `Q^{240}`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **derivation**.

Notation of v195, v196. A′_j = Σ_{N≥0} (Q^{N+1})∞·Ω′(N + j), Ω′(K) = Σ_{a=1}^{K} Q^{a(K+1−a)} (oriented), u_j = Ĝ(−Q^j) = ½Q^{−j}A′_j (Lemma P207 (iv) of v195). h_n(x) = Σ_{k=0}^{n} [n; k]x^k; G_n = h_n(1). P₁, P₃ the cone sums of v85, v93. New here: 𝔖₀ = Σ_{n≥0} Q^{n+1}(Q)_n·G_n and 𝔖₁ = Σ_{n≥0} Q^{n+1}(Q)_n·G_{n+1}.

---

## 0. Summary

1. **Theorem 207 (proved; §1).** For every j ≥ 0:

       u_j = ½·Σ_{n≥0} Q^{n+1}·(Q)_n·h_n(Q^j) + ½·Σ_{i=1}^{j} Q^{(i−1)(j−i)}·(Q)_{j−i}.

2. **Corollary 58 (§1).** (a) (**proved**) A′₀ = 𝔖₀ and A′₋₁ = 𝔖₁ − 1; so every lattice value u_j, j ∈ ℤ, is 𝔞_j𝔖₀ + 𝔟_j𝔖₁ + 𝔠_j with Laurent polynomials 𝔞_j, 𝔟_j, 𝔠_j in Q given by the three-term relation. (b) (**proved, given Theorem 103 of v96**) P₁ = −½·𝔖₀ and P₃ = ½ − ½·𝔖₁. (c) (**proved, given Theorem 103 and Corollary 27 of v151**) every negative cone sum 𝒩⁻_{(2k+1,β)}, 𝒩⁻_{(3,β)}, 𝒩⁻_{(1,β)} of the first family is 𝔞𝔖₀ + 𝔟𝔖₁ + 𝔠 with multiple sums of Gaussian binomials 𝔞, 𝔟, 𝔠.
3. **What does not work (§2).** For j < 0 the series of Theorem 207 diverges (h_n(Q^j) has order jn), and so does the sum of the rule for k ≥ 2 with one common window; the lattice values at j < 0 are reached through the three-term relation only. For the second family a folding of the cone sums as in Lemma P130 of v149 exists with the kernel Q^{2ab} and not with Q^{ab} (derivation). The folding that occurs on the way to Observation M78 of v196 is a different one, with the kernel Q^{ab+b(b+1)/2}, not symmetric in a and b: Lemma P211 of v198.

For the question of Bringmann, Lovejoy and Rolen (q-hypergeometric forms of the negative coefficients, related to the positive side as σ\* to σ): for k = ℓ = 1 the two negative halves are, given Theorem 103,

    σ\*(Q) = −2·Σ Q^{n+1}(Q)_n·(−Q)_n   (classical),      P₁ = −½·Σ Q^{n+1}(Q)_n·G_n,      P₃ = ½ − ½·Σ Q^{n+1}(Q)_n·G_{n+1},

and (−Q)_n = Σ_k Q^{k(k+1)/2}[n; k], G_n = Σ_k [n; k].

---

## 1. The lattice at j ≥ 0

**Theorem 207 (proved).** The formula of §0, equivalently A′_j = Q^j·Σ_{n≥0} Q^{n+1}(Q)_n h_n(Q^j) + Σ_{i=1}^{j} Q^{i(j+1−i)}(Q)_{j−i} for j ≥ 0.

*Proof.* A′_j = Σ_{N≥0} (Q^{N+1})∞·Σ_{a=1}^{N+j} Q^{a(N+j+1−a)} and a(N + j + 1 − a) = aN + ja − a(a − 1). Split the window into a ≤ N and a = N + i with 1 ≤ i ≤ j. For a ≤ N (so N ≥ 1) Lemma P208 (ii) of v196 applies with c_a = Q^{ja−a(a−1)} (the terms have order at least N + j): c_{k+1}Q^{k(k+1)} = Q^{j(k+1)}, which gives Q^j·Σ_n Q^{n+1}(Q)_n·Σ_k Q^{jk}[n; k]. For a = N + i the exponent is (N + i)(j + 1 − i), and by Euler Σ_{N≥0} (Q^{N+1})∞·Q^{N(j+1−i)} = (Q)∞/(Q^{j+1−i})∞ = (Q)_{j−i}. ∎

**Corollary 58.** (a), (b), (c) of §0.

*Proof.* (a) A′₀ is Theorem 207 at j = 0 (Theorem 206 (b) of v196 at x = 1). At j = 1: A′₁ = Q·Σ Q^{n+1}(Q)_n h_n(Q) + Q. The three-term relation at j = 0 (Lemma P207 (ii) of v195) is A′₁ = Q(A′₋₁ − A′₀ + 2), so A′₋₁ = Σ Q^{n+1}(Q)_n(h_n(1) + h_n(Q)) − 1, and h_n(x Q) + x·h_n(x) = h_{n+1}(x) (from [n + 1; k] = Q^k[n; k] + [n; k − 1]). The relation then gives every A′_j from A′₀ and A′₋₁. (b) Theorem 103: P₁ = −A′₀/2, P₃ = −A′₋₁/2. (c) Corollary 27 of v151 writes the three cone sums as the rule sums of v101, which are finite combinations of the u_j with coefficients that are multiple sums of Gaussian binomials; (a). ∎

*Remarks.* 1. G_{n+1} = 2G_n − (1 − Qⁿ)G_{n−1}; so 𝔖₁ − 2𝔖₀ = −Σ Q^{n+1}(Q)_n(1 − Qⁿ)G_{n−1}.

2. The three functions have one shape, Σ Q^{n+1}(Q)_n·π_n with π_n = Σ_k Q^{θk(k+1)/2}[n; k]: θ = 1 for σ\*, θ = 0 for P₁, and the shift n → n + 1 for P₃. In Lemma P208 the polynomial π_n comes from the window exponent mN − (2 − θ)·m(m − 1)/2: m(2N + 1 − m)/2 for σ\* and a(N + 1 − a) for k = 1.

## 2. What does not work

| what was tried | test and outcome | what it means |
|---|---|---|
| Theorem 207 at j < 0 | h_n(Q^j) has the term Q^{jn}, so the terms Q^{n+1+jn}(Q)_n do not tend to 0 for j ≤ −1; the split of the window leaves Σ_N (Q^{N+1})∞, which diverges too | the values at j < 0 grow like −κQ^κ (Lemma P207 (iii) of v195) and are not single series of this kind; use the three-term relation |
| the rule for k ≥ 2 with one common window n < N for the whole summand Q^{(n+1)(N−n)}H_n(k, ℓ; 0; 1/Q), then Lemma P208 | H_n(1/Q) has order −(k − 1)(n² + n); the series Σ Q^{n+1}(Q)_n Σ_k [n; k]H_k(1/Q) has terms of order about −(k − 1)n² | the rule gives each monomial Q^{in} its own window (the lattice value u_i); this cannot be replaced by a common window |
| a Bailey pair for 𝔖₀ = Σ Q^{n+1}(Q)_n²·β_n, β_n = G_n/(Q)_n, relative to a = Q², Q, 1 | α₁, …, α₅ computed exactly: polynomials of degree up to 51 with many terms and no pattern | as in v92 §5; G_n/(Q)_n is the diagonal of a two-variable object (the q-Hermite polynomials), not one side of a simple Bailey pair |
| for the second family, a folding 𝒩⁻ = Σ_{a,b≥0} Q^{ab}·t_{a+b+1} as in Lemma P130 of v149 | with X = ∓(8b + x₀), \|Y\| = 2a + cb + y₀ the form 4Y² − 3X² is symmetric in a, b for no c (c² = 52) | with \|Y\| = 4a + 8b + y₀ it is 64(a² + 4ab + b²): the kernel is Q^{2ab} and the weights have exponents (2/3)(a + b)²; then \|Y\| − \|X\| = 4a + y₀ − x₀, so the edge of the cone is a = 0 and no doubling occurs (derivation, not checked numerically); the folding that the lattice values produce is Lemma P211 of v198, with the kernel Q^{ab+b(b+1)/2} |

## 3. Numerics

`psi_star/v197/lattice1.py`, 7 seconds, exact series below Q¹⁶⁰: Theorem 207 for 0 ≤ j ≤ 5 against the definition of A′_j; h_{n+1}(1) = h_n(1) + h_n(Q) for n ≤ 40; the three-term relation at j = 0; Corollary 58 (a); P₁ = −½𝔖₀ and P₃ = ½ − ½𝔖₁ against the cone sums.

## 4. Open

1. The check by the second instance.
2. A proof of Observation M78 of v196. The route is the one of v148 to v151: lattice values of the second family as constant terms, the finitized characters against the theta function, folding. v198 to v200 do this for every k (Theorem 208 of v198, Theorem 209 of v199, Theorem 211 and Corollary 63 of v200); the kernel is Q^{ab+b(b+1)/2}, not Q^{2ab}.
3. Theorem 103 directly: 2P₁ = Σ_{a,b≥0} Q^{ab+n/2}θ_n against −𝔖₀.

## Scripts

`psi_star/v197/lattice1.py` with `run_log.txt` (6 checks, 7 seconds); `psi_star/v197/README.md`.
