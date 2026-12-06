# Negative coefficients of the q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen

**Research announcement. Draft v1, 6 December 2026.**

Mario Klingemann (direction), with AI models: the proofs were written mainly by Claude (Anthropic), with contributions from other models that are named in the repository; they were checked numerically by a second model (Claude Opus) with its own code, and read in part by a third (ChatGPT).

**Status of this draft.** Every proof behind this announcement was written by an AI model. None has been verified by a mathematician. "Proved" below means that a complete argument is written in the repository; it does not mean refereed. The search of the literature is partial, and nothing here is a claim of priority. Corrections are welcome: [github.com/Quasimondo/mock-theta-census](https://github.com/Quasimondo/mock-theta-census).

**Keywords.** q-hypergeometric series, Maass forms, mock theta functions, quantum modular forms, Bailey pairs, indefinite theta series, Hecke-type double sums, q-Hermite polynomials, Virasoro minimal models, finitized characters, lattice values, q-series at 1/q.

---

## Abstract

K. Bringmann, J. Lovejoy and L. Rolen (*On some special families of q-hypergeometric Maass forms*, arXiv:1603.01783) attach vector-valued Maass forms of eigenvalue ¼ to two families of q-hypergeometric series F₁(k, ℓ; q) and F₃(k, ℓ; q), which give the positive coefficients of 2k of the k(k+1) components. They ask for q-hypergeometric interpretations of the negative coefficients, and of the coefficients of the other components.

We announce two results for every k ≥ 1.

1. Every one of the k(k+1) components has two q-hypergeometric series, A_α and B_α, for its positive coefficients. They are the series F₃ and F₁ with one more Laurent polynomial in qⁿ in the summand.
2. The negative coefficients of every component are obtained from the same series read at q = 1/Q: sum over the last index first, and replace the divergent sums that appear by two fixed power series of the case k = 1 and the three-term relation between them ("the rule"). This holds for all 2k(k+1) series, with the same correction polynomial as on the positive side, read at 1/Q.

The proof of 2 uses no identity of Rogers–Ramanujan or Andrews–Gordon type. It runs through finitized characters of the minimal models M(k, k+1), the orthogonality of the continuous q-Hermite polynomials, and a folding of a double sum onto a cone.

## 1. Setting

Let k ≥ 1, 1 ≤ ℓ ≤ k, and put p = 2k + 3, p′ = 2k + 1, β = 2k − 2ℓ + 1. Write (x)ₙ = (x; q)ₙ and [A; B] for the Gaussian binomial coefficient. With χ_r = 1 for r < ℓ and 0 otherwise, the polynomials of (1.1) of the paper are, for b ∈ {0, 1},

    H_n(k, ℓ; b; q) = Σ_{n = n_k ≥ n_{k−1} ≥ … ≥ n₁ ≥ 0}  Π_{i=1}^{k−1} q^{n_i² + (1−b)n_i} · [n_{i+1} − n_i + c_i; n_{i+1} − n_i],     c_i = Σ_{r≤i} (2n_r + χ_r) − b·i,

and the series of the paper are

    F₁(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2} (q)ₙ H_n(k, ℓ; 0; q),      F₃(k, ℓ; q) = Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2} (q)_{n−1} H_n(k, ℓ; 1; q).

**Components and cone sums.** A component is a pair (α, β) of odd integers with 1 ≤ α ≤ 2k + 1 and 1 ≤ β ≤ 2k − 1. With X = 2pn + α, Y = 2p′ν + β (n, ν ∈ ℤ) and c = α²/(8p) − β²/(8p′) put

    𝒩⁺_{(α,β)}(q) = Σ_{p′|X| > p|Y|} (−1)^{n+ν} q^{X²/(8p) − Y²/(8p′) − c},
    𝒩⁻_{(α,β)}(Q) = Σ_{|X| ≤ |Y|} w·(−1)^{n+ν} Q^{Y²/(8p′) − X²/(8p) + c}     (w = ½ on |X| = |Y|, else 1).

By a theorem of Zwegers and the criterion of the paper, q^{c}𝒩⁺ and Q^{−c}𝒩⁻ are the series of positive and of negative coefficients of one Maass form u_{α,β} of eigenvalue ¼, and the vector of the u_{α,β} transforms under τ → −1/τ by an explicit matrix of cosines. The forms of the paper are α = 2k + 1, where 𝒩⁺ = F₁(k, ℓ; q), and α = 1, where 𝒩⁺ = −F₃(k, ℓ; q).

## 2. Two series for every component

For j ≥ 0 and m ≥ 1 define the Laurent polynomials

    φ₁(x) = x,     φ_{2j+3}(x) = x + Σ_{r=0}^{j} q^{−(r+1)(j−r)} [j + r + 2; 2r + 2] · x^{−r}(x)_{r+1},
    ψ_m(x) = Σ_{r=0}^{m−1} q^{−r(m−1−r)} [m + r; 2r + 1] · x^{−r}(qx)_r,

and for odd 1 ≤ α ≤ 2k + 1, with m = (p − α)/2,

    A_α(k, ℓ; q) = Σ_{n≥1} (−1)ⁿ q^{n(n−1)/2} (q)_{n−1} φ_α(qⁿ) H_n(k, ℓ; 1; q),
    B_α(k, ℓ; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2} (q)ₙ ψ_m(qⁿ) H_n(k, ℓ; 0; q).

So A₁ = F₃ and B_{2k+1} = F₁ (φ₃ = 1, ψ₁ = 1, ψ₂ = 1 + x⁻¹).

**Theorem A** (proved, given Lemma 3.1 of the paper and Bailey's lemma). For |q| < 1 and every component (α, β), with d = (α − β)/2 and e = (β − α)/2 (empty sums are 0):

    A_α = −𝒩⁺_{(α,β)} − Σ_{i=1}^{d−1} q^{−i(d−i)},        B_α = +𝒩⁺_{(α,β)} + Σ_{i=0}^{e} q^{−i(e−i)}.

The proof uses the Bailey pairs of the paper; the polynomials φ_α, ψ_m are what the specialisation of Bailey's lemma at a zero of the infinite product leaves over.

## 3. The rule

The series A_α, B_α do not converge for |q| > 1. At q = 1/Q their summands are Q^{−n(n+1)}(Q)ₙ, respectively Q^{−n²}(Q)_{n−1}, times a Laurent polynomial in Qⁿ. Formally, the sums s_j = Σ_{n≥0} Q^{jn}·Q^{−n(n+1)}(Q)ₙ satisfy s_j = 1 − Q^{j−1}s_{j−1} + Q^{j−2}s_{j−2}.

**The lattice values of k = 1.** Let u_j ∈ ℚ[[Q]] (j ∈ ℤ) be the solution of

    u_j = 1 − Q^{j−1}u_{j−1} + Q^{j−2}u_{j−2}     with     u₀ = −𝒩⁻_{(3,1)},   u₋₁ = −Q·𝒩⁻_{(1,1)}     (cone sums of k = 1).

So u₀ and u₋₁ are, up to sign and a power of Q, the two series of negative coefficients of the case k = 1. In closed form u₀ = ½(Q)∞·Σ_{a,b≥1} Q^{ab}/(Q)_{a+b−1} = Q/2 + Q² + Q³/2 + … (proved in the repository, where the u_j are called lattice values).

**The rule.** For a series S among the A_α, B_α, write its summand at q = 1/Q, sum over n first, and put, for all j ∈ ℤ,

    Σ_{n≥0} Q^{jn}·Q^{−n(n+1)}(Q)ₙ := u_j,        Σ_{n≥1} Q^{jn}·Q^{−n²}(Q)_{n−1} := Q^{j−1}u_{j−1}.

rule(S) is the resulting sum over the remaining indices n₁, …, n_{k−1}. It is a summable family of power series in Q (proved for every k).

**Theorem B** (proved; the chain of dependencies is in §0.3 of the document named in §6). For every k ≥ 1, every ℓ and every odd 1 ≤ α ≤ 2k + 1, with d, e as in Theorem A:

    rule(A_α(k, ℓ)) = +𝒩⁻_{(α,β)}(Q) − Σ_{i=1}^{d−1} Q^{i(d−i)},        rule(B_α(k, ℓ)) = −𝒩⁻_{(α,β)}(Q) + Σ_{i=0}^{e} Q^{i(e−i)}.

In particular rule(F₁(k, ℓ)) = −𝒩⁻_{(2k+1,β)} and rule(F₃(k, ℓ)) = +𝒩⁻_{(1,β)}: for the forms of the paper, the series of positive coefficients, read at 1/q through the rule, is minus the series of negative coefficients.

So the pair (series, rule of the series) is (∓𝒩⁺, ±𝒩⁻), up to one Laurent polynomial read at q and at 1/q. The input from k = 1 is two power series; the theorem says that these two suffice for all 2k(k+1) series of every k. For k = 1 itself the statement reduces to the definition of u₀, u₋₁ and the three-term relation.

**Before the proof,** the statement was a conjecture verified as an identity of exact power series for all 38 components with k = 2, 3, 4 and both series each: 76 identities, to Q³⁰⁰ for k = 2, 3 and to Q¹⁰⁰ for k = 4.

## 4. Outline of the proof of Theorem B

Notation: s = Q^{1/2}; H_κ(z) = Σ_m [κ; m] z^{κ−2m} the continuous q-Hermite polynomials; Θ(z) = (Q)∞(z²; Q)∞(z⁻²; Q)∞; E(z) = 1/((sz; Q)∞(s/z; Q)∞); L(x) = Σ_{a,b≥0} Q^{ab}x^{a+b+1}; CT the constant term in z.

1. **Collapse.** The multiple sum of the rule is a sum over paths in a strip of k heights. Cut at one vertex, it becomes the characters of the minimal model M(k+1, 2k+1) times single sums Σ_κ (…)·u_{−κ} over the lattice values, weighted by finitized characters of M(k, k+1) at 1/Q.
2. **The lattice values are moments.** u_{−κ} = −½·Q^{κ/2}·CT[Θ(z)E(z)H_κ(z)L(sz)] for every κ ≥ 0. So the generating function of the lattice values against the q-Hermite polynomials is −½·E(z)·(L(sz) + L(s/z)).
3. **Orthogonality.** Paired with Θ, the finitized characters sum to the numerator of a Weyl–Kac character of level k − 1, by the orthogonality of the q-Hermite polynomials. The single sums become double sums over a, b ≥ 0 with theta coefficients.
4. **A product of two theta series.** The sum over the characters of M(k+1, 2k+1) is the product of two theta series in other coordinates (Jacobi triple product). What is left as coefficients are signed powers of Q.
5. **Folding.** The quadrant a, b ≥ 0 folds along a = b onto the cone |X| ≤ |Y|. This gives the theorem for F₁, A₃ and F₃, which have no correction polynomial.
6. **The other components.** At q = 1/Q the weights φ_α, ψ_m satisfy recurrences that turn them into Chebyshev polynomials acting on the rows of step 1. The correction polynomials arise in this step.

## 5. Relation to the questions of the paper, and what is not claimed

- In §4 of the paper, question 1) asks for q-hypergeometric interpretations of the negative coefficients of its forms, and question 2) asks the same for the positive or negative coefficients of the other components. Theorem A answers 2) for the positive coefficients. Theorem B answers 1) and the negative half of 2) in this form: the same multiple sums at 1/q, with the lattice values of k = 1 in place of the divergent inner sums.
- This is not a q-hypergeometric series in the strict sense, because the lattice values enter. Whether the negative coefficients for k ≥ 2 have a form without them is open; one natural candidate was tested and fails for 2 ≤ k ≤ 5.
- Several intermediate statements are, from memory, classical in content (path generating functions of Foda and Welsh, the theta decomposition of characters, string functions). They are proved in the repository for the formal series used there, and are not claimed as new.
- An earlier statement of the series A_α, B_α or of the rule was not found in a partial search. This is no claim of priority.
- The remaining questions of §4 of the paper, and its second family F₂, F₄, are not treated.

## 6. Where the proofs are

- Statements, chain of dependencies and proofs in one document: [`docs/blr-components-theorems-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/blr-components-theorems-v1.md). Theorem A is Theorem 113 with Corollary 9 there; Theorem B is Corollary 28 (Theorems 146, 147, 148; for the forms of the paper, Corollary 27).
- The status of every statement (proved; proved, given; verified): [`docs/status-table-v1.md`](https://github.com/Quasimondo/mock-theta-census/blob/main/docs/status-table-v1.md).
- Every step has a script with a complete run log in the repository; the second model's independent checks are listed at the top of each addendum.

**Also in the repository, for the same forms:** for k = 2 the part of the rule that is linear in u₀, u₋₁ consists of characters of the minimal model M(5, 7); for every k it is a constant term of the kernel of step 3 against two theta functions, and this kernel consists of theta functions of degree 2(k − 1), with Ising characters as coefficients for k = 3 (the last two statements are of 6 December 2026 and not yet checked by the second model).

## How to cite

M. Klingemann, with Claude (Anthropic), *Negative coefficients of the q-hypergeometric Maass forms of Bringmann, Lovejoy and Rolen*, research announcement, draft v1, 6 December 2026. https://quasimondo.github.io/mock-theta-census/draft-blr-negative-coefficients-v1.html
