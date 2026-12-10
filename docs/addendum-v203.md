# Mock theta search: addendum v203 (the weights of v202 in closed form; Observation M80 of v202 is proved: they are the weights of the formal Bailey transform; the homogeneous solutions of the lattice relation of the second family are constant terms with a theta function, verified)

Session of 10 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v202.md`. Task: open item 3 of v202 (a proof of Observation M80, a closed form of ψ_r).

**Independent check** (Claude Opus, 10 Dec 2026, `psi_star/v203/check_v203.py`, own code (sympy; python-flint for the constant terms); nothing from `weights.py`; 60 seconds). The proofs of Lemma P223 (the recurrence of the coefficients and the identity of Gaussian binomials), Corollary 66, Lemma P224 (i), (ii) and Corollary 65 were read; no gap. Tested: **Lemma P223**, the closed form against my implementation of the recurrence of v202, r ≤ 14, and its form in q (r ≤ 12); **Corollary 66**, r ≤ 14; **Lemma P224** (i), (★) for W and for I (j, j′ ≤ 4) and 𝒯 defined on the basis W_{J,0} giving 𝒯W_{j,j′} = I_{j,j′} for j + j′ ≤ 6, (ii) 𝒯(𝒵_qW_{j,j′}) = (1/x + qx)·I_{j,j′} for j, j′ ≤ 3; **Corollary 65** (Observation M80 of v202) for r ≤ 9; **Observation M81** from the definition of h_κ (constant terms in s = Q^{1/2}), the recurrence for κ ≤ 6 below Q³¹, and h₀ = 2 + 2Q − 2Q² − 2Q⁵ − …, h₁ = 4Q − 4Q⁵ − … as printed (M81 is proved in v205; see the check there). No slips.

**Stress test (round 18)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v18_neon.md`, script `psi_star/v204/stress_v18_neon.py`): nothing violated, no logical gap in line-by-line readings of Lemmas P223–P224, Corollaries 65–66, and Observation M81. **Extensions:** Lemma P223 and Corollary 66 verified symbolically through **`r = 16`**; **Lemma P224 (i) (`j + j′ ≤ 8`), (ii) (`j + j′ ≤ 6`), and Corollary 65 (`r = 1..12`) verified in exact `ℤ[x^{±1}, q^{±1}]`**; and Observation M81 verified directly from constant terms (`0 ≤ κ ≤ 10`, `Q^{36}`) including exact match to `v205`'s closed product.

Labels: **proved** (a complete argument is written here), **verified**.

Notation of v202. ψ̃_r (in Q) and ψ_r (in q = 1/Q) are the weights there; [n; t]_B is the Gaussian binomial in base B. In the variable q:

    𝒵_q ψ(x) = (qx + 1/x)·ψ(x) − (qx − 1/(qx))·ψ(qx),        ψ₀ = 0, ψ₁ = 1, ψ_{r+1} = 𝒵_q ψ_r − q·ψ_{r−1}

(the recurrence of v202 at Q = 1/q). For j, j′ ≥ 0 and J = j + j′:

    W_{j,j′} = x^{−J}·(xq; q)_j·(−xq; q)_{j′},        I_{j,j′} = (q^{J(J+1)/2}/(−q; q)_J)·x^{−J}·(xq^{1−j}; q)_{2j}·(−xq^{1−j′}; q)_{2j′},

and D_r = x^{1−r}(1 − q^r x^{2r})/(1 − qx²) = x^{1−r}·Σ_{t=0}^{r−1} (qx²)ᵗ.

---

## 0. Summary

1. **Lemma P223 (proved; §1).** For every r ≥ 1:

       ψ̃_r(x) = Σ_{t=0}^{⌊(r−1)/2⌋} (−1)ᵗ·Q^{t²}·(−Q; Q)_{r−1−2t}·[r − 1 − t; t]_{Q²}·x^{−(r−1−2t)}.

2. **Corollary 66 (proved; §1).** Σ_t (−1)ᵗ·Q^{t²}·(−Q; Q)_{r−1−2t}·[r − 1 − t; t]_{Q²} = γ̃_r = Σ_{b=0}^{r−1} Q^{b(2r−1−b)/2}.
3. **Lemma P224 (proved; §2).** (i) There is exactly one linear map 𝒯 on the Laurent polynomials in 1/x with 𝒯W_{j,j′} = I_{j,j′} for all j, j′ ≥ 0. (ii) 𝒯(𝒵_q ψ) = (1/x + qx)·𝒯ψ.
4. **Corollary 65 (proved; §2).** 𝒯ψ_r = D_r for every r ≥ 1. This is Observation M80 of v202: the weights that the lattice relation produces are the weights that the formal Bailey transform assigns to the targets of v105.
5. **Observation M81 (verified here for κ ≤ 6 below Q⁶⁰; proved in v205, Theorem 215 there, with a closed form; §3).** h_κ = Q^{κ/2}·CT[Θ·E·H_κ·Σ_{n∈ℤ} Q^{n²/2}zⁿ] satisfies h_{κ+2} = (Q² + Q^{κ+2})·h_κ: the homogeneous solutions of the lattice relation (R₂) are the constant terms of Theorem 211 of v200 with the theta function Σ_n Q^{n²/2}zⁿ in place of L̃(sz).

---

## 1. The closed form

**Lemma P223 (proved).** The statement of §0 item 1.

*Proof.* By the proof of Lemma P221 (i) of v202, the coefficient of x^{−i} in ψ̃_{r+1} is (1 + Qⁱ)·a_{r,i−1} + Q⁻¹(1 − Q^{i+1})·a_{r,i+1} − Q⁻¹·a_{r−1,i}, where a_{r,i} is the coefficient of x^{−i} in ψ̃_r. Let c_{r,t} = (−1)ᵗQ^{t²}(−Q; Q)_{r−1−2t}[r − 1 − t; t]_{Q²}, the claimed a_{r,r−1−2t}. The claim holds for r = 1, 2. For i = r − 2t the three terms belong to the indices t, t − 1, t − 1, and after division by (−1)ᵗQ^{t²}(−Q; Q)_i the recurrence reads, with B = Q² and n = r − t,

    [n; t] = [n − 1; t] + B^{−t}·([n − 1; t − 1] − (1 − B^{n−t+1})·[n; t − 1])

(here (1 − Q^{i+1})(1 + Q^{i+1}) = 1 − B^{n−t+1}). Now (1 − B^{n−t+1})[n; t − 1] = (1 − Bᵗ)[n; t], and [n; t] − [n − 1; t − 1] = Bᵗ[n − 1; t], so the bracket is Bᵗ([n; t] − [n − 1; t]). ∎

**Corollary 66 (proved).** The statement of §0 item 2.

*Proof.* Lemma P223 at x = 1 and Lemma P221 (ii) of v202. ∎

In the variable q: ψ_r(x) = Σ_t (−1)ᵗ·q^{t(t+1)−r(r−1)/2}·(−q; q)_{r−1−2t}·[r − 1 − t; t]_{q²}·x^{−(r−1−2t)}.

## 2. The weights and the formal Bailey transform

**Lemma P224 (proved).** The statement of §0 item 3.

*Proof.* (i) (1 + xq^{j′+1}) − (1 − xq^{j+1}) = x(q^{j+1} + q^{j′+1}), so

    (★)   W_{j,j′+1} − W_{j+1,j′} = (q^{j+1} + q^{j′+1})·W_{j,j′}.

W_{J,0} = x^{−J} + (higher powers of x), so the W_{J,0} are a basis of the Laurent polynomials in 1/x; let 𝒯W_{J,0} = I_{J,0}. By (★), W_{j,j′} = W_{j+1,j′−1} + (q^{j+1} + q^{j′})W_{j,j′−1} for j′ ≥ 1, so 𝒯W_{j,j′} = I_{j,j′} follows by induction on j′ if the I_{j,j′} satisfy (★) too. They do: with A = (xq^{1−j}; q)_{2j}, B = (−xq^{1−j′}; q)_{2j′}, u = qʲ, v = q^{j′} and c_J = q^{J(J+1)/2}/(−q; q)_J,

    I_{j,j′+1} − I_{j+1,j′} = c_{J+1}x^{−J−1}AB·((1 + x/v)(1 + xqv) − (1 − x/u)(1 − xqu)) = c_{J+1}x^{−J}AB·(1/u + 1/v + qu + qv),

and c_{J+1}/c_J = quv/(1 + quv), (quv/(1 + quv))·(1/u + 1/v + qu + qv) = q(u + v).

(ii) It is enough to take ψ = W_{j,j′}. Since W_{j,j′}(qx) = q^{−J}x^{−J}(xq²)_j(−xq²)_{j′} and qx − 1/(qx) = −(1 − qx)(1 + qx)/(qx),

    𝒵_q W_{j,j′} = (qx + 1/x)·W_{j,j′} + q^{−J−1}x^{−J−1}(xq)_{j+1}(−xq)_{j′+1} = x^{−J−1}(xq)_j(−xq)_{j′}·((1 + q^{−J−1}) + x·q^{−J}(v − u))

(the coefficient of x² in the bracket is q − q^{1−J}uv = 0). By (★) and its companion vW_{j+1,j′} + uW_{j,j′+1} = (u + v)·x^{−J−1}(xq)_j(−xq)_{j′}:

    𝒵_q W_{j,j′} = (1 + q^{−J−1})·(v·W_{j+1,j′} + u·W_{j,j′+1})/(u + v) + q^{−J}(v − u)·W_{j,j′}.

Its image is, with (1 + q^{−J−1})c_{J+1} = c_J and v(1 − x/u)(1 − xqu) + u(1 + x/v)(1 + xqv) = (u + v)(1 + qx²) + x(u² − v²)/(uv),

    c_Jx^{−J−1}AB·(1 + qx² + x(u − v)/(uv)) + q^{−J}(v − u)·c_Jx^{−J}AB = c_Jx^{−J−1}AB·(1 + qx²) = (1/x + qx)·I_{j,j′},

because uv = q^J. ∎

**Corollary 65 (proved).** 𝒯ψ_r = D_r for every r ≥ 1.

*Proof.* 𝒯ψ₁ = 𝒯W_{0,0} = 1 = D₁ and 𝒯ψ₀ = 0 = D₀. D_{r+1} = (1/x + qx)·D_r − q·D_{r−1} (the two sums over t differ by the term (qx²)^r). By Lemma P224 (ii) and the recurrence of the ψ_r, 𝒯ψ_{r+1} = (1/x + qx)𝒯ψ_r − q𝒯ψ_{r−1}. ∎

*What this does and does not say.* 𝒯 is what Bailey's lemma with a = q, ρ₁ = q^{1+j}, ρ₂ = −q^{1+j′} gives term by term (v202 §4, a derivation). Corollary 65 is a statement about Laurent polynomials. The lemma itself is outside its range for J ≥ 1, the series B²_r diverge at q for r ≥ 2, and the Hecke form of v202 §4 stays formal.

## 3. The homogeneous solutions

**Observation M81 (verified here for κ ≤ 6 below Q⁶⁰; proved in v205, Theorem 215 there, with a closed form).** Let h_κ = Q^{κ/2}·CT[Θ·E·H_κ·ϑ] with ϑ(z) = Σ_{n∈ℤ} Q^{n²/2}zⁿ. Then h_{κ+2} = (Q² + Q^{κ+2})·h_κ for κ ≥ 0, with h₀ = 2 + 2Q − 2Q² − 2Q⁵ − … and h₁ = 4Q − 4Q⁵ − ….

So the two solutions of the homogeneous relation (one for each parity of κ) are the even and the odd members of one sequence, which has the constant-term form of Theorem 211 of v200 with ϑ in place of L̃(sz). ϑ(z) = M(sz) for M(x) = Σ_n Q^{n(n−1)/2}xⁿ, and M(x) = x·M(Qx) is the homogeneous form of L̃(x) = x/(1 − x) + x·L̃(Qx) (v198 §2). The proof is in v205 (Theorem 215 there: h_κ = 2(Q²; Q²)∞Q^κ(−1; Q)_κ(−Q^{κ+1}; Q²)∞, from the product form of ϑ; the route of Lemma P212 of v199 was not needed). By Lemmas P135, P136 of v151 the row sums of h are the theta series Σ_{n∈ℤ} Q^{n²/2}(b_β(n + r − 1) − b_β(n − r − 1)) (Corollary 68 of v205).

## 4. Numerics

`psi_star/v203/weights.py`, 22 seconds; symbolic (sympy), check 8 exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P223 against the recurrence, r ≤ 12 | symbolic |
| 2 | the identity of Gaussian binomials in its proof, n ≤ 9 | symbolic |
| 3 | Corollary 66, r ≤ 12 | symbolic |
| 4, 5 | Lemma P224 (i), (ii) with the common factor taken out, in x, q, u, v | symbolic |
| 6 | (★), its image, the form of 𝒵_q W_{j,j′} and (ii), written out for j, j′ ≤ 3 | symbolic |
| 7 | Corollary 65, r ≤ 8, 𝒯 computed on the basis W_{J,0} | symbolic |
| 8 | Observation M81, κ ≤ 6 | exact below Q⁶⁰ |

## 5. Open

1. The check by the second instance.
2. A proof of Observation M81, and what the row sums of the homogeneous solutions say about the cone sums: done in v205.
3. From v202: the tilted series of F₄; the series with (q; q²)_n.

## Scripts

`psi_star/v203/weights.py` with `run_log.txt` (8 checks, 22 seconds); `psi_star/v203/README.md`.
