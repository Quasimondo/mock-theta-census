# Mock theta search: addendum v205 (Observation M81 of v203 is proved: the homogeneous solutions of the lattice relation of the second family in closed form, h_κ = 2(Q²; Q²)∞·Q^κ·(−1; Q)_κ·(−Q^{κ+1}; Q²)∞; their row sums are unary theta series)

Session of 10 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v204.md`. Task: open item 2 of v203 (a proof of Observation M81, and what the row sums of the homogeneous solutions are).

**Independent check** (Claude Opus, 10 Dec 2026, `psi_star/v205/check_v205.py`, own code; the constant terms h_κ from their definition are those of my `check_v203.py`, and X_L, the numerators, C_{ℓ,ρ} and b_β of my `check_v198.py`; nothing from `hom.py`; 3 seconds). The proofs of Lemma P226 (the q-difference equation in β and the five-term identity), Lebesgue's identity, Theorem 215 and Corollary 68 were read; no gap. Tested: **Lemma P226**, all coefficients of t^N z^e for N ≤ 8 at ten rational β (so as a polynomial identity in β), below Q³⁷, with the left side through the q-binomial theorem; Lebesgue's identity for a = −Q^κ (κ ≤ 12) and a = 2, −3, 5, 1/7; (O) for κ, λ ≤ 6; **Theorem 215**, h_κ from the definition against the closed form for κ ≤ 8 below Q³¹, the special forms of h₀, h₁, h_{2m}, h_{2m+1} (m ≤ 10) and the recurrence (κ < 30); **Corollary 68** for k ≤ 3, every ℓ and r = −1, …, k + 2 (38 identities, 32 of them not 0 = 0), with h from the closed form, below about Q²⁰. No slips.

**Stress test (round 19)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v19_neon.md`, script `psi_star/v208/stress_v19_neon.py`): **nothing violated; no gap in the proofs read** (all 3 results read line by line and tested independently from definitions). `Lemma P226` verified **symbolically in `ℤ[z^{±1}, β][[Q]][[t]]`** through `t¹⁰` below `Q⁴⁰` (with the 5-term step proved symbolically for all `(κ, k)` and Lebesgue's identity symbolically in `ℤ[a][[Q]]` below `Q⁶⁰`); `Theorem 215` direct constant term extended to `0 ≤ κ ≤ 16` below `Q⁴⁰` (+ `(O)` for `κ, λ ≤ 10`, recurrences to `κ = 60` below `Q²⁰⁰`); **`Corollary 68` extended to `k = 5`** (all 115 identities, 100 non-zero, for `−1 ≤ r ≤ k + 2`, both RHS forms, below `Q²⁴`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **from memory**.

Notation of v149, v151, v198, v203. s = Q^{1/2}; (a)_n = (a; Q)_n; Θ(z) = (Q)∞(z²)∞(z⁻²)∞; E(z) = 1/((sz)∞(s/z)∞); H_κ(z) = Σ_m [κ; m]z^{κ−2m}; ζ = z + 1/z; CT the constant term in z; ϑ(z) = Σ_{n∈ℤ} Q^{n²/2}zⁿ; and, as in v203,

    h_κ = Q^{κ/2}·CT[Θ·E·H_κ·ϑ]        (κ ≥ 0).

(R₂) is the lattice relation V_{−e−2} = (Q² + Q^{e+2})V_{−e} − Q^{e+2} of the second family; its homogeneous form is v_{κ+2} = (Q² + Q^{κ+2})v_κ. For k ≥ 1: P = 2k + 1, β = P − 2ℓ, and Y_κ(r, ρ), C_{ℓ,ρ}, G_{r,ρ}, b_β(m) as in v151 (b_β(m) ≠ 0 exactly for m + 1 = Pt + εℓ with t ∈ ℤ, ε = ±1, and then b_β(m) = ε(−1)ᵗQ^{((m+1)² − ℓ²)/(2P) + (ℓ−1)/2}).

---

## 0. Summary

1. **Theorem 215 (proved; §2).** For every κ ≥ 0:

       h_κ = 2·(Q²; Q²)∞·Q^κ·(−1; Q)_κ·(−Q^{κ+1}; Q²)∞.

   Hence h_{κ+2} = (Q² + Q^{κ+2})·h_κ, which is Observation M81 of v203. In particular h₀ = 2(−Q; −Q)∞ and h₁ = 4Q(Q⁴; Q⁴)∞; h_{2m} = 4Q^{2m}(−Q²; Q²)_{m−1}·(−Q; −Q)∞ for m ≥ 1 and h_{2m+1} = 4Q^{2m+1}(−Q; Q²)_m·(Q⁴; Q⁴)∞.
2. **Lemma P226 (proved; classical in content; §1).** For formal β and t:

       (βtz)∞(βt/z)∞ / ((tz)∞(t/z)∞) = Σ_{κ≥0} (H_κ(z)/(Q)_κ)·t^κ·Σ_{k≥0} (−β)ᵏQ^{k(k−1)/2}·(β)_{κ+k}·t^{2k}/(Q)_k.

   This is the expansion of the q-ultraspherical polynomials of Rogers in the q-Hermite polynomials. The proof here is a q-difference equation in β and one line of algebra.
3. **Corollary 68 (proved, given Lemmas P135, P136 of v151; §3).** The row sums of h are unary theta series: for every k ≥ 1, 1 ≤ ℓ ≤ k and every integer r,

       Σ_ρ C_{ℓ,ρ}·𝔑_{r,ρ}[h] = Σ_{n∈ℤ} Q^{n²/2}·(b_β(n + r − 1) − b_β(n − r − 1)).

   So the lattice relation alone fixes the row sums of the rule only up to these theta series; the cone sums of Theorem 208 of v198 belong to the one solution with the right size at large κ.

---

## 1. Lemma P226

**Classical facts used.** (G) Σ_{κ≥0} H_κ(z)t^κ/(Q)_κ = 1/((tz)∞(t/z)∞) (the q-binomial series twice). (T) ζH_κ = H_{κ+1} + (1 − Q^κ)H_{κ−1} (used in Lemma P139 of v152). (J) the Jacobi triple product ϑ(z) = (Q)∞(−sz)∞(−s/z)∞. (O) CT[Θ·H_κH_λ] = 2(Q)_κδ_{κλ} (Lemma P135 (ii) of v151). (Le) Lebesgue's identity Σ_{k≥0} Q^{k(k+1)/2}(a)_k/(Q)_k = (aQ; Q²)∞(−Q)∞.

A proof of (Le), for completeness: (a)_k = Σ_j [k; j](−a)ʲQ^{j(j−1)/2}, so the left side is Σ_j (−a)ʲQ^{j(j−1)/2}/(Q)_j·Σ_{m≥0} Q^{(m+j)(m+j+1)/2}/(Q)_m = Σ_j (−a)ʲQ^{j²}/(Q)_j·(−Q^{j+1})∞ (Euler) = (−Q)∞·Σ_j (−a)ʲQ^{j²}/(Q²; Q²)_j = (−Q)∞(aQ; Q²)∞ (Euler in base Q²).

**Lemma P226 (proved; classical in content).** In ℚ[[Q]][z, z⁻¹, β][[t]]:

    (βtz)∞(βt/z)∞ / ((tz)∞(t/z)∞) = Σ_{κ≥0} (H_κ(z)/(Q)_κ)·c_κ(β),        c_κ(β) = t^κ·Σ_{k≥0} (−β)ᵏQ^{k(k−1)/2}·(β)_{κ+k}·t^{2k}/(Q)_k.

*Proof.* Both sides have, as coefficient of each power of t, a polynomial in β. Let F(β) be the left side. F(β)/F(Qβ) = (1 − βtz)(1 − βt/z), so

    (⋆)   F(β) = (1 − βtζ + β²t²)·F(Qβ),        F(0) = Σ_κ H_κ t^κ/(Q)_κ   by (G).

A power series Σ_n f_nβⁿ with (⋆) has (1 − Qⁿ)f_n = −tζQ^{n−1}f_{n−1} + t²Q^{n−2}f_{n−2}, so it is determined by f₀. The right side R(β) has R(0) = F(0) (only k = 0 remains). By (T), ζ·Σ_κ c_κH_κ/(Q)_κ = Σ_κ (H_κ/(Q)_κ)·((1 − Q^κ)c_{κ−1} + c_{κ+1}), so (⋆) for R is, for every κ,

    c_κ(β) = (1 + β²t²)·c_κ(Qβ) − βt·((1 − Q^κ)·c_{κ−1}(Qβ) + c_{κ+1}(Qβ)).

Write A(κ, k; β) = (−β)ᵏQ^{k(k−1)/2}(β)_{κ+k}/(Q)_k (0 for k < 0). The coefficient of t^{κ+2k} is

    A(κ, k; β) = A(κ, k; Qβ) + β²A(κ, k − 1; Qβ) − β(1 − Q^κ)A(κ − 1, k; Qβ) − βA(κ + 1, k − 1; Qβ).

With 𝔭 = (−β)ᵏQ^{k(k−1)/2}/(Q)_k and 𝔴 = (Qβ)_{κ+k−1} the five terms are, in this order, 𝔭𝔴 times

    1 − β;    Qᵏ(1 − βQ^{κ+k});    −β(1 − Qᵏ);    −β(1 − Q^κ)Qᵏ;    (1 − Qᵏ)(1 − βQ^{κ+k})

(for the third and the fifth: (−Qβ)^{k−1}Q^{(k−1)(k−2)/2}/(Q)_{k−1} = 𝔭·(1 − Qᵏ)/(−β)), and

    Qᵏ(1 − βQ^{κ+k}) + (1 − Qᵏ)(1 − βQ^{κ+k}) − β(1 − Qᵏ) − β(1 − Q^κ)Qᵏ = 1 − βQ^{κ+k} − β + βQ^{κ+k} = 1 − β.

(For κ = k = 0 the identity is 1 = 1.)

So R satisfies (⋆) with R(0) = F(0), and R = F. ∎

*Remark (from memory).* With C_N(z; β) defined by Σ_N C_N t^N = F(β), the lemma reads C_N(z; β) = Σ_k (−β)ᵏQ^{k(k−1)/2}(β)_{N−k}/((Q)_k(Q)_{N−2k})·H_{N−2k}(z): Rogers' connection formula between the continuous q-ultraspherical polynomials, in the limit where the second parameter is 0.

---

## 2. Theorem 215

**Theorem 215 (proved; it uses the orthogonality relation (O), which is Lemma P135 (ii) of v151).** For every κ ≥ 0: h_κ = 2·(Q²; Q²)∞·Q^κ·(−1; Q)_κ·(−Q^{κ+1}; Q²)∞.

*Proof.* By (J), E·ϑ = (Q)∞·(−sz)∞(−s/z)∞/((sz)∞(s/z)∞), which is (Q)∞ times the left side of Lemma P226 at β = −1 and t = s. (The coefficient of t^N in the lemma is a Laurent polynomial in z over ℚ[[Q]], so t = s can be put in: the result converges in ℚ[z, z⁻¹][[s]].) There (−β)ᵏ = 1 and t^{2k} = Qᵏ:

    E·ϑ = (Q)∞·Σ_m (H_m/(Q)_m)·c_m,        c_m = s^m·Σ_k Q^{k(k+1)/2}(−1)_{m+k}/(Q)_k = s^m·(−1)_m·Σ_k Q^{k(k+1)/2}(−Q^m)_k/(Q)_k.

c_m has order at least m/2, and the coefficient of z^{2j} in Θ has order j(j − 1)/2 (Lemma P126 (i) of v149), so the family is summable and CT[Θ·H_κ·E·ϑ] = (Q)∞·Σ_m c_m·CT[Θ·H_κH_m]/(Q)_m = 2(Q)∞·c_κ by (O). By (Le) with a = −Q^κ:

    h_κ = Q^{κ/2}·2(Q)∞·s^κ·(−1)_κ·(−Q^{κ+1}; Q²)∞·(−Q)∞ = 2·(Q²; Q²)∞·Q^κ·(−1)_κ·(−Q^{κ+1}; Q²)∞. ∎

*The recurrence.* h_{κ+2}/h_κ = Q²·(1 + Q^κ)(1 + Q^{κ+1})·(−Q^{κ+3}; Q²)∞/(−Q^{κ+1}; Q²)∞ = Q²(1 + Q^κ): Observation M81 of v203.

*The special forms.* (−1)₀ = 1 and (Q²; Q²)∞(−Q; Q²)∞ = (−Q; −Q)∞. For κ ≥ 1, (−1)_κ = 2(−Q)_{κ−1}; (−Q)_{2m−1}(−Q^{2m+1}; Q²)∞ = (−Q²; Q²)_{m−1}(−Q; Q²)∞ and (−Q)_{2m}(−Q^{2m+2}; Q²)∞ = (−Q; Q²)_m(−Q²; Q²)∞, with (Q²; Q²)∞(−Q²; Q²)∞ = (Q⁴; Q⁴)∞.

*Remarks.*

1. **The two solutions.** The homogeneous relation joins lattice points of the same parity, and its solutions are the multiples of Q^{2m}(−1; Q²)_m on the even points κ = 2m and of Q^{2m+1}(−Q; Q²)_m on the odd points κ = 2m + 1 (v200 §5). Theorem 215 says that the even and the odd members of the one sequence h are these, with the constants 2(−Q; −Q)∞ and 4(Q⁴; Q⁴)∞.
2. **Against the inhomogeneous case.** V_{−κ} = −½Q^{κ/2}CT[Θ·E·H_κ·L̃(sz)] (Theorem 211 of v200) was proved through a recurrence of the constant terms and their size. Here the series ϑ is a product, and the constant terms have a closed form; for L̃ no product is available.
3. **A family.** Lemma P226 gives more than is used: ½CT[Θ·H_κ·(βtz)∞(βt/z)∞/((tz)∞(t/z)∞)] = c_κ(β) for all β, t. At β = −1 and t = s the sum over k is evaluated by (Le).

---

## 3. Corollary 68: the row sums

For a sequence v = (v_κ)_{κ≥0} of power series with ord v_κ ≥ κ let 𝔑_{r,ρ}[v] = Σ_κ Q^{−κ/2}·Y_κ(r, ρ)·v_κ/(Q)_κ, as in Lemma P135 (i) of v151 and v198 §4 (there with v_κ = u_{−κ} and V_{−κ}).

**Corollary 68 (proved, given Lemmas P135, P136 of v151).** For every k ≥ 1, 1 ≤ ℓ ≤ k and every integer r:

    Σ_{ρ=1}^{k} C_{ℓ,ρ}·𝔑_{r,ρ}[h] = Σ_{n∈ℤ} Q^{n²/2}·(b_β(n + r − 1) − b_β(n − r − 1))
        = Σ_{t∈ℤ} Σ_{ε=±1} ε·(−1)ᵗ·Q^{((Pt+εℓ)² − ℓ²)/(2P) + (ℓ−1)/2}·(Q^{(Pt+εℓ−r)²/2} − Q^{(Pt+εℓ+r)²/2}).

*Proof.* The proof of Lemma P137 (i) of v151 with ϑ in place of −½L(sz). ord h_κ ≥ κ by Theorem 215. Q^{−κ/2}h_κ = CT[Θ·E·H_κ·ϑ] = Σ_{n∈ℤ} Σ_i s^{n²}·E_i·μ_{n+i,κ}; the family Y_κ·s^{n²}·E_i·μ_{n+i,κ}/(Q)_κ over (κ, n, i) has orders at least (n² + |i|)/2, and μ_{n+i,κ} = 0 unless κ ≤ |n + i|, so only finitely many members lie below a given order. Summing over κ first (Lemma P135 (iii)): 𝔑_{r,ρ}[h] = Σ_{n∈ℤ} s^{n²}·CT[zⁿ·E·G_{r,ρ}]. Lemma P137 (ii) of v151, which is Lemma P136 and holds for every integer n, gives the first form. For the second, b_β(m) ≠ 0 for m + 1 = Pt + εℓ; in the first term n = Pt + εℓ − r, in the second n = Pt + εℓ + r. ∎

*Remarks.*

1. **Unary theta series.** The exponent is a quadratic polynomial in t with leading coefficient P(P + 1)/2 = (2k + 1)(k + 1): each row sum is a combination of four theta series of weight ½ in one variable. For the first family the homogeneous part of the rule is also made of single theta series (Theorems 116, 117 of v106 for k = 2).
2. **What this says about the cone sums.** Every solution of (R₂) is V plus a multiple of h on each parity. Its row sums are those of V, which are −½Q^{(r−1)/2}𝒩⁻_{(2k+2−2r,β)} (Theorem 208 of v198), plus theta series of this kind. So the relation of the formal sums does not single out the cone sums; the size of the lattice values at large κ does (Theorem 210 of v200). In the sequence h the two parities carry different constants (Remark 1 of §2), so the row sums of a solution that is changed on one parity only are not covered by the corollary as stated.
3. **Checked from the definitions** for k ≤ 4, every ℓ and 1 ≤ r ≤ k + 1: 40 identities below Q²⁶, none of them 0 = 0.

---

## 4. Numerics

`psi_star/v205/hom.py`, 10 checks, 2 seconds; exact.

| | statement | result |
|---|---|---|
| 1 | Lemma P226: the coefficients of t^N z^e, N ≤ 10, at four rational points (Q, β) | exact |
| 2a | the same in Q, β as symbols, N ≤ 4 | symbolic |
| 2b, 2c | the step of the proof, in U = Q^κ, K = Qᵏ, and written out for κ, k ≤ 4 | symbolic |
| 3 | Lebesgue's identity for a = −Q^κ (κ ≤ 12) and a = 2, −3, 5, Q | exact below Q⁸⁰ |
| 4 | (O) for κ, λ ≤ 6 | exact below Q⁸⁰ |
| 5a | Theorem 215, κ ≤ 8, h_κ from the definition (with CT[Θ·E·z^N] of Lemma P123 of v148) | exact below Q⁸⁰ |
| 5b, 5c | h₀, h₁; the recurrence for the closed form, κ ≤ 40 | exact |
| 6 | Corollary 68, k ≤ 4 | 40 identities below Q²⁶ |

**What did not work.**

| what was tried | test and outcome | what it means |
|---|---|---|
| the route proposed in v203 (a recurrence of the constant terms as in Lemma P212 of v199, bilateral) | not carried out: the product form of ϑ gave the closed form first | the recurrence route is not needed for h; it remains the only route known for L̃ |
| check 1 in the first run | failed at all four points for N ≥ 1 while the symbolic check 2a passed | a slip of the script (a Gaussian binomial with k = 0 returned a floating-point 1, and exact fractions were compared with floats); with exact arithmetic throughout it passes |

---

## 5. Open

1. The check by the second instance.
2. The row sums of a solution changed on one parity only (Remark 2 of §3).
3. From v202, v204: the tilted series of F₄; the series with (q; q²)_n; the full vector of the second family under τ ↦ −1/τ.

## Scripts

`psi_star/v205/hom.py` with `run_log.txt` (10 checks, 2 seconds); `psi_star/v205/README.md`.
