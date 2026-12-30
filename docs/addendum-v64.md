# Mock theta search: addendum v64 (the identity (I4) proved: the Appell–Lerch form of s₀ − Δ; Observation S2 of v57 is a theorem)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: open item 1 of `addendum-v63.md` §5: find an Appell–Lerch form of the left side of the open identity. Done, and it proves the identity. Theorem 47 writes s₀ − Δ as two Appell–Lerch sums plus one eta quotient; its proof uses classical identities only. With the Lambert series of μ from the literature this is (I4′) of v62, hence (I4) of v59, hence Observation S2 of v57 in its original form. Scripts and output are in `psi_star/v64/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v64/check_v62_64.py`, own code: the series s₀, S[θ], μ, A, B in the original variable t and definitions of v57, v59 from my own `psi_star/v59/check_v59.py`, B to order 601; eta quotients, U₀, U₁, the Lambert series, j, m and a(ζ) implemented here from the text; nothing from `psi_star/v57`–`v64`; a spot check). Exact to t³⁰⁰, with s₀ and S[θ] from their original definitions in t (not the base-p forms of this addendum): Theorem 47 (times 4); Theorem 48.1 in both forms; (AL), (G), (F) as used, φ(−p) = e₁²/e₂. Numerically (40 digits, p = 0.3, 0.25 + 0.2i, −0.35, with my own m, j, 𝒜, a): Lemma P17.1–3 (M = 3, j = 2); a(Qζ) = a(ζ); Lemma P18.3 (to the expected O(ε)); Lemma P19, a(−1/p) − a(−1) = −e₁⁷/(4e₂⁶); Step A at z = −1 and z = 0.3 + 0.7i and Step B against my series for s₀ and Δ: all ≤ 4·10⁻⁴⁰. Read: Lemmas P17–P19 (including the residue argument and the values of ℓ and P) and Steps A, B; no gap found. Not checked: Theorem 48 parts 3, 4 beyond (I4′) (they rest on v58–v63 and Theorems 20, 37, 38), and the remark on T(c).

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **proved, given …**, **verified** (exact power series to the stated order, or numerics; no proof), **derivation**, **classical** (a textbook identity, quoted from memory and checked here by power series), **literature (as read)**.

Notation of v59–v63, in the base p of v60: p = −t, Q = p², Π = (−t;t²)∞ = (p;Q)∞, (a;q)∞ and (a;q)ₙ as usual, e_k = (p^k;p^k)∞. In this base

  s₀ = −Σ_{M≥1} (−1)^M p^{M²} σ_M/(Q;Q)_M,  σ_M = Σ_{n=0}^{M−1} (−1)ⁿ p^{−n(n+1)/2},

  Δ = S[θ]/(Π·(Q;Q)∞),  S[θ] = −Σ_{j≥0} p^{2j²+3j+1} θ_j/((Q;Q)_j (1 − p^{2j+1})),  θ_j = Σ_{|n|≤j} (−1)ⁿ p^{−n²}.

(These are the definitions of v57, v59 with t = −p: εₙ·t^{−n(n+1)/2} = (−1)ⁿp^{−n(n+1)/2}, t^{m²} = (−1)^m p^{m²}, t^{−n²} = (−1)ⁿp^{−n²}.) μ, A, B are McIntosh's second-order functions; W = s₀ + Π·(¼μ(−t) − A(t)); Ω₀, W\*, G\*, G as in v58, v61.

For x, z ≠ 0 with z ∉ q^ℤ and xz ∉ q^ℤ:

  j(z;q) = (z;q)∞(q/z;q)∞(q;q)∞,  m(x, q, z) = −z·j(z;q)^{−1}·Σ_{r∈ℤ} (−1)^r q^{r(r+1)/2} z^r/(1 − x·z·q^r),

and

  𝔪(q) = m(1, q, −1) = [1 + 4·Σ_{n≥1} q^{n(n+1)/2}/(1 + qⁿ)] / (4·(−q;q)²∞(q;q)∞).

---

## 0. Summary

1. **Theorem 47 (proved; classical identities only).**

     s₀ − Δ = −Π·𝔪(−t) + 2·𝔪(t²)/Π² − ¼·Π⁶·(t²;t²)∞.

   Exact to order 300 as power series; each step of the proof to 30 digits.
2. **Theorem 48 (proved, given the Lambert series of μ; for parts 3, 4 also the literature of v58–v63).** 𝔪(q) = ½μ(q) − (q;q)⁵∞/(4(q²;q²)⁴∞) = ¼μ(q) − A(−q). So Theorem 47 is (I4′) of v62; (I4) of v59 holds; W = W\*, G = G\*, and

     N(τ) = G(R) − M(τ)·G(R̃),  G = ½𝔱·V₋ + ½W·V₊,  W = s₀ + (−R;R²)∞·(¼μ(−R) − A(R)),

   which is Observation S2 of v57 in the form of v58. All five identities of v59 are now proved.
3. **What Y is.** The function ¼μ(−t) − A(t) of v58 is the Appell–Lerch sum 𝔪(−t) = m(1, −t, −1). And W = Δ + 2𝔪(t²)/Π² − ¼Π⁶(t²;t²)∞.
4. **How the proof goes.** The partial sums σ_M and θ_j are values of Appell–Lerch sums at shifted arguments (Lemma P17). Summing over M and j with Euler's identities turns s₀ and Δ into Appell–Lerch sums plus values of one new function a(ζ) (Steps A, B). The function a is elliptic in ζ, and s₀ − Δ contains it only in the combination a(−1/p) − a(−1), in which its unknown constant cancels; the rest is the difference of two values of a Weierstrass-type function, which is φ(−p)⁴ by Jacobi's four-squares formula (Lemmas P18, P19).
5. **What the proof does not use.** No formula from the literature, no modular transformation, none of the results of v37–v63. In particular not (I3), not U₀, not the decomposition theorem of Hickerson and Mortenson.

---

## 1. Classical facts used

- **(E1), (E2) (Euler).** Σ_{M≥0} (−1)^M Q^{M(M−1)/2} y^M/(Q;Q)_M = (y;Q)∞ for all y; Σ_{i≥0} wⁱ/(Q;Q)ᵢ = 1/(w;Q)∞ for |w| < 1.
- **(J) (Jacobi's triple product).** j(z;q) = Σ_{r∈ℤ} (−1)^r q^{r(r−1)/2} z^r. Hence j(qz;q) = −z^{−1}·j(z;q), j(q^s·z;q) = (−1)^s q^{−s(s−1)/2} z^{−s}·j(z;q), and j(−1;q) = Σ_r q^{r(r+1)/2} = 2(−q;q)²∞(q;q)∞. From the definition: j(z;p) = j(z;Q)·j(zp;Q)·(p;p)∞/(Q;Q)²∞.
- **(F) (Jacobi's four-squares formula; classical).** φ(q)⁴ = 1 + 8·Σ_{n≥1} n·qⁿ/(1 + (−q)ⁿ), φ(q) = Σ_{n∈ℤ} q^{n²}. Expanding both sides as double series, Σ_{n≥1} n·qⁿ/(1 + (−q)ⁿ) = Σ_{m,l≥1} l·(−1)^{(l−1)(m+1)} q^{ml} = Σ_{m≥1} q^m/(1 + (−q)^m)². So φ(−p)⁴ = 1 + 8·Σ_{n≥1} (−1)ⁿpⁿ/(1 + pⁿ)² (checked to p³⁰⁰), and φ(−p) = (p;p)²∞/(p²;p²)∞.

**Properties of m (proved).** (m1) m(qx, q, z) = 1 − x·m(x, q, z). *Proof.* In the series for m(qx, q, z) replace r by r − 1; then m(qx,q,z) + x·m(x,q,z) = −z·j(z;q)^{−1}·Σ_r (−1)^r q^{r(r−1)/2} z^{r−1}·(−1 + x·z·q^r)/(1 − x·z·q^r) = z·j(z;q)^{−1}·z^{−1}·j(z;q) = 1 by (J). ∎ (m2) 𝔪(q) has the stated Lambert series: for z = −1, x = 1 the terms are q^{r(r+1)/2}/(1 + q^r); the terms r = n and r = −n are equal, the term r = 0 is ½, and j(−1;q) = 2(−q;q)²∞(q;q)∞.

## 2. The partial sums are Appell–Lerch values

**Lemma P17 (proved).**

1. For M ≥ 0 and z ∉ p^ℤ: m(p^M, p, z) = (−1)^M p^{M(M−1)/2}·[m(1, p, z) − σ_M].
2. m(p, Q, −1) = ½.
3. For j ≥ 0: θ_j = 2·(−1)^j p^{−j²}·m(p^{2j+1}, Q, −1).

*Proof.* 1. Induction on M with (m1): m(p^{M+1}) = 1 − p^M·m(p^M) = (−1)^{M+1} p^{M(M+1)/2}·[m(1) − σ_M − (−1)^M p^{−M(M+1)/2}], and σ_{M+1} = σ_M + (−1)^M p^{−M(M+1)/2}.

2. m(p, Q, −1) = j(−1;Q)^{−1}·Σ_r p^{r²+r}/(1 + p^{2r+1}). The terms r and −r−1 have the same numerator, and 1/(1 + p^{2r+1}) + 1/(1 + p^{−2r−1}) = 1. So the sum is ½·Σ_r Q^{r(r+1)/2} = ½·j(−1;Q).

3. Induction on j with (m1) in the base Q: m(Q^{j+1}p) = 1 − Q^j p·m(Q^j p) gives m(p^{2j+1}, Q, −1) = (−1)^j p^{j²}·[m(p, Q, −1) + Σ_{k=1}^{j} (−1)^k p^{−k²}] = ½(−1)^j p^{j²}·θ_j by part 2. ∎

## 3. The function a(ζ)

For ζ ∉ Q^ℤ ∪ p^{−1}Q^ℤ let

  𝒜(ζ) = Σ_{r∈ℤ} (−1)^r Q^{r(r+1)/2} ζ^r / ((1 − ζQ^r)·(ζpQ^r;Q)∞),  a(ζ) = −ζ·𝒜(ζ)/j(ζ;Q).

The series converges absolutely and locally uniformly: for r → +∞ by the factor Q^{r(r+1)/2}; for r = −k → −∞ because (ζpQ^{−k};Q)∞ = (ζpQ^{−k};Q)_k·(ζp;Q)∞ and |(ζpQ^{−k};Q)_k| ≥ c·|ζp|^k·|Q|^{−k(k+1)/2}, so the terms are O(|Q|^{k²}·C^k).

**Lemma P18 (proved).**

1. a(Qζ) = a(ζ).
2. a is meromorphic on ℂ\*, with poles of order at most 2 at the points of Q^ℤ, of order at most 1 at the points of p^{−1}Q^ℤ, and no others.
3. (1 − ζ)²·a(ζ) → −1/(Π·(Q;Q)³∞) for ζ → 1.

*Proof.* 1. Replacing r by r − 1 in 𝒜(Qζ) gives 𝒜(Qζ) = −(Qζ)^{−1}·𝒜(ζ); with j(Qζ;Q) = −ζ^{−1}·j(ζ;Q) the factors cancel.

2. The term r of 𝒜 has simple poles at ζ = Q^{−r} and at ζ = p^{−1}Q^{−r−i}, i ≥ 0. At a point Q^{−r₀} only the term r₀ is singular (p is not an integer power of Q). At a point p^{−1}Q^{−N} the terms r ≤ N have simple poles, and the series of the terms multiplied by (ζ − p^{−1}Q^{−N}) converges locally uniformly. So 𝒜 has at most simple poles, at Q^ℤ ∪ p^{−1}Q^ℤ. The zeros of j(ζ;Q) are simple and lie at Q^ℤ.

3. Near ζ = 1 the singular term of 𝒜 is 1/((1 − ζ)(ζp;Q)∞), and j(ζ;Q) = (1 − ζ)·(Qζ;Q)∞(Q/ζ;Q)∞(Q;Q)∞. ∎

Let

  L(ζ) = −Σ_{k≥0} ζQ^k/(1 − ζQ^k) + Σ_{k≥1} (Q^k/ζ)/(1 − Q^k/ζ),  P(ζ) = −Σ_{k≥0} ζQ^k/(1 − ζQ^k)² − Σ_{k≥1} (Q^k/ζ)/(1 − Q^k/ζ)²

(L = ζ·∂_ζ log j(ζ;Q), P = ζ·∂_ζ L). Comparing the series term by term: L(Qζ) = L(ζ) − 1, L(1/ζ) = 1 − L(ζ), P(Qζ) = P(ζ), P(1/ζ) = P(ζ). L has simple poles at Q^ℤ with (1 − ζ)·L(ζ) → −1 at ζ = 1; P has double poles at Q^ℤ with (1 − ζ)²·P(ζ) → −1. So ℓ(ζ) = L(ζ) − L(pζ) is Q-periodic with simple poles at Q^ℤ and at p^{−1}Q^ℤ.

**Lemma P19 (proved).** There are numbers C, β (depending on p only) with

  a(ζ) = C + P(ζ)/(Π·(Q;Q)³∞) + β·ℓ(ζ).

Consequently a(−1/p) − a(−1) = −φ(−p)⁴/(4Π·(Q;Q)³∞) = −e₁⁷/(4e₂⁶).

*Proof.* By Lemma P18, E = a − P/(Π(Q;Q)³∞) is Q-periodic with at most simple poles, at Q^ℤ ∪ p^{−1}Q^ℤ. Choose β so that F = E − β·ℓ has no pole at ζ = 1, hence none on Q^ℤ. In an annulus r|Q| < |ζ| < r the function F has at most one pole, a simple one. The integrals of F(ζ)dζ/ζ over the two boundary circles are equal by periodicity, so the residue at that pole is 0. Then F is holomorphic and Q-periodic on ℂ\*, so its Laurent coefficients satisfy fₙ(Qⁿ − 1) = 0, and F is constant.

Values. L(−1) = ½ and L(−1/p) = 1 − L(−p), so ℓ(−1/p) − ℓ(−1) = [L(−1/p) − L(−1)] − [L(−1) − L(−p)] = 0. P(−1/p) = P(−p), and from the series

  P(−1) = ¼ + 2·Σ_{k≥1} p^{2k}/(1 + p^{2k})²,  P(−p) = 2·Σ_{k≥0} p^{2k+1}/(1 + p^{2k+1})²,

so P(−p) − P(−1) = −¼·[1 + 8·Σ_{n≥1} (−1)ⁿpⁿ/(1 + pⁿ)²] = −¼φ(−p)⁴ by (F). Finally φ(−p)⁴ = e₁⁸/e₂⁴ and Π·(Q;Q)³∞ = e₁e₂². ∎

*Remark (verified, 30 digits; a short derivation).* β = S[1]/(Π²(Q;Q)²∞) = −𝔱/(Π³(Q;Q)²∞): the residue of a at ζ = 1/p is the sum S[1] of v59 (the terms r = −k of 𝒜 give −p^{2k²+3k+1}/((Q;Q)_k(1 − p^{2k+1})) each). The proof does not need β.

## 4. Theorem 47

**Theorem 47 (proved).** s₀ − Δ = −Π·𝔪(p) + 2·𝔪(p²)/Π² − e₁⁶/(4e₂⁵). (In the variable t: p = −t, p² = t², e₁⁶/e₂⁵ = Π⁶·(t²;t²)∞.)

*Proof.* **Step A: s₀ = −Π·m(1, p, z) + [a(z) + a(z/p)]/Π for every z ∉ p^ℤ.** By Lemma P17.1, −(−1)^M p^{M²}σ_M = p^{M(M+1)/2}·m(p^M, p, z) − (−1)^M p^{M²}·m(1, p, z). The numbers m(p^M, p, z) are bounded in M (inf_k |1 − zp^k| > 0), so both sums converge, and with Σ_M (−1)^M p^{M²}/(Q;Q)_M = Π ((E1) with y = p):

  s₀ = Σ_{M≥0} p^{M(M+1)/2}·m(p^M, p, z)/(Q;Q)_M − Π·m(1, p, z).

Insert the series for m(p^M, p, z). The double series over M ≥ 0, r ∈ ℤ converges absolutely. Put n = r + M; since M(M+1)/2 + (n−M)(n−M+1)/2 = n(n+1)/2 + M² − nM, the sum over M for fixed n is (E1) with y = p^{1−n}/z:

  Σ_M p^{M(M+1)/2}·m(p^M, p, z)/(Q;Q)_M = −z·j(z;p)^{−1}·Σ_{n∈ℤ} (−1)ⁿ p^{n(n+1)/2} zⁿ·(p^{1−n}/z;Q)∞/(1 − zpⁿ).

By the definition of j, (p^{1−n}/z;Q)∞ = j(zp^{n+1};Q)/((zp^{n+1};Q)∞(Q;Q)∞). For n = 2s − 1, (J) gives j(zQ^s;Q) = (−1)^s p^{−s²+s} z^{−s}·j(z;Q), and the term is −j(z;Q)·(Q;Q)∞^{−1}·(−1)^s p^{s²} z^{s−1}/((1 − zp^{2s−1})(zQ^s;Q)∞); the sum over s is −j(z;Q)·𝒜(z/p)/(z·(Q;Q)∞). For n = 2s, j(zpQ^s;Q) = (−1)^s p^{−s²} z^{−s}·j(zp;Q), and the term is j(zp;Q)·(Q;Q)∞^{−1}·(−1)^s p^{s²+s} z^s/((1 − zQ^s)(zpQ^s;Q)∞); the sum over s is j(zp;Q)·𝒜(z)/(Q;Q)∞. So

  Σ_M … = [−z·j(zp;Q)·𝒜(z) + j(z;Q)·𝒜(z/p)] / (j(z;p)·(Q;Q)∞) = [(Q;Q)∞/(p;p)∞]·[−z·𝒜(z)/j(z;Q) + 𝒜(z/p)/j(zp;Q)]

by the last relation of (J). The first term in the bracket is a(z). In the second, j(zp;Q) = j(Q·z/p;Q) = −(z/p)^{−1}·j(z/p;Q), so it is a(z/p). And (Q;Q)∞/(p;p)∞ = 1/Π.

**Step B: Δ = −2·m(1, Q, −1)/Π² + 2·a(−1)/Π.** By Lemma P17.3 and the series for m(p^{2j+1}, Q, −1),

  S[θ] = −2·j(−1;Q)^{−1}·Σ_{r∈ℤ} Q^{r(r+1)/2}·Σ_{j≥0} (−1)^j p^{j²+3j+1} / ((Q;Q)_j (1 − p^{2j+1})(1 + p^{2r+2j+1}))

(absolutely convergent). Let 𝒢(y) = Σ_{j≥0} (−1)^j p^{j²+3j+1}/((Q;Q)_j (1 − y·p^{2j+1})). For |yp| < 1 expand the last factor; the sum over j is (E1) with y replaced by Q^{i+2}, equal to (Q;Q)∞/(Q;Q)_{i+1}; then (E2) gives y·𝒢(y) = (Q;Q)∞·[1/(yp;Q)∞ − 1]. Both sides are meromorphic in y, so this holds for all y. With y = −Q^r and 1/((1 − u)(1 − yu)) = [1/(1 − u) − y/(1 − yu)]/(1 − y) the inner sum is [𝒢(1) − y·𝒢(y)]/(1 − y) = (Q;Q)∞·[1/Π − 1/(−pQ^r;Q)∞]/(1 + Q^r). So

  S[θ] = −2(Q;Q)∞·[m(1, Q, −1)/Π − j(−1;Q)^{−1}·𝒜(−1)] = −2(Q;Q)∞·[m(1, Q, −1)/Π − a(−1)],

and Δ = S[θ]/(Π·(Q;Q)∞).

**Conclusion.** Step A with z = −1 and Step B give s₀ − Δ = −Π·m(1, p, −1) + 2·m(1, Q, −1)/Π² + [a(−1/p) − a(−1)]/Π, and Lemma P19 gives the last term, −e₁⁷/(4e₂⁶Π) = −e₁⁶/(4e₂⁵). ∎

*Remark (how Step A was found; derivation, verified to 30 digits).* Let h_N(c) = Σ_m [N;m]_p c^m be the Rogers–Szegő polynomials and T(c) = Σ_{N≥1} p^{N(N+1)/2} h_{N−1}(c)/(p;p)_N. Then T(−1) = 𝔱/Π (v60) and T(1) = s₀/Π (v62), and the two recurrences of h_N give T(pc) = −c·T(c) + h(c)/Π − 1 with h(c) = Σ_a p^{a(a+1)/2} c^a/(Q;Q)_a, the function h of v60. This is the functional equation of an Appell–Lerch sum with a non-constant right side; T is its only solution without poles on ℂ\* (the solutions of the homogeneous equation are the constant multiples of 1/j(c;p)).

## 5. Consequences

**(AL) (literature (as read): arXiv:2112.13482; verified to q³⁰⁰ here and in v63; read from the page images on 30 Dec 2026, L30 item 4 and S18 (f): L. H. Sun, p. 15, unnumbered; earlier in print: Kang, Compos. Math. 145 (2009), (5.6) at w = −1; Lovejoy–Osburn credit the bilateral form to Andrews–Berndt, Lost Notebook II, Entry 12.2.1, not obtained).** μ(q) = [(q;q²)∞/(q²;q²)∞]·[1 + 4·Σ_{k≥1} q^{2k²+k}/(1 + q^{2k})].

**(G) (classical).** φ(−q)² = 1 + 4·Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2}/(1 + qⁿ) (checked to q³⁰⁰).

**Theorem 48.**

1. (proved, given (AL)) 𝔪(q) = ½μ(q) − (q;q)⁵∞/(4(q²;q²)⁴∞). Given also Andrews' relation μ(q) + 4A(−q) = (q;q)⁵∞/(q²;q²)⁴∞: 𝔪(q) = ¼μ(q) − A(−q).
2. (proved, given (AL)) (I4′) of v62: s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π².
3. (proved, given (AL), Andrews' relation, (K5) of v63) (I4) of v59: W − Δ = Ω₀, that is W = W\*.
4. (proved, given also Theorems 20, 37, 38 and (L1), (L3) of v58) G = G\*, and N(τ) = G(R) − M(τ)·G(R̃) with G = ½𝔱·V₋ + ½W·V₊: Observation S2 of v57 in the form of v58.

*Proof.* 1. With E = 1 + 4Σ_{k≥1} q^{2k²+k}/(1 + q^{2k}) (the terms with even n) the Lambert series of 4(−q;q)²∞(q;q)∞·𝔪(q) is 2E − [1 + 4Σ_{n≥1}(−1)ⁿq^{n(n+1)/2}/(1 + qⁿ)] = 2μ(q)·(q²;q²)²∞/(q;q)∞ − (q;q)⁴∞/(q²;q²)²∞ by (AL) and (G); divide by 4(−q;q)²∞(q;q)∞ = 4(q²;q²)²∞/(q;q)∞.

2. Insert part 1 in Theorem 47 at q = p and q = p². The terms Π·e₁⁵/(4e₂⁴) and −e₁⁶/(4e₂⁵) cancel, and e₂⁵/(2e₄⁴Π²) = ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π².

3. Corollary B.3 of v63.

4. Theorem 46 of v61 and part 3. ∎

**Corollary (proved, given (AL) and Andrews' relation).** The function of v58 is an Appell–Lerch sum: ¼μ(−t) − A(t) = 𝔪(−t) = m(1, −t, −1), so Ŷ(u) = R^{−1/8}·𝔪(−R). And W = s₀ + Π·𝔪(−t) = Δ + 2𝔪(t²)/Π² − ¼Π⁶(t²;t²)∞ (the second equality is Theorem 47, proved without the literature).

**What S2 rests on now.** Theorems 20, 37, 38 (own proofs) and five formulas from the literature: (L1), (L3) (the transformation laws of μ, A, B used in Lemma P13), (K5), Andrews' relation, (AL). A way to need fewer (not done): by Theorem 41 of v59 and Theorem 47, S2 is equivalent to one transformation law, with a Mordell integral, for the function 2𝔪(R²)/(−R;R²)²∞ − ¼(−R;R²)⁶∞(R²;R²)∞; this is a statement about the single Lambert series 𝔪 (derivation). Done in v65 (see §7 item 2).

## 6. Numerics

`psi_star/v64/al_proof.py`. Part a: exact integer power series to p³⁰⁰. Part b: 30 digits at p = 0.3, 0.25 + 0.2i, −0.35.

| statement | result |
|---|---|
| Theorem 47 (times 4, integer series) | equal to p³⁰⁰ |
| 4𝔪 = 2μ − (q;q)⁵/(q²;q²)⁴ = μ − 4A(−q); (AL); (G); (F) in the form used | equal to q³⁰⁰ |
| (I4′) of v62; (I4) of v59 (to p¹⁴⁹) | equal |
| Step A at z = −1 and z = 0.3 + 0.7i; its two intermediate steps | below 10⁻³⁰ |
| Step B; m(p, Q, −1) = ½; θ_j by Lemma P17.3 (j ≤ 4, numbers up to 10⁸) | below 10⁻³⁰; 10⁻³⁰; 10⁻²² |
| the closed form of 𝒢(y) at y = −Q^{−2} and y = 0.4 + 0.3i | below 10⁻³⁰ |
| Lemma P19: a(−1/p) − a(−1); a − αP − βℓ at three ζ, with β of the remark; L(−1); P(−p) − P(−1) | below 10⁻²⁹ |
| the remark of §4: T(pc) + c·T(c) = h(c)/Π − 1 at c = 1, −1, 0.7 − 1.3i | below 10⁻³⁰ |

## 7. Open items

1. An independent check of §2–§4 (the second instance has not seen this addendum).
2. S2 without the five literature formulas: the Mordell law for 𝔪 named at the end of §5. Done in v65: Theorem 49 there is the Mordell law for 𝔪 (proved with classical facts only), and Theorem 50 is S2 in the form of v58 given Theorems 20, 37, 38 and no formula from the literature.
3. Unchanged: (L) of v58 without the literature (Theorem 39); a canonical solution (the freedom G + s·V₊ of v61); ψ₁\*.
4. Not needed any more for S2, still open as statements about the literature: the position of (q⁸;q⁸)∞ in Kang's (2.5) (v63).

## Scripts

`psi_star/v64/al_proof.py [a b] [order]`, `run_log.txt` (complete output of `python3 al_proof.py 300`), `README.md`.
