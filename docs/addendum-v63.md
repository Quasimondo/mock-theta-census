# Mock theta search: addendum v63 (a literature search for the identity (I4), open at the time and proved in v64; the identity (B) proved from the literature; the identity with the function U₀)

Session of 30 Nov 2026 (Claude Fable 5.2 with Mario Klingemann). Task: search the literature for the identity (I4′) of `addendum-v62.md`, open at the time (proved in v64), for the identity (B) of v62, and for sums of the kind of s₀ and S[θ]. Result: (B) follows from a published relation and is now proved, given that relation. No source was found for (I4′) or for the two sums. The search gave a shorter form of that identity, (I4″) below, with the eighth-order function U₀ in place of μ. Scripts and output are in `psi_star/v63/`.

**Independent check** (Claude Opus, 30 Nov 2026, `psi_star/v64/check_v62_64.py`, own code: the series s₀, S[θ], μ, A, B in the original variable t and definitions of v57, v59 from my own `psi_star/v59/check_v59.py`, B to order 601; eta quotients, U₀, U₁, the Lambert series, j, m and a(ζ) implemented here from the text; nothing from `psi_star/v57`–`v64`; a spot check). Exact to q³⁰⁰ or t³⁰⁰: (K5) with (q⁸;q⁸)∞ in the numerator (true) and in the denominator (false), so the correction of Summary 2 is confirmed; B_e(x) = (x²;x²)⁵∞/(x;x)⁴∞; Proposition B; U₀ − 2U₁ = μ and U₀ + 2U₁ = e₂⁸/(e₁³e₄⁴) (with my own series for U₀, U₁ typed in from the notation); (I4″). Not checked: the Appell–Lerch forms of §2 other than through v64, the formulas of §3.

Labels: **proved**, **proved, given …**, **verified** (exact power series to the stated order, or numerics; no proof), **literature (as read)**: a formula taken from a paper through an automated page reader, and then checked by power series or numerically here; the papers' proofs were not checked.

Notation of v59–v62: variable t; Π = (−t;t²)∞; s₀ the tail series with the signs ε; S[θ]; Δ = S[θ]/(Π·(t²;t²)∞); Ω₀ = [μ(t²) − 4A(−t²) − 4t·B_o(t)]/(4Π²); W = s₀ + Π·(¼μ(−t) − A(t)); μ, A, B McIntosh's second-order functions, B(x) = B_e(x²) + x·B_o(x²). In this addendum e_k = (q^k;q^k)∞ (in §2: in the variable t), φ(q) = Σ_{n∈ℤ} q^{n²}, ψ(q) = Σ_{n≥0} q^{n(n+1)/2}, and

  U₀(q) = Σ_{n≥0} q^{n²}(−q;q²)ₙ/(−q⁴;q⁴)ₙ,  U₁(q) = Σ_{n≥0} q^{(n+1)²}(−q;q²)ₙ/(−q²;q⁴)ₙ₊₁

are the eighth-order mock theta functions of Gordon and McIntosh.

---

## 0. Summary

1. **(B) is a consequence of a published relation (proved, given (K5) and Andrews' relation).** Gordon and McIntosh's relation (K5): μ(q⁴) + 2q·B(q) = e₂e₄³e₈/(e₁²e₁₆²), with two classical theta identities, gives

     μ(t²) + 2t·B_o(t) = ½(−t;t²)⁸∞(t²;t²)∞ + ½(t²;t⁴)⁵∞(t⁴;t⁴)∞,

   and with μ(q) + 4A(−q) = (q;q²)⁵∞(q²;q²)∞ this is (B) of v62. So the function B can be removed from the proved solution of Theorem 46: Ω₀ = μ(t²)/Π² − ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π² − ¼Π⁶(t²;t²)∞, and the equivalence of (I4) and (I4′) no longer rests on a power-series check.
2. **A correction to a formula as read.** In Kang's paper [K], as the page reader returned it, the factor (q⁸;q⁸)∞ of (K5) stands in the denominator. The power series require it in the numerator (exact to q³⁰⁰). Whether this is a misprint or a reading error was not settled; the Gordon–McIntosh survey itself was not read. *[Settled 30 Dec 2026, L30 item 3, from the page image: Kang's (2.5), p. 89, has (q⁸;q⁸)∞ in the numerator. It was a reading error of the page reader; there is no misprint.]*
3. **The identity with U₀ (verified to t³⁰⁰ here; proved in v64, given the Lambert series of μ; equivalent to (I4′) given μ = 2U₀ − e₂⁸/(e₁³e₄⁴)).**

     (I4″)  s₀ − Δ = 2·U₀(t²)/Π² − Π·U₀(−t) − (t;t)²∞(t⁴;t⁴)¹⁰∞/((t²;t²)⁷∞(t⁸;t⁸)⁴∞).

   Two of the three theta terms of (I4′) cancel. In the notation of Hickerson and Mortenson, U₀(q) = 2m(−q, q⁴, −1), so the right side is two Appell–Lerch sums, one with base t⁸ and one with base t⁴, plus one theta quotient. (I4″) is proved in v64, given the Lambert series of μ (see §5 item 1).
4. **Not found.** No paper in the results contains (I4′), (I4″), the sum s₀ in its form with Galois numbers, or a sum of the kind of S[θ] (weights that are partial sums of a theta series with negative exponents, and the factor 1/(1 + t^{2k+1})).
5. **Access.** Seven searches and five page fetches of four pages; every fetch returned text (arXiv PDF and HTML, ar5iv, koreascience.kr), and one long page was read only in its first sixth. One arXiv abstract page had been refused earlier in the session. The Gordon–McIntosh survey and the Hickerson–Mortenson paper [HM] were not read; their formulas are known here only as quoted in [K], [CLY], [M2].

---

## 1. The identity (B)

**(K5) (literature (as read): Gordon–McIntosh, survey, eq. (5.2), as cited in [K, (2.5)]; corrected as in Summary 2; verified to q³⁰⁰).**

  μ(q⁴) + 2q·B(q) = E(q),  E = e₂·e₄³·e₈/(e₁²·e₁₆²).

**Proposition B (proved, given (K5)).** μ(t²) + 2t·B_o(t) = ½(−t;t²)⁸∞(t²;t²)∞ + ½(t²;t⁴)⁵∞(t⁴;t⁴)∞, and B_e(x) = (x²;x²)⁵∞/(x;x)⁴∞.

*Proof.* Classical: φ(q) = e₂⁵/(e₁²e₄²) and ψ(q) = e₂²/e₁ (Jacobi's triple product). Splitting the sum for φ(q) by the parity of n gives φ(q) = φ(q⁴) + 2q·ψ(q⁸). So

  1/e₁² = φ(q)·e₄²/e₂⁵ = e₈⁵/(e₂⁵e₁₆²) + 2q·e₄²e₁₆²/(e₂⁵e₈),

and E(q) = e₄³e₈⁶/(e₂⁴e₁₆⁴) + 2q·e₄⁵/e₂⁴, the first term even in q and the second odd. Since μ(q⁴) is even, the odd part of (K5) is 2q·B_e(q²) = 2q·e₄⁵/e₂⁴, which is the second statement. The even part is μ(q⁴) + 2q²·B_o(q²) = e₄³e₈⁶/(e₂⁴e₁₆⁴). Put t = q² and write e_k in the variable t:

  μ(t²) + 2t·B_o(t) = e₂³e₄⁶/(e₁⁴e₈⁴) = (e₂⁵/e₄⁴)·φ(t²)²/φ(−t)²,

with φ(t²) = e₄⁵/(e₂²e₈²) and φ(−t) = e₁²/e₂. The substitution a = u + v, b = u − v in Σ_{a+b even} q^{a²+b²} gives φ(q)² + φ(−q)² = 2φ(q²)². So

  μ(t²) + 2t·B_o(t) = ½(e₂⁵/e₄⁴)·[φ(t)²/φ(−t)² + 1] = ½·e₂¹⁷/(e₁⁸e₄⁸) + ½·e₂⁵/e₄⁴,

and (−t;t²)∞ = e₂²/(e₁e₄), (t²;t⁴)∞ = e₂/e₄. ∎

**Corollary B (proved, given (K5) and Andrews' relation μ(q) + 4A(−q) = (q;q²)⁵∞(q²;q²)∞).**

1. (B) of v62: 4t·B_o(t) = (−t;t²)⁸∞(t²;t²)∞ − μ(t²) + 4A(−t²).
2. Ω₀ = μ(t²)/Π² − ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π² − ¼Π⁶(t²;t²)∞.
3. (I4) of v59 is equivalent to (I4′) of v62.

*Proof.* Andrews' relation at q = t² is 4A(−t²) = (t²;t⁴)⁵∞(t⁴;t⁴)∞ − μ(t²); insert it in the Proposition for 1, and 1 in the definition of Ω₀ for 2. For 3: Andrews' relation at q = −t gives Π·(¼μ(−t) − A(t)) = ½Π·μ(−t) − ¼Π⁶(t²;t²)∞; then (I4), W − Δ = Ω₀, reads s₀ − Δ = μ(t²)/Π² − ½Π·μ(−t) − ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π². ∎

The second statement of the Proposition is [K, (2.7)]. A second route to (B), not used: the 2-dissection of B in [GN] (as read: q·B(q) = −U₀(q⁴) + e₈⁶e₁₆/(e₂²e₄²e₃₂²) + q·e₄⁵/e₂⁴; verified to q³⁰⁰) with μ = 2U₀ − e₂⁸/(e₁³e₄⁴).

## 2. The open identity with U₀

**Relations (verified to q³⁰⁰).** U₀ − 2U₁ = μ (McIntosh; from memory) and U₀ + 2U₁ = e₂⁸/(e₁³e₄⁴); so μ = 2U₀ − e₂⁸/(e₁³e₄⁴). The last relation is also the difference of the Appell–Lerch forms of μ and U₀ below (literature (as read)).

**(I4″) (verified to t³⁰⁰ here; proved in v64, given the Lambert series of μ).** s₀ − Δ = 2·U₀(t²)/Π² − Π·U₀(−t) − e₁²e₄¹⁰/(e₂⁷e₈⁴). Proved in v64, given the Lambert series of μ (see §5 item 1).

*Equivalence with (I4′), given the relation for μ.* At q = t² the theta term of μ is e₄⁸/(e₂³e₈⁴). At q = −t, with (−t;−t)∞ = e₂³/(e₁e₄), it is e₁³e₄³/(e₂·e₄⁴) = e₁³/(e₂e₄). So ½Π·[theta term of μ(−t)] = ½·e₁²e₂/e₄², and this equals ½(t²;t⁴)⁵∞(t⁴;t⁴)∞/Π² = ½(e₂⁵/e₄⁴)(e₁²e₄²/e₂⁴). The two cancel in (I4′), and the term left is −e₄⁸/(e₂³e₈⁴Π²) = −e₁²e₄¹⁰/(e₂⁷e₈⁴). ∎

In the same way W = s₀ + Π·U₀(−t) − ½e₁²e₂/e₄² − ¼Π⁶e₂ and Ω₀ = 2U₀(t²)/Π² − e₁²e₄¹⁰/(e₂⁷e₈⁴) − ½e₁²e₂/e₄² − ¼Π⁶e₂ (given (K5), Andrews' relation and the relation for μ).

**Appell–Lerch forms (literature (as read): [HM] as quoted in [CLY], [M2]; each verified to 30 digits at three q).** With j(z;q) = (z;q)∞(q/z;q)∞(q;q)∞ and m(x,q,z) = −z·j(z;q)^{−1}·Σ_{r∈ℤ} (−1)^r q^{r(r+1)/2} z^r/(1 − x·z·q^r):

  A(q) = −m(q, q⁴, q²),  B(q) = −q^{−1}·m(1, q⁴, q³),  μ(q) = 4m(−q, q⁴, −1) − e₂⁸/(e₁³e₄⁴),  U₀(q) = 2m(−q, q⁴, −1),  U₁(q) = −m(−q, q⁴, −q²).

So U₀(q) = Σ_{r∈ℤ} q^{2r(r+1)}/(1 − q^{4r+1}) / ((−q⁴;q⁴)²∞(q⁴;q⁴)∞), and (I4″) says that s₀ − Δ is 4m(−t², t⁸, −1)/Π² − 2Π·m(t, t⁴, −1) minus a theta quotient. The two Appell–Lerch sums have different bases; this is the statement of v62 §3 that s₀ − Δ has two shadows.

## 3. Other formulas read, and how they fit

- **A second series for μ (literature (as read): arXiv:2112.13482; verified to q³⁰⁰).** μ(q) = 2·(q;q²)∞/(q²;q²)∞·Σ_{n∈ℤ} q^{2n²+n}/(1 + q^{2n}).
- **μ at 1/q (literature (as read): [K, (4.3)]; verified to q³⁰⁰).** Replacing q by 1/q term by term in μ gives Σ q^{2n}(q;q²)ₙ/(−q²;q²)ₙ², and this equals 2S₁(q) − [(q;q²)∞/(−q²;q²)²∞]·S₃(q), S₁ = Σ_{n≥0}(−1)ⁿq^{n(n+1)/2}, S₃ = Σ_{n≥0} q^{n(3n+2)}(1 − q^{2n+1}). The formulas of [K] for A and B at 1/q, as read, are not the term-by-term images of the series for A and B used here (first coefficients differ); such images depend on the series chosen, and this was not followed up.
- **The sparse series of Corollary H of v58.** Σ εₙQ^{n(n+1)/2} = S₁(−Q). In [K] and in [M2] the same partial theta functions appear as the "dual" side of second-order functions (Mortenson's rule: m(x,q,z) corresponds to Σ_{r≥0}(−1)^r x^r q^{−r(r+1)/2}). Corollary H is a statement about the solution of the transformation law below the axis; a term-by-term statement is not claimed here.
- **Hikami's integral (search result only).** A formula of Hikami expresses ∫e^{−αx²}/cosh(αx)dx through two functions h₁, h₂, and Gordon and McIntosh identified h₁ with the odd part of B. This matches Lemma P13 of v59, where μ(½;τ) is written with B_o.
- **Proof method of [GN].** Their dissections are proved by a decomposition theorem of [HM] for m(x,q,z) and identities between eta quotients checked by computer on Γ₁(32).

## 4. Numerics

`psi_star/v63/lit_check.py`; exact integer power series to q³⁰⁰ (statements with B_o: to t¹⁴⁹); part b at q = 0.3, 0.2 + 0.35i, −0.4 + 0.1i with 30 digits.

| statement | result |
|---|---|
| (K5) with e₈ in the numerator | equal to q³⁰⁰ |
| (K5) with e₈ in the denominator (as read) | not equal (first run of the session, not in the script) |
| B_e(x) = (x²;x²)⁵/(x;x)⁴; the two theta identities; the product forms of φ, ψ | equal to q³⁰⁰ |
| (B) of v62; the closed form of Ω₀ | equal to t¹⁴⁹ |
| U₀ − 2U₁ = μ; U₀ + 2U₁ = e₂⁸/(e₁³e₄⁴); the dissection of B of [GN] | equal to q³⁰⁰ |
| Andrews' relation; the second series for μ; μ at 1/q | equal to q³⁰⁰ |
| (I4″); (I4′) | equal to t³⁰⁰ |
| Appell–Lerch forms of A, B, μ, U₀, U₁ | differences below 10⁻³⁰ |

## 5. Open items

1. (I4″). A possible route, not tried here: find an Appell–Lerch form of the left side. The sum s₀ in its form with Galois numbers has the factors 1/(1 − p^{N+1}), S[θ] has 1/(1 + t^{2k+1}), and the series for U₀ above has 1/(1 − q^{4r+1}). Done in v64: the Appell–Lerch form of the left side exists (Theorem 47 there) and proves (I4′), hence (I4″), given the Lambert series of μ. The route does not use U₀ or the calculus of Hickerson and Mortenson.
2. *[Second half done 30 Dec 2026, L30 item 3: numerator, as printed in Kang. The survey itself is behind a paywall and was not read.]* Read (K5) at its source (Gordon–McIntosh, survey, §5) and settle the position of (q⁸;q⁸)∞ in [K, (2.5)].
3. Unchanged from v62: (L), (L1), (L3) without the literature; a canonical solution; ψ₁\*.

## References (as read; arXiv numbers and URLs as returned by the searches)

- [K] S.-Y. Kang, Quantum modularity of mock theta functions of order 2, Korean J. Math. 25 (2017), 87–97. https://koreascience.kr/article/JAKO201713647763446.pdf
- [GN] F. Garvan, H. Nath, 2- and 3-dissections of second-, sixth-, and eighth-order mock theta functions, arXiv:2603.24646.
- [CLY] X. Cai, E. H. Liu, O. X. M. Yao, Some identities on the second order mock theta functions, arXiv:2601.01848.
- [M2] E. Mortenson, On the dual nature of partial theta functions and Appell–Lerch sums, arXiv:1208.6316; On Ramanujan's lost notebook and new tenth-order like identities for second-, sixth-, and eighth-order mock theta functions, arXiv:2209.13472 (the series and Appell–Lerch forms of U₀, U₁).
- [HM] D. Hickerson, E. Mortenson, Hecke-type double sums, Appell–Lerch sums, and mock theta functions I, arXiv:1208.1421 (not read; quoted in [CLY], [M2]).
- R. J. McIntosh, Second order mock theta functions, Canad. Math. Bull. 50 (2007), 284–290 (search result only). B. Gordon, R. J. McIntosh, A survey of classical mock theta functions, 2012 (not read).

## Scripts

`psi_star/v63/lit_check.py [a b] [order]`, `run_log.txt` (complete output of `python3 lit_check.py 300`), `README.md`.
