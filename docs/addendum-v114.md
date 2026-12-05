# Mock theta search: addendum v114 (the second solution of the recurrence of v113: the one that is a power series in 1/y; the difference of the two solutions is a theta quotient, so the homogeneous part of the series in Q becomes modular and everything else is one double sum, which is not identified)

Session of 3 Dec 2026, night (Claude Fable 5.2 with Mario Klingemann). Mario Klingemann asked about the idea of v113 §3 item 5: is the second particular solution of the recurrence ℱ(y) = (1 − p) + p(1 + yp)·ℱ(yp²), with the value −(1 − p)ν(p) at y = 1, defined anywhere in the project, and what fixes it on the second orbit of y ↦ yp². It was not defined: before this addendum it existed only as one unverified line in the handoff note of v113. It is defined here by a condition, not by initial values (Lemma P95), and the consequence for the remainder of Lemma P94 is worked out. The modular combinations ν(p) + ν(−p) and φ(p) + 2ψ(p) appear as hoped. The remainder does not become a known function: it becomes one double sum.

**Independent check** (Claude Opus, 4 Dec 2026, `psi_star/v114/check_v113_114.py`, one script for v113, v114, own code from the text; nothing from the scripts there; exact Laurent series in p with integer coefficients). Lemma P95: ℱ̃ from its definition at y = 1, 1/p, p against −(1 − p)ν(p), −(1 − p)(φ(p) − 1), −(1 − p)φ(p)/(2p); (iii) ℱ − ℱ̃ = (1 − p)j(−yp²; p²)/((p; p²)∞(−p/y; p²)∞) at y = 1, 1/p, −1, −1/p; the two product forms of ν(p) + ν(−p) and φ(p) + 2ψ(p); (iv) G(ε) = α_εℋ(ε) + β_εℋ(ε/p) + G′(ε) with G′ the double sum, ε = ±1; all exactly to p²⁸⁰. The first coefficients of G′(±1) agree with §0 item 4. Not checked: the uniqueness in (i), (ii), and the failed attempts listed in open item 2.

Labels: **proved**, **verified** (exact power series to p²⁰⁰), **literature (read)**, **from memory**.

Notation of v113: p = Q^{1/2}; ℱ(y) = Σ_{r≥0} y^r p^{r²+r}/(p³; p²)_r; w_s = p^{s(s+1)/2}/(p²; p²)_s; G(ε) = Σ_s w_s·ℱ(εp^{−s}) (ε = ±1), with S₊ = G(1), S₋ = −G(−1) the two series in Q of the correction of v111; α_ε, β_ε the single sums of Lemma P94. j(x; q) = (x; q)∞(q/x; q)∞(q; q)∞. Third order mock theta functions ν, ψ as in v113 and φ(q) = Σ_{n≥0} q^{n²}/(−q²; q²)_n (**literature (read):** arXiv:1208.1330, arXiv:2202.03329). Here |p| < 1 is a complex number where functions of y are concerned.

---

## 0. Summary

1. **The second solution (Lemma P95 (i), (ii); proved).** The recurrence has exactly one solution that is meromorphic for y ≠ 0 and tends to 0 as y → ∞:

     ℱ̃(y) = −(1 − p)·Σ_{k≥1} y^{−k} p^{k(k−1)}/(−p/y; p²)_k.

   It is a function of y, so it is fixed on every orbit: ℱ̃(1) = −(1 − p)·ν(p), ℱ̃(1/p) = −(1 − p)·(φ(p) − 1), ℱ̃(p) = −(1 − p)·φ(p)/(2p). Its poles are at y = −p^{2i+1}, i ≥ 0. (ℱ itself is the one solution that is entire in y.)
2. **The difference is a theta quotient (Lemma P95 (iii); proved).**

     ℱ(y) − ℱ̃(y) = (1 − p)·j(−yp²; p²)/((p; p²)∞·(−p/y; p²)∞).

   At y = 1 and y = 1/p this is ν(p) + ν(−p) = 2(−p²; p²)∞²(p²; p²)∞/(p²; p⁴)∞ and φ(p) + 2ψ(p) = (−p; p²)∞²(p²; p²)∞/((p; p²)∞(−p²; p²)∞). At y = −1 it vanishes: ℱ(−1) = ℱ̃(−1). At y = −1/p it is (1 − p)(p; p²)∞.
3. **The series in Q in this normalisation (Lemma P95 (iv); proved).** With ℋ = ℱ − ℱ̃ and G′(ε) = Σ_s w_s·ℱ̃(εp^{−s}):

     G(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p) + G′(ε),
     G′(ε) = −(1 − p)·Σ_{s≥0, k≥1} ε^k p^{s(s+1)/2 + sk + k(k−1)}/((p²; p²)_s·(−εp^{s+1}; p²)_k).

   With Observation M21 the first two terms are modular: products of modulus 28 in p times theta quotients. In particular S₋ = −(1 − p)(p; p²)∞·β₋ − G′(−1).
4. **The new remainders (verified, first coefficients).** G′(1) = −1 + 2p − 4p² + 5p³ − 4p⁴ + 3p⁵ − 6p⁶ + 8p⁷ − … and G′(−1) = 1 − p³ + 2p⁴ − 3p⁵ + 4p⁶ − 4p⁷ + …, with alternating signs and slow growth (130 and 272 in absolute value at p⁴³). Not identified. The old remainder is γ₊ = G′(1) + (1 − p)[α₊ν(p) + β₊(φ(p) − 1)].
5. **Assessment.** The change of normalisation does what was hoped for the homogeneous part and nothing for the rest. It gives a cleaner statement: S_± is modular plus one explicit double sum G′(±1), instead of mock theta functions with modular coefficients plus a sum of polynomials. Whether G′(±1) is a known function I do not know. By Corollary 11 of v115 (a derivation from the growth measured there) it is not a modular form, a mock modular form or a false theta function; see open item 2 (corrected 4 Dec 2026). For the remainders of k = 2 the same move meets an obstacle (§2 item 3).

---

## 1. Lemma P95

**Lemma P95 (proved).**

- (i) ℱ̃ of §0 item 1 converges for y ≠ 0 outside the points −p^{2i+1} (i ≥ 0), where it has at most simple poles, satisfies ℱ̃(y) = (1 − p) + p(1 + yp)·ℱ̃(yp²), and tends to 0 as y → ∞.
- (ii) ℱ̃(1) = −(1 − p)·ν(p), ℱ̃(1/p) = −(1 − p)·(φ(p) − 1), ℱ̃(p) = −(1 − p)·φ(p)/(2p), ℱ̃(−1/p) = −(1 − p)·((p; p²)∞ − 1).
- (iii) ℱ(y) − ℱ̃(y) = (1 − p)·j(−yp²; p²)/((p; p²)∞(−p/y; p²)∞) for all y ≠ 0. ℱ̃ is the only solution of the recurrence that is meromorphic on y ≠ 0 with poles at most on finitely many orbits and tends to 0 as y → ∞ along |y| = |p|^{−2n}R for a suitable R.
- (iv) G(ε) = α_ε·ℋ(ε) + β_ε·ℋ(ε/p) + G′(ε) as formal power series in p, with ℋ = ℱ − ℱ̃ and G′ as in §0 item 3.

*Proof.* (i) Replace y by y/p² in the recurrence: a solution satisfies f(y) = (f(y/p²) − (1 − p))/(p + y). Iterating k times gives f(y) = −(1 − p)·Σ_{m=1}^{k} Π_{i<m} (p + yp^{−2i})⁻¹ + f(yp^{−2k})·Π_{i<k} (p + yp^{−2i})⁻¹, and Π_{i<m} (p + yp^{−2i})⁻¹ = y^{−m}p^{m(m−1)}/(−p/y; p²)_m. The series of these terms converges (the terms are of size |p|^{m²}|y|^{−m}), its sum is ℱ̃, and by construction it satisfies the recurrence. Each term is O(1/y) for y → ∞. The factor (−p/y; p²)_m vanishes exactly at y = −p^{2i+1}, i < m, to first order.

(ii) At y = 1: Σ_{k≥1} p^{k(k−1)}/(−p; p²)_k = Σ_{n≥0} p^{n²+n}/(−p; p²)_{n+1} = ν(p). At y = 1/p: Σ_{k≥1} p^{k²}/(−p²; p²)_k = φ(p) − 1. At y = p: (−1; p²)_k = 2(−p²; p²)_{k−1}, and the sum is (2p)⁻¹Σ_{n≥0} p^{n²}/(−p²; p²)_n. At y = −1/p: Σ_{k≥1} (−1)^k p^{k²}/(p²; p²)_k = (p; p²)∞ − 1 by Euler's identity Σ_k z^k q^{k(k−1)/2}/(q)_k = (−z; q)∞ with q = p², z = −p.

(iii) Let T(y) = j(−yp²; p²)/(−p/y; p²)∞. From j(xp²; p²) = −x⁻¹j(x; p²) and (−1/(yp); p²)∞ = (1 + 1/(yp))(−p/y; p²)∞ one gets T(yp²) = T(y)/(p(1 + yp)): T solves the homogeneous recurrence. T has simple zeros at y = −p^{2n}, n ∈ ℤ, and simple poles at y = −p^{2i+1}, i ≥ 0. ℋ = ℱ − ℱ̃ solves the homogeneous recurrence too; it is holomorphic on y ≠ 0 except for at most simple poles at y = −p^{2i+1}, i ≥ 0, because ℱ is entire. So ℋ/T is invariant under y ↦ yp², and its only possible poles are simple ones on the single orbit −p^{2ℤ}. A function on the elliptic curve ℂ\*/p^{2ℤ} with at most one simple pole is constant. The constant is found at y = −1/p: ℱ(−1/p) = 1 − p (Lemma P94 (iv)) and (ii) give ℋ(−1/p) = (1 − p)(p; p²)∞, while T(−1/p) = j(p; p²)/(p²; p²)∞ = (p; p²)∞². The special values: j(−p²; p²) = 2(−p²; p²)∞²(p²; p²)∞, j(−p; p²) = (−p; p²)∞²(p²; p²)∞, j(p²; p²) = 0. Uniqueness: two solutions as described differ by c(y)·T(y) with c invariant under y ↦ yp²; on the circles |y| = |p|^{−2n}R that avoid the zeros and poles, |T| grows like a theta function while c takes the same values on each circle, so the difference tends to 0 only if c = 0.

(iv) ℋ_s = ℋ(εp^{−s}) satisfies ℋ_{s+2} = (p + εp^{−s})ℋ_s, so ℋ_{2l} = a_lℋ₀ and ℋ_{2l+1} = b_lℋ₁ with the a_l, b_l of the proof of Lemma P94, and Σ_s w_sℋ_s = α_εℋ(ε) + β_εℋ(ε/p). For s ≥ 0 the value ℱ̃(εp^{−s}) = −(1 − p)Σ_{k≥1} ε^k p^{sk+k(k−1)}/(−εp^{s+1}; p²)_k is a power series in p (for ε = −1 the factors 1 − p^{s+1+2i} do not vanish identically), and the double sum converges formally because the exponent grows with s + k. ∎

*Remarks.*

1. **The two classical identities** in §0 item 2 are known (**from memory**: they are among Ramanujan's and Watson's relations for the third order functions; not looked up). Here they come out of one function of y, at the two points y = 1 and y = 1/p.
2. **The false theta function.** By Observation M21, ℱ(−1) = (1 − p)Σ (−1)ʲp^{j(3j+2)}(1 + p^{2j+1}). By (iii) it is also ℱ̃(−1) = −(1 − p)Σ_{k≥1} (−1)^k p^{k(k−1)}/(p; p²)_k: the two solutions agree at y = −1.

---

## 2. What this says

1. **The question asked.** A second solution cannot be fixed by its value at y = 1 alone; the recurrence leaves the orbit of y = p free. The condition "a power series in 1/y", equivalently "tends to 0 at infinity", fixes it everywhere. It is the mirror image of the condition that defines ℱ ("a power series in y").
2. **The remainder.** In the normalisation of v113 the non-modular part of S₊ was (1 − p)[α₊ν(−p) + β₊(1 + 2ψ(p))] + γ₊, three pieces of two kinds. Now it is the single double sum G′(1). That is a simpler object to study. Its quadratic form is k² + ks + s²/2, the form of v113 with the opposite sign of the mixed term, and its denominators are not of Nahm's type: the second Pochhammer symbol depends on s. I do not recognise it.
3. **The remainders of k = 2.** There the role of ℱ is played by the solutions of u(z) = 1 + (z/Q)u(z/Q) − (z/Q²)u(z/Q²), whose values on the lattice are the u_j. The mirror condition would be a solution that is a power series in 1/z. There is none: with u = Σ_{n≥0} c_n z^{−n} the coefficient of z gives c₀ = 0 and the constant term gives c₀ = 1. This is the resonance of the member y = q that v89 treats by a regularisation. So the move of this addendum does not carry over to (†) as it stands; whether a regularised version does, I have not examined.

---

## 3. Numerics

`psi_star/v114/second.py`, exact power series in p to p²⁰⁰ (python-flint): the recurrence for ℱ̃ at six points; the values of (ii); the formula of (iii) at y = 1, 1/p, −1, −1/p and the two classical identities; the decomposition (iv) for ε = ±1 with G computed from its double sum; 44 coefficients of G′(±1). All hold.

---

## 4. Open

1. (†) of v108.
2. The double sums G′(±1).

   **Tried on G′(±1) without success** (added 3 Dec 2026, the same night, items 4 to 6 on 4 Dec 2026; `psi_star/v114/tried.py`, log `run_log_tried.txt`). Recorded so that these are not tried again.

   1. *Parity.* After L. Wang, *Parity of coefficients of mock theta functions* (J. Number Theory 229 (2021) 53–99; passed on by Mario Klingemann; **literature (read)**: it lists the 44 classical mock theta functions and shows that 21 of them have odd coefficients only at sparse, explicitly known places). G′(1) ≡ G′(−1) modulo 2, and 218 of their first 420 coefficients are odd: not sparse. For the 7497 products G′(1)·(p; p)∞^{e₁}(p³; p³)∞^{e₃}(p⁵; p⁵)∞^{e₅}(p⁷; p⁷)∞^{e₇} with |e₁| ≤ 8, |e₃|, |e₅| ≤ 3, |e₇| ≤ 4 the least number of odd coefficients among the first 420 is 174 (a random series has about 210). So G′(±1) is not one of the 21 functions, nor such a product times one of them. Not covered: products of modulus 28 like α₊ of v113, which are not of this form.
   2. *A linear search.* G′(1) and G′(−1) are not in the span of the 220 series m·c·g with m ∈ {1, α₊, α₋, β₊, β₋} (v113), c ∈ {1, 1 − p}, and g = 1 or one of the seven third order mock theta functions f, φ, ψ, χ, ω, ν, ρ at p, −p or p² (series to p⁵²⁰, rank modulo a prime; the positive control G(1) − G′(1), which is in the span by Lemma P95, is found). Other orders and other products were not tried.
   3. *A contiguous relation.* A note by another model proposed the function K(x) = Σ_{k≥1} x^k q^{k(k−1)/2}/(−px; q)_k (q = p²) and a relation between K and a second series L. K(x) = −ℱ̃(1/x)/(1 − p), the correct termwise identity is (1 + px)·a_{k+1}(x) = x·a_k(qx) (the note had an extra factor q^k), and L(x) = 1 + K(qx). So the relation is K(x) = x(1 + K(qx))/(1 + px), the recurrence of Lemma P95 in the variable x = 1/y. It gives no equation for the single values G′(±1): these are values of a function of two variables that satisfies a q-difference system (the first-order equation of K and the three-term equation of the weights w_s), and a value at one point satisfies no finite equation of its own.

   4. *A screen for a Hecke-type form* (4 Dec 2026; `psi_star/v114/screen.py`, log `run_log_screen.txt`). A Hecke-type double sum divided by a product has a numerator with small bounded coefficients. G′(±1) was multiplied by eta products (p^d; p^d)∞^e: d = 1, 2, 4, 7, 14, 28 (6615 products, with and without the factor 1/(1 − p)) and d = 1, 2, 4, 8 in a wider range (12600 products), to p⁴⁰⁰. No product gives bounded coefficients. One multiplier stands out in all cases: m = (p²; p²)∞³/((p; p)∞(p⁴; p⁴)∞). The largest coefficients of G′(1) on the four blocks of a hundred exponents are 3673, 276492, 7854726, 166904225; those of m·G′(1) are 14, 31, 103, 194 (for G′(−1): 10, 24, 59, 204). So m removes almost all of the growth but not all of it: G′(±1) is not a Hecke-type sum over one of these products, and what remains after m grows slowly. Not covered: products of modulus 28 that are not eta products (like α₊ of v113), sums of two Hecke-type sums, numerators of rank three.

   5. *The fit, and why none of this can work* (4 Dec 2026; `docs/addendum-v115.md`, `psi_star/v115/`). The fit was run: no combination of M·G′(±1), M·G′(±1)/(1 − p), for ten multipliers M, lies in any of 1308 families of Hecke-type double sums or 220 families of Appell–Lerch sums (to p⁹⁰⁰; both controls found). The reason is the growth: along tilted rays at p = −1 the sums G′(±1), and the full series S_±, grow like exp(Cl₂(π/3)·sin|α|/(2|t|)), with the volume of the ideal tetrahedron as an imaginary exponent (Observation M22, measured to four digits). No modular form, mock modular form or false theta function grows like that, so G′(±1) are not of the kind that items 1, 2, 4 looked for (Corollary 11 of v115, a derivation from the measured law). The multiplier m of item 4 is explained there: at the roots of unity of odd order G′ grows with the exponent 3/10 and m removes 1/4.

   6. *Two leads from another model, assessed after v115* (4 Dec 2026; notes passed on by Mario Klingemann; I did not read the two papers, their content is as quoted in the notes). (a) A Bailey transformation quoted from L.-J. Hao and L.-L. Xu, *New parameterized mock theta functions and Hecke-type double sums* (2025), with the denominator (−aq; q²)_{n+1}, applied to the inner sum Σ_{k} ε^k p^{sk+k(k−1)}/(−εp^{s+1}; p²)_k with a = εp^s. As written in the note the sequence β is wrong: the factor to be compensated is (εp^{s+1}; p)_{2k}, not (p; p)_{2k}, and the quoted formula has n + 1 factors in the denominator where the inner sum has k. More to the point: for a fixed s the inner sum is known. By Lemma P95 and the recurrence it is ν(p), φ(p), a false theta function or the product (p; p²)∞, with Laurent polynomials as coefficients, plus a Laurent polynomial. A Hecke-type form of it adds nothing, and the sum over s cannot become an indefinite theta series divided by a modular form, by Corollary 11 of v115. (b) J. Lovejoy and R. Osburn, *Mixed mock modular q-series* (2013): mixed mock modular forms are in the class that Corollary 11 excludes. Mock modular forms of higher depth are not covered by the Lemma of v28 as it is written; I expect the same bound for them, and this is not written down. Where Bailey pairs can still help: proofs of the product formulas of Observation M21 of v113, which are single sums of Slater's type.

   Not to be tried again, given v115: Hecke-type forms through Bailey pairs, fits to indefinite quadratic forms, mock theta functions of other orders in the linear search.

3. A regularised second solution for the equation of k = 1 (§2 item 3).
4. Independent check of v109 to v114.

---

## 5. Scripts

`psi_star/v114/`: `second.py` (log `run_log.txt`; about a minute); `README.md`.
