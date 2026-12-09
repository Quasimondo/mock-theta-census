# Mock theta search: addendum v85 (the member y = q: at the sign twist it is a q-hypergeometric Maass form, and its other side is the termwise image with the theta series sent to 0)

Session of 1 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). Task: the member of the family that the work since v55 has not touched, y = q, which the modular group does not move (v84, open item 1). Result: this member is of a third kind. At z = −1 it is neither a mock theta function nor a false theta function: 𝒢(−1; q) = Σ (−1)ⁿq^{n(n+1)/2}(q;q)ₙ is the series F₁(1, 1; q) of Bringmann, Lovejoy and Rolen (2016), the positive half of a Maass waveform for the form 3X² − 5Y², of the type of σ(q) of Andrews, Dyson and Hickerson. Its other side is the negative half of the same waveform (numerical, nine roots of unity). And that negative half has a closed form of the kind this project produces: the termwise image at 1/q, which is a sum of tails, plus one half of a theta function that comes from sending a divergent bilateral theta series to 0. Bringmann, Lovejoy and Rolen ask for such a form and for the relation to q → 1/q; I found no answer in a short search. Nothing in sections 2 to 4 beyond the elementary statements is proved. Scripts and output are in `psi_star/v85/`.

**Independent check** (Claude Opus, 1 Dec 2026, `psi_star/v85/check_v85.py`, own code from the text; nothing from `member_q.py`; a spot check). Exact: the formula of Bringmann–Lovejoy–Rolen (Prop. 3.2 at k = ℓ = 1, as quoted in §0 item 2) equals 𝒢(−1; q) to q¹⁵⁰⁰. To q⁶⁰⁰⁰ the coefficients are at most 4 in absolute value, 55.8 % are zero, and the mean square is 0.792 (§0 quotes 6, 60 %, 0.80 to q⁴⁰⁰⁰⁰). P(Q) from its definition (the cone sum with Zwegers' weights) starts −½Q − Q² − ½Q³ − Q⁴ + ½Q⁵ − Q⁶ + Q⁷, as stated. Observation M2, with Hi, Tt from their definitions, holds exactly to Q⁶⁰. The boundary sum equals the product Q(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞ to Q¹²⁰. Numerically: the functional equation of §0 item 1 (10⁻²⁶). Observation M1 at h/k = 0, ½, ⅓, ¼: P(ζe^{−t}) at t = 0.008, 0.004, 0.002, extrapolated to t = 0, gives −1.0000, −3.0003, −4.011 − 1.736i, −2.013 − 3.013i, against −𝒢(−1; 1/ζ) = −1, −3, −4 − 1.732i, −2 − 3i. Agreement is to 3–4 digits, the accuracy of this crude extrapolation. Not checked: M1 at the other roots, M3, Theorem 86 and its lemma, the literature claims (BLR Theorem 1.1).

*Further check (Claude Opus, 9 Dec 2026, `psi_star/v85/check_further_v85.py`, own code; no integrals; 60 digits at Q = 0.3 + 0.2i and −0.25 + 0.35i, one branch of Q^{1/4}):* Theorem 86 (a), the coefficients of ζ^m for m ≤ 16 of ½[Hi(−ζ)𝒯°(ζ) + Hi(ζ)𝒯°(−ζ)] against those of Σ(−z)ⁿQ^{−n(n+1)}(Q;Q)ₙ (≤ 2·10⁻³⁹ relative); (b), both identities at two ζ (≤ 1.2·10⁻⁴⁰) and Θ(ζ) − cΘ(ζ′) = 1 formally; (c), with Θr on Λ = ±ζ₀Q^{ℤ/2} built from arbitrary values at ±ζ₀ by the relation, the equation of 𝒢 at q = 1/Q at eleven points of Λ, for a generic ζ₀ and for the lattice rule ζ₀ = 1 (≤ 5·10⁻⁴⁵); and the value Ĝ(−1) printed after the theorem. The proof of (c) was read. Observation M3 is Theorem 105 of v97, which my check of v97 tested at ζ = 1 for k = 1, 2, −2, and the leading term of Theorem 107 of v98, which my further check of v98 tested at ζ = 1 (k = 1, 2, −2) and ζ = −1 (k = 1). A slip of my own: the first run evaluated 𝒢(z/Q) two steps along Λ instead of one (ζ → ζQ^{−1/2} is one step), and compared the formal coefficients of Θ absolutely although they grow like |Q|^{−m²/4}; both corrected.

**Stress test (round 10)** (Claude Fable 5.2, 2 Dec 2026; report `docs/psi-star-stress-test-v10.md`): nothing violated. M1 holds at thirteen roots of unity to 10⁻⁸, Theorem 86 and the rule on the lattice |k| ≤ 6 to 10⁻⁴⁵ at 60 digits, M3 at three ζ to 2·10⁻⁵ (the extrapolation). The comparison with the text of Bringmann, Lovejoy and Rolen was not attempted. See also `addendum-v89.md` for the solutions off the lattice.

Labels: **proved** (a complete argument is written here; it has not been checked by anyone else), **verified** (numerics or exact series to the stated order), **literature** (quoted; read today from the arXiv text through a summarising tool, not from the journal), **from memory**.

Notation. (a;q)ₙ, (q)ₙ = (q;q)ₙ. The member:

  𝒢(z; q) = 𝔉(z, q; q) = Σ_{n≥0} zⁿ q^{n(n+1)/2} (q;q)ₙ  (|q| < 1).

The letter G of v58–v84 is the canonical solution of the pair and is not used here. On the other side the variable is Q = 1/q, |Q| < 1, and

  Hi(ζ) = Σ_{n≥0} (−ζ)ⁿ Q^{(n²+2n)/4}/(Q;Q)ₙ,  t_n = Σ_{j>n} (−1)ʲ Q^{j(j+1)/2}/(Q;Q)_j,  Tt(ζ) = Σ_{n≥0} ζⁿ Q^{−n(n+2)/4}·t_n.

Hi is the Nahm sum H(·; q) of Theorem 32 (v42) at 1/q; t_n are tails of Euler's series for (Q;Q)∞, t_n = O(Q^{(n+1)(n+2)/2}), so Tt is entire in ζ. Powers Q^{1/4} are taken with one fixed branch; all results contain only integer powers.

---

## 0. Summary

1. **The member (proved; §1).** 𝒢(z) = 1 + zq·𝒢(zq) − zq²·𝒢(zq²). At 1/q this is the equation (E_{B,s}) of v81 with s = −1, the case that Theorem 78 excludes: there is no series at z = ∞, so the q-Borel sums of v79–v84 do not exist for this member. The neighbour y = 1 is the trivial member 𝔉(z, 1; q) = 1, and 𝒢 is its derivative in y: 𝒢(z; q) = −z⁻¹·∂_y𝔉(z/q, y; q) at y = 1. In Theorem 32 the partial sums become T_n = Σ_{j≤n} 1/(q;q)_j, which grow linearly in n.
2. **z = −1 is a Maass waveform (literature, verified to q³⁰⁰⁰; §2).** 𝒢(−1; q) = F₁(1, 1; q) and −q·𝒢(−q; q) = F₃(1, 1; q) in the notation of Bringmann, Lovejoy and Rolen, by their definitions. Their Proposition 3.2 at k = ℓ = 1:

     𝒢(−1; q) = Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν} q^{(5n²+3n)/2 − (3ν²+ν)/2}·(1 − q^{2n+1}),

   and by their Theorem 1.1, q^{11/60}·𝒢(−1; q) is the series of positive Fourier coefficients of a Maass cusp form of eigenvalue ¼. With X = 10n + 3, Y = 6ν + 1 the exponent is (3X² − 5Y² − 22)/120. The coefficients behave accordingly: up to q⁴⁰⁰⁰⁰ they are at most 6 in absolute value, 60% are zero, and their mean square is 0.80. At z = 1 the coefficients grow (36062 at q³⁰⁰⁰); that point is not identified.
3. **The other side at z = −1 (Observation M1, verified).** Let

     P(Q) = Σ_{(n,ν)∈ℤ²} w·(−1)^{n+ν}·Q^{(3ν²+ν)/2 − (5n²+3n)/2},  w = 1 if |10n + 3| < |6ν + 1|, ½ if equal, 0 otherwise,

   = −½Q − Q² − ½Q³ − Q⁴ + ½Q⁵ − Q⁶ + Q⁷ + …. This is the negative half of the same indefinite theta series, with Zwegers' weights. At the roots of unity ζ = e^{2πih/k}, h/k = 0, 1/2, 1/3, 1/4, 1/5, 2/5, 1/6, 1/7, 3/8, the radial limit of P at ζ equals −𝒢(−1; 1/ζ) (the finite sum), to between 4 and 12 digits. So 𝒢(−1; 1/q) = −P(q) in the sense in which σ(1/q) = −σ\*(q). M1 is proved in v97 (Theorem 104 there).
4. **A closed form for the negative half (Observation M2, verified exactly to Q⁴⁰ and to 30 digits at complex Q).**

     P(Q) = ½[Hi(−1)·Tt(1) + Hi(1)·Tt(−1)] + ½·Q·(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞.

   The first term is the sum over the open cone |10n + 3| < |6ν + 1|; written out it is Σ_{m ≡ n (2)} Σ_{j>n} (−1)ʲ Q^{(m−n)(m+n+2)/4 + j(j+1)/2}/((Q)_m(Q)_j). The second term is the boundary of the cone: Q·Σ_{m∈ℤ} (Q^{15m²+7m} − Q^{15m²+13m+2}) = Q·(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞, a theta function of weight ½. M2 is proved in v96 (Theorem 103 there, in the form of M8 of v92), given the chain of results listed in v96 §4.
5. **Where the two terms come from (Theorem 86, proved; the rule, verified).** The termwise image at 1/q of Theorem 32 for this member splits into a convergent part, −½[Hi(−ζ)Tt(ζ) + Hi(ζ)Tt(−ζ)], and (Q;Q)∞ times a Nahm sum times the divergent partial theta series Θ(ζ) = Σ_{n≥0} ζⁿQ^{−n(n+2)/4}. Any function Θr with Θr(ζ) − ζQ^{−3/4}·Θr(ζQ^{−1/2}) = 1 in place of Θ gives a solution of the equation of item 1 at 1/q (Theorem 86). On the lattice z = −Qᵏ the rule "the bilateral theta series Σ_{n∈ℤ} ζⁿQ^{−n(n+2)/4} is 0 at ζ = ±1" fixes Θr(±1) = ∓½Q^{1/4} and with it all values. At z = −1 the result is −P, with the theta function of item 4 as the contribution of Θr. At z = −Qᵏ, k = −1, 0, 1, 2, the values agree at roots of unity with the member at 1/ζ (10⁻⁸ at ζ = 1, 10⁻⁶ at ζ = −1, 3·10⁻⁴ at ζ = e^{2πi/3}; Observation M3). M3 is proved in v97 (Theorem 105 there).
6. **What this says about the family.** The rule is the one of v57 ("the theta part is sent to 0"), and the convergent part is a sum of tails as 𝔱 and s₀ there. What is different: there is no mock partner and no free component in sight. The weight ½ on the boundary of Zwegers' cone and the value 0 of the divergent theta series are the same statement. The family 𝔉(z, y; q) now contains Ramanujan's mock theta functions of order 5 (y = −q, −q^{1/2}), their false theta partners on the other side, and a Maass waveform with its two halves (y = q).
7. **Not done.** The other side for general z, where Θr has to be an Appell–Lerch sum with a direction; the law of this member through the integrals (the limit c₀ → ½ of Theorem Y, where the factor has a pole and the dual series is the trivial member); proofs of M1 to M3; the point z = 1. The first two are taken up in v86 (Theorem 87 there for general z; the law is written out and tested, see §6 item 2), and v86 shows that z = 1 is not of the type of z = −1. The proofs of M1 to M3 are in v96 and v97 (Theorems 103 to 105 there).

---

## 1. The member y = q

**Proposition (proved).** For |q| < 1:

- (a) 𝒢(z) = 1 + zq·𝒢(zq) − zq²·𝒢(zq²).
- (b) For y ≠ 1: 𝔉(z, yq; q) = [𝔉(z/q, y; q) − 1]/(z(1 − y)); 𝔉(z, 1; q) = 1; hence 𝒢(z; q) = −z⁻¹·∂_y𝔉(z/q, y; q)|_{y=1}.
- (c) With H(ζ) = Σ ζⁿq^{n²/4}/(q)ₙ, T_n = Σ_{j=0}^{n} 1/(q)_j and 𝒯(ζ) = Σ ζⁿq^{n(n+2)/4}T_n: 𝒢(−ζ²) = ½[H(−ζ)𝒯(ζ) + H(ζ)𝒯(−ζ)].
- (d) The equation F(z) = 1 + (z/B)F(z/B) − (z/B²)F(z/B²), which is (a) at q = 1/B, has no solution of the form z⁻¹Σ_{n≥0} h_n z^{−n}.

*Proof.* (a) (q)ₙ = (q)_{n−1}(1 − qⁿ) and the shift n → n + 1. (b) (yq;q)ₙ = (y;q)_{n+1}/(1 − y) and Σ_{m≥1} z^{m−1}q^{m(m−1)/2}(y;q)_m = z⁻¹[𝔉(z/q, y; q) − 1]; (1;q)ₙ = 0 for n ≥ 1. (c) Theorem 32 (a) of v42 at y = q, where z = −ζ²y/q = −ζ², (ζy)ⁿq^{n(n−2)/4} = ζⁿq^{n(n+2)/4} and (q/y)ʲ = 1. (d) The constant term gives 0 = 1 + h₀ − h₀. ∎

*Remarks.*

1. **The orbit.** By Theorem 26 of v34, S acts by (a₀, κ, x) ↦ (a₀/x, κ/x, −1/x) for y = −q^{1/2}e^{2πiκ}. The points of order two are κ = 0, ½, x/2, ½ + x/2, that is y = −q^{1/2}, q^{1/2}, −q, q. The first three form one orbit of the modular group (S exchanges q^{1/2} and −q, T exchanges ±q^{1/2}); everything from v55 to v84 lives on it. The fourth is fixed by S up to the lattice shift y → yq, and by T. I read this off the statement of Theorem 26 and did not recompute it.
2. **The law is a limit.** In Theorem Y, y = q is c₀ = ½: the factor ν contains 1/(p·w̃; p²)∞ = 1/(1; p²)∞, a pole, and the dual series is 𝔉(−T, 1; p²) = 1. So the bracket of Theorem Y vanishes at c₀ = ½, and the law of 𝒢 is the first-order term: by (b) on the dual side it contains 𝒢 at the dual point (z, q) → (−p²T, p²), (−p⁴T, p²), and the derivative in c₀ of the kernel integral. I have not written this out or tested it here; v86 does, see §6 item 2.
3. **Resonance.** The q-Borel sums of Theorem 78 have h_n = −B^{−n(n+1)/2}/(−s;B)_{n+1}, which has a pole at s = −1 for every n. The series at z = 0, Σ (−z)ⁿQ^{−n(n+1)}(Q;Q)ₙ at q = 1/Q, exists and diverges; §4 sums it.

(Check: §5 line 1.)

---

## 2. The sign twist is a Maass waveform

**Literature.** K. Bringmann, J. Lovejoy, L. Rolen, *On some special families of q-hypergeometric Maass forms*, arXiv:1603.01783 (2016). They define, with polynomials H_n(k, ℓ; b; q) that are identically 1 for k = 1,

  F₁(k, ℓ; q) = Σ_{n≥0} (q)ₙ(−1)ⁿq^{n(n+1)/2}·H_n(k, ℓ; 0; q),  F₃(k, ℓ; q) = Σ_{n≥1} (q)_{n−1}(−1)ⁿq^{n(n+1)/2}·H_n(k, ℓ; 1; q).

- Their Theorem 1.1: for 1 ≤ ℓ ≤ k and j = 1, …, 4 there is a Maass cusp form G_{j,k,ℓ} of eigenvalue ¼ on a congruence subgroup whose series of positive coefficients is q^α·F_j(k, ℓ; q^d) (d = 1 for j = 1, 3).
- Their Proposition 3.2 (3.8): F₁(k, ℓ; q) = Σ_{n≥0} Σ_{|ν|≤n} (−1)^{n+ν} q^{(k+1)n² + kn + n(n+1)/2 − ((2k+1)ν² + (2k−2ℓ+1)ν)/2}·(1 − q^{2n+1}).
- For k = 1 they identify F₂(1, 1; q) and F₄(1, 1; q) with σ(q²)/2 and −σ\*(−q) of Andrews–Dyson–Hickerson and Cohen. For F₁(1, 1; q) they give no other name.
- Their Section 4 asks whether the series of negative coefficients of G_{j,k,ℓ} have q-hypergeometric representations and whether these are related to the F_j by q → q⁻¹, as σ and σ\* are; they report that they could not find Bailey pairs for it.

**Identification (by the definitions).** 𝒢(−1; q) = F₁(1, 1; q), and F₃(1, 1; q) = Σ_{m≥0} (q)_m(−1)^{m+1}q^{(m+1)(m+2)/2} = −q·𝒢(−q; q). By (a) of §1 the whole lattice 𝒢(−qᵏ; q) is spanned over ℤ[q, q⁻¹] by 1, F₁(1, 1; q) and F₃(1, 1; q).

**The form.** At k = ℓ = 1 the exponent is (5n² + 3n)/2 − (3ν² + ν)/2 = [3(10n + 3)² − 5(6ν + 1)²]/120 − 11/60. The two sectors n ≥ |ν| and n ≤ −|ν| − 1 (the second is the term with q^{2n+1}) together are the set |6ν + 1|·10 < |10n + 3|·6 of the lattice, with the sign (−1)^{n+ν} throughout:

  q^{11/60}·𝒢(−1; q) = Σ_{X ≡ 3 (10), Y ≡ 1 (6), 5|Y| < 3|X|} (−1)^{n+ν}·q^{(3X² − 5Y²)/120}  (X = 10n + 3, Y = 6ν + 1).

The region 5|Y| < 3|X| lies inside the cone 5Y² < 3X² where the form is positive. In the coordinates (n + 3/10, ν + 1/6) it is bounded by the lines through (1, −1) and (1, 1), and the automorph (n, ν) ↦ (4n + 3ν, 5n + 4ν) of 5n² − 3ν² maps the first to the second. The field is ℚ(√15).

**Verified.** The double sum equals the coefficients of Σ(−1)ⁿq^{n(n+1)/2}(q)ₙ to q³⁰⁰⁰ (`member_q.py` part 2; to q⁵⁰⁰⁰ in the session). 𝒢(−1; q) = 1 − q + q² + q³ − q⁴ − q⁵ + q⁷ + q⁸ − 2q¹¹ + q¹⁵ + ….

| | max \|coefficient\| | share of zeros | mean square |
|---|---|---|---|
| z = −1, up to q¹⁰⁰⁰ | 3 | 0.50 | 0.81 |
| z = −1, up to q⁴⁰⁰⁰⁰ | 6 | 0.60 | 0.80 |
| z = 1, up to q¹⁰⁰, q¹⁰⁰⁰, q³⁰⁰⁰ | 6, 264, 36062 | | |

(The row to q⁴⁰⁰⁰⁰ is from the session; the script goes to q³⁰⁰⁰, where the maximum at z = −1 is 4.) The first two rows are what the coefficients of a Hecke L-series of a real quadratic field do (bounded mean square, zeros of density tending to 1 slowly). The third is growth of the order e^{c√N} with c ≈ 0.19; I have not looked for what 𝒢(1; q) is.

---

## 3. The other side at z = −1

**The candidate.** Zwegers' indefinite theta function Φ_{a,b}, as quoted in Section 2 of Bringmann–Lovejoy–Rolen, has two halves: over the vectors r with Q(r) > 0 the weight ½(1 − sgn(B(r, c₁)B(r, c₂))), and over those with Q(r) < 0 the same with c₁^⊥, c₂^⊥; both with the phase e(B(r, b)). For the form of §2 the first half is the sum over |6ν + 1|·10 < |10n + 3|·6, bounded by the lines through (1, ±1) in the coordinates (n + 3/10, ν + 1/6). The second half is then bounded by the two orthogonal lines, 5(n + 3/10) = ±3(ν + 1/6):

  P(Q) = Σ_{(n,ν)∈ℤ²} w(n, ν)·(−1)^{n+ν}·Q^{(3ν²+ν)/2 − (5n²+3n)/2},  w = 1, ½, 0 for |10n + 3| <, =, > |6ν + 1|.

Unlike in the first half, lattice points lie on the boundary: |10n + 3| = |6ν + 1| = t for every t ≡ ±7, ±13 modulo 30, one point each, with the sign + for t ≡ ±7 and − for t ≡ ±13, and the exponent (t² + 11)/60. So 2P has integer coefficients:

  2P = −Q − 2Q² − Q³ − 2Q⁴ + Q⁵ − 2Q⁶ + 2Q⁷ + Q⁹ + 4Q¹¹ − 2Q¹² + 2Q¹³ + 2Q¹⁴ + ….

**Observation M1 (verified here; proved at every root of unity, given Theorem 104 of v97, which is this statement).** For ζ = e^{2πih/k}: lim_{ε→0} P(ζe^{−ε}) = −𝒢(−1; 1/ζ), where the right side is the finite sum Σ_n (−1)ⁿζ^{−n(n+1)/2}(1/ζ; 1/ζ)ₙ.

| h/k | lim 2P (extrapolated) | −2𝒢(−1; 1/ζ) | difference |
|---|---|---|---|
| 0/1 | −1.99998817 | −2 | 1·10⁻⁵ |
| 1/2 | −5.99996124 | −6 | 4·10⁻⁵ |
| 1/3 | −7.99994524 − 3.46408168i | −8 − 3.46410162i | 6·10⁻⁵ |
| 1/4 | −3.99996602 − 5.99996602i | −4 − 6i | 5·10⁻⁵ |
| 1/5 | 1.94427191 − 0.72654253i | 1.94427191 − 0.72654253i | 1·10⁻¹² |
| 2/5 | −15.9441596 − 3.0776621i | −15.9442719 − 3.0776835i | 1·10⁻⁴ |
| 1/6 | 0.0000125 + 10.3922338i | 10.3923048i | 7·10⁻⁵ |
| 1/7 | −11.8628518 + 15.3419704i | −11.8629367 + 15.3420768i | 1·10⁻⁴ |
| 3/8 | −18.5856426 − 9.4141540i | −18.5857864 − 9.4142136i | 2·10⁻⁴ |

(Session values, extrapolated from ε = 1/(k²m), m = 20, …, 112; `member_q.py` part 3 repeats seven of the rows with m ≤ 80, to 10⁻³.) The accuracy is that of the extrapolation; the limits are approached like a + bε + ….

*Remarks.* For σ this is Cohen's relation σ(q) = −σ\*(q⁻¹) at roots of unity. For a Maass cusp form in general the agreement of the two halves at the rationals is, from memory, part of the theory of Lewis and Zagier and of Li, Ngo and Rhoades; I have not checked a statement that covers this case, nor that P is the negative half of the form G_{1,1,1} of Bringmann–Lovejoy–Rolen as they normalise it. Here M1 is a numerical observation. It is proved in v97 (Theorem 104 there): it holds for both forms and at every root of unity, with non-tangential limits, and needs only the period function of v95.

---

## 4. The termwise image, and a closed form for P

**Theorem 86 (proved).** Let 0 < |Q| < 1 and Hi, t_n, Tt as in the notation.

- (a) (The image of Theorem 32.) As formal power series in ζ, with Θ(ζ) = Σ_{n≥0} ζⁿQ^{−n(n+2)/4} and z = −ζ²:

    Σ_{n≥0} (−z)ⁿ Q^{−n(n+1)}(Q;Q)ₙ = ½[Hi(−ζ)·𝒯°(ζ) + Hi(ζ)·𝒯°(−ζ)],  𝒯°(ζ) = (Q;Q)∞·Θ(ζ) − Tt(ζ).

  The left side is 𝒢(z; q) at q = 1/Q, term by term.
- (b) Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ) = 2 and Tt(ζ) − c·Tt(ζ′) = (Q;Q)∞ − Hi(ζ′), with ζ′ = ζQ^{−1/2}, c = ζQ^{−3/4}. Formally, Θ(ζ) − c·Θ(ζ′) = 1.
- (c) Let Λ ⊂ ℂ^× be closed under ζ → −ζ and ζ → ζQ^{−1/2}, and let Θr: Λ → ℂ satisfy Θr(ζ) − c·Θr(ζ′) = 1. Put 𝒯̂ = (Q;Q)∞·Θr − Tt and

    Ĝ(z) = ½[Hi(−ζ)·𝒯̂(ζ) + Hi(ζ)·𝒯̂(−ζ)],  z = −ζ².

  Then Ĝ(z) = 1 + (z/Q)·Ĝ(z/Q) − (z/Q²)·Ĝ(z/Q²) for ζ ∈ Λ: Ĝ solves the equation of 𝒢 at q = 1/Q.

*Proof.* (a) The proof of Theorem 32 (a) compares the coefficients of ζ^{2n}; each is an identity between finitely many rational functions of q^{1/4}, so it holds at q = 1/Q. There H(ζ; 1/Q) = Σ ζⁿQ^{−n²/4}(−1)ⁿQ^{n(n+1)/2}/(Q)ₙ = Hi(ζ), and T_n(1/Q) = Σ_{j≤n} (−1)ʲQ^{j(j+1)/2}/(Q)_j = (Q;Q)∞ − t_n by Euler's identity Σ_{j≥0} (−1)ʲQ^{j(j+1)/2}/(Q)_j = (Q;Q)∞; and ζⁿq^{n(n+2)/4} becomes ζⁿQ^{−n(n+2)/4}.

(b) The first identity is Theorem 32 (c) at −ζ, because Hi(ζ) = H(−ζQ^{1/2}; Q), Hi(−ζ′) = H(ζ; Q), Hi(ζ′) = H(−ζ; Q). For the second: c·Tt(ζ′) = Σ_{m≥1} ζ^mQ^{−m(m+2)/4}·t_{m−1}, so Tt(ζ) − c·Tt(ζ′) = t₀ + Σ_{m≥1} ζ^mQ^{−m(m+2)/4}(t_m − t_{m−1}) = t₀ − Σ_{m≥1} (−ζ)^mQ^{m²/4}/(Q)_m = t₀ + 1 − H(−ζ; Q), and t₀ = (Q;Q)∞ − 1. The same shift of the index gives Θ(ζ) − cΘ(ζ′) = 1.

(c) By (b), 𝒯̂(ζ) − c·𝒯̂(ζ′) = Hi(ζ′). Insert c·𝒯̂(±ζ′) from this (note c(−ζ) = −c) into c·Hi(ζ)·Ĝ(z/Q):

  Hi(ζ′)·Ĝ(z) + c·Hi(ζ)·Ĝ(z/Q) = ½𝒯̂(ζ)·[Hi(ζ)Hi(−ζ′) + Hi(ζ′)Hi(−ζ)] = 𝒯̂(ζ),

the terms with 𝒯̂(−ζ) and with Hi(ζ′)Hi(−ζ′) cancel. Write this at ζ and at ζ′ (with c′ = ζ′Q^{−3/4}, ζ′′ = ζ/Q) and subtract c times the second from the first:

  Hi(ζ′)·Ĝ(z) + c·[Hi(ζ) − Hi(ζ′′)]·Ĝ(z/Q) − c·c′·Hi(ζ′)·Ĝ(z/Q²) = Hi(ζ′).

Now Hi(ζ) − Hi(ζ′′) = ζQ^{−1/4}·Hi(ζ′) (the relation H(x) − H(xQ) = xQ^{1/4}H(xQ^{1/2}) of v42 at x = −ζQ^{−1/2}), so c·[Hi(ζ) − Hi(ζ′′)] = ζ²Q⁻¹·Hi(ζ′), and c·c′ = ζ²Q⁻². Hence Hi(ζ′) times the claimed equation vanishes; so does Hi(−ζ′) times it (the equation is even in ζ); and Hi(ζ′), Hi(−ζ′) are not both 0 by the first identity of (b). ∎

**The rule on the lattice.** Take Λ = ±Q^{ℤ/2}, that is z = −Qᵏ. The bilateral series Σ_{n∈ℤ} ζⁿQ^{−n(n+2)/4} equals Θ(ζ) + ζ⁻¹Q^{1/4} + ζ⁻²Θ(1/ζ) (the exponent is symmetric under n → −2 − n). Setting it to 0 at ζ = ±1 gives

  Θr(1) = −½Q^{1/4},  Θr(−1) = +½Q^{1/4},

and Θr(ζQ^{±1/2}) from Θr(ζ) − c·Θr(ζ′) = 1. The bilateral series satisfies the homogeneous relation, so the rule is consistent along the lattice. Call the result Ĝ. At z = −1:

  Ĝ(−1) = −½[Hi(−1)Tt(1) + Hi(1)Tt(−1)] − ¼Q^{1/4}(Q;Q)∞·[Hi(−1) − Hi(1)] = −½[Hi(−1)Tt(1) + Hi(1)Tt(−1)] − ½(Q;Q)∞·Σ_{k≥1} Q^{k²}/(Q;Q)_{2k−1}.

**Observation M2 (verified here; (i) proved, given Theorem 103 of v96, Theorem 94 of v92 and (ii); in (ii) the equality of the series with the theta series is Theorem 118 of v107, and the product form is classical, from memory).**

- (i) ½[Hi(−1)Tt(1) + Hi(1)Tt(−1)] = Σ_{|10n+3| < |6ν+1|} (−1)^{n+ν}Q^{(3ν²+ν)/2 − (5n²+3n)/2}, the open cone of §3. Exactly, as series, to Q⁴⁰; numerically at Q = 0.21 + 0.13i and −0.3 + 0.25i to 10⁻³¹.
- (ii) (Q;Q)∞·Σ_{k≥1} Q^{k²}/(Q;Q)_{2k−1} = Q·(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞ = Q·Σ_{m∈ℤ} (Q^{15m²+7m} − Q^{15m²+13m+2}), the boundary series of §3. The first equality is one of Rogers' identities of modulus 20 (from memory: Σ q^{n²+2n}/(q)_{2n+1} = 1/((q;q²)∞(q⁸, q¹²; q²⁰)∞)); both to 10⁻³¹ at the two Q.

So Ĝ(−1) = −P: the rule gives the negative half of §3, and

  P(Q) = ½[Hi(−1)·Tt(1) + Hi(1)·Tt(−1)] + ½Q·(Q²;Q²)∞/(Q⁸, Q¹²; Q²⁰)∞.

The weight ½ of the boundary points in Zwegers' formula is the ½ of "half of the bilateral series".

**Observation M3 (verified here; proved for every k, given Theorem 105 of v97, which is this statement).** At the roots of unity the radial limits of Ĝ(−Qᵏ) equal the member at q = 1/ζ, z = −q^{−k} (finite sums), for k = −1, 0, 1, 2:

| ζ | ε down to | digits used | largest difference |
|---|---|---|---|
| 1 | 1/224 | 360 | 4·10⁻⁸ |
| −1 | 1/640 | 954 | 2·10⁻⁶ |
| e^{2πi/3} | 1/720 | 1068 | 3·10⁻⁴ |

The four targets are different numbers at ζ = −1 (−1, 3, −1, 3) and at e^{2πi/3} (1 + 1.73i, 4 + 1.73i, −2 − 3.46i, 1 + 1.73i). The sums of tails lose about π²/(3ε·log 10) digits near the circle, hence the working precision. Since both sides satisfy the same three-term relation in k, two values of k at each root carry the information.

*Remarks.*

1. **The same rule as for the sign twist of the fixed point.** In v57 the other side of the pair was the termwise image with the theta part sent to 0 and the false theta part to its mock partner. Here the image has a convergent part (sums of tails, as 𝔱 and s₀) and (Q;Q)∞ times a divergent theta part, and the latter is sent to 0 in the sense above; nothing else is needed.
2. **General z.** For ζ off the lattice the relation Θr(ζ) − ζQ^{−3/4}Θr(ζQ^{−1/2}) = 1 is the first-order equation of an Appell–Lerch sum (from memory: m(qx, q, z) = 1 − x·m(x, q, z)), and the q-Borel sums of the divergent partial theta series in a direction are such sums. So what replaces the sums of v79–v84 for this member is: the divergent series at z = 0 is summed, only its theta part needs a direction, and its sums are Appell–Lerch sums. Which direction, or which mean, continues the rule of the lattice is not examined here. v86 answers it (Theorem 87 there): Θr is an Appell–Lerch sum with a direction, and the rule holds for all z for the means over a direction and its inverse. On the lattice the solutions of the equation form a family with two constants, Θr(1) and Θr(−1); the rule fixes both, and M1, M3 say that it fixes them correctly.
3. **Freedom.** For the mock members the law left a free component E(Z)·s^h and a growth condition removed it. Here I have not looked at the law at all. If the theory of Maass cusp forms applies as for σ, the other side at the lattice points is determined by the waveform, without a choice.
4. **The question of Bringmann, Lovejoy and Rolen.** For k = 1, item (i) and (ii) are a q-hypergeometric representation of the negative coefficients belonging to F₁(1, 1; q) (a triple sum plus a product), and Theorem 86 with the rule is a relation to q → q⁻¹: the positive half at 1/q, summed term by term, with the divergent theta series set to 0. For F₃(1, 1; q) = −q·𝒢(−q; q) the same rule gives Ĝ(−1/Q). Both rest on M1 to M3, which are numerical here and are proved in v96 (M2, given the chain of v96 §4) and v97 (M1, M3). Whether the same works for their k ≥ 2, where the polynomials H_n are not 1, is open; those series are not in the family 𝔉.

---

## 5. Numerics (`psi_star/v85/run_log.txt`; `run_log_long.txt` for the last two rows of M3)

| line | statement | result |
|---|---|---|
| 1 | §1 (a), (b), (c) at q = 0.21 + 0.13i | ≤ 4·10⁻³¹ |
| 2 | Proposition 3.2 of Bringmann–Lovejoy–Rolen at k = ℓ = 1 against Σ(−1)ⁿq^{n(n+1)/2}(q)ₙ | equal to q³⁰⁰⁰ |
| 2 | coefficient statistics to q³⁰⁰⁰ | z = −1: max 4, zeros 0.54, mean square 0.79; z = 1: max 36062 |
| 3 | M1 at h/k = 0, 1/2, 1/3, 1/4, 1/5, 2/5, 1/6 (m ≤ 80) | ≤ 1·10⁻³ (1/5: 2·10⁻¹⁰) |
| 4 | M2 (i) as series to Q⁴⁰; (i), (ii) and P + Ĝ(−1) at two complex Q | equal; ≤ 2·10⁻³¹ |
| 5 | Theorem 86 (c) on the lattice, k = −2 … 3; (b) | ≤ 2·10⁻²⁶; ≤ 5·10⁻³¹ |
| 5 | M3 at ζ = 1 (ε ≥ 1/224) and ζ = −1 (ε ≥ 1/320) | 4·10⁻⁸; 2·10⁻⁴ |
| long | M3 at ζ = −1 (ε ≥ 1/640), e^{2πi/3} (ε ≥ 1/720) | 2·10⁻⁶; 3·10⁻⁴ |

---

## 6. Open items

1. Proofs. M2 (i) is an identity between a Hecke-type double sum over an open cone and a bilinear form in Nahm sums and sums of tails; the methods of v60, v61 (Wronskians of sums with partial theta weights) or Bailey pairs should apply. M1 needs the identification of P with the negative half of the Maass form and the two-sided statement for cusp forms. M3 then follows from M1 at two lattice points and Theorem 86. Done in v92, v93, v96 and v97. v92: the triple sum of M2 (i) is a double sum, ½[Hi(−ζ)Tt(ζ) + Hi(ζ)Tt(−ζ)] = −(Q;Q)∞·Σ_{b≥a≥1} ζ^{2(a−1)}Q^{ab}/(Q;Q)_{a+b−1} (Theorem 94 there, proved), and Ĝ(−1) = ½(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1}. So M2 is equivalent to P = −½(Q;Q)∞·Σ_{a,b≥1} Q^{ab}/(Q;Q)_{a+b−1} (Observation M8 there), which holds exactly to Q⁵⁹⁹⁹; v92 §5 says what stood in the way of a proof. v93: the lattice point k = −1 gives the cone sum of the coset X = 10n + 1 in the same way (Observation M9 there, exact to Q³⁰⁰⁰), and M1 to M3 are put on one route: the law of the integrals on the lattice is a period relation with at most one solution, and the two cone sums satisfy it if and only if M2 holds (Corollary 2 there). This is the two-sided statement for cusp forms asked for here; v93 does not prove it. v96: M2 is proved (Theorem 103 there, in the form of M8 of v92), given the chain of results listed in v96 §4: Zwegers' theorem as quoted by Bringmann, Lovejoy and Rolen, the argument of Lewis and Zagier for a vector of Maass forms, and the laws of the state integrals above and below the axis. v97: M1 and M3 are proved (Theorems 104, 105 there). M1 holds for both forms and at every root of unity, with non-tangential limits, and needs only the period function of v95; M3 holds for every k and follows from M1, Theorem 103 of v96 and the three-term relation.
2. The law of 𝒢 through the integrals: the limit c₀ → ½ of Theorem Y (§1 Remark 2), above and below the axis. It would say whether the rule of §4 is what the integrals give, as it was for the mock members, and what happens off the lattice. Done in v86: the law is written out and tested. On the lattice the Ĝ of §4 satisfies it; off the lattice there are three solutions, which the modular group permutes, and no single other side is established.
3. General z: the Appell–Lerch sums that replace Θr, and their direction. Done in v86 (Theorem 87 there): Θr is an Appell–Lerch sum with a direction, and the rule of §4 holds for all z for the means over a direction and its inverse.
4. 𝒢(1; q) = Σ q^{n(n+1)/2}(q)ₙ, whose coefficients grow. The lattice z = qᵏ. Taken up in v86: z = 1 is not of the type of z = −1.
5. A check of the literature after 2016 for the question of §2, and of the statements quoted there against the published paper.
6. The other points of order two were one orbit. The points of order three (y = −q^{1/2}e^{2πi/3} and its orbit) are untouched.
7. An independent check.

## Scripts

`psi_star/v85/member_q.py` (3 minutes; `long` adds the roots of order 2, 3, 4 at 1000 digits and more, about 40 minutes), `run_log.txt` (complete output of the short run), `run_log_long.txt` (the lines of the long runs, produced in the session by the same class `Side` with the same parameters, before the option `long` was added to the script), `README.md`.
