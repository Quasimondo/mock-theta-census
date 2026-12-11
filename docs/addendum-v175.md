# Mock theta search: addendum v175 (the class of d1151 at the roots of even order, finished: the contiguity relations make every member of weight d + e ≤ 0 an explicit Laurent polynomial times d1151 plus fifth-order functions; so all leading constants Ξ_{d,e}(ζ) are explicit multiples of Ξ_{0,0}(ζ), which is never 0 and has a closed form in ℚ(ζ, 2^{1/N}); d1151 has the exponent 1/24 at every root of even order; the zeros of the constants are explained; and d1243 at q = −1 is t/4 times d1151, with the exponent 1/24, which was the last of the 24 functions without saddle volume)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v174.md`. Task: open item 2 of v174 and open items 2, 3 of v171: the zeros of Ξ, the order t at a zero, d1243 at q = −1.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v175/check_v175.py`, own code from the text; nothing from `constants.py`, `module.py`; 30 seconds). **Lemma P169** (a) exactly as Laurent polynomials in p for s ≤ 9, |k| ≤ 14; (b), (c) exactly in ℤ[ζ_N] for even N ≤ 24, with T_{s+N} = 2T_s of Remark 2 of §3. **Theorem 172** as exact Laurent series (below q²⁶⁰, offset 70): (a) for k = −5, …, 4; (c) both identities (the first for i = −3, …, 3); (b) for all 45 pairs: 𝔉(2i, 2j) − (−1)^s T_s(−i; 1/q)·𝔉(0, 0) lies in 𝒮, tested as the consistency of a linear system in the coefficients of A + B f₀ + C f₁ with Laurent polynomials of degree ≤ 30 (columns of full rank 183, 260 rows), and each of 79 controls (T_s(−i + 1), or the opposite sign) is inconsistent; the examples of §2. **Theorem 173** at the 31 primitive roots of even order N ≤ 16 from the definition of Ξ: (ii) to 8·10⁻¹², (iii) to 3·10⁻¹³, Σ Ξ = N² to 10⁻¹², (v) to 3·10⁻¹²; Ξ_{0,0}(−1) = 4/(1 − √2), Ξ_{0,0}(i) in the closed form of §3, the moduli of §5 (c). **Theorem 174**: the table of §4 to the printed digits from the double sums (float64 with log magnitudes), identity (c) at q = −e^{−t} to 4·10⁻¹³, the extrapolated limits −(1 + √2), r/2, r, 1/4. **Observation M51** (a): T_s(k; ζ̄) for all even N ≤ 120 modulo a prime P ≡ 1 mod N at a primitive N-th root (nonzero mod P proves nonzero in ℤ[ζ_N]): the zeros are exactly those of Theorem 173 (iv), 1,890; among the census members d1243 at N = 2 and, for the twist, d1187, d1315 (2), d1254, d1279 (4), d1315 (6); (b) on the box |i|, |j| ≤ 7 modulo 2⁶¹ − 1 at q = 3 the free dimension is 2 (the corners) modulo 𝔉(0, 0), 𝔉(0, 2), and 3 modulo 𝔉(0, 0); for the twist 2 modulo its three members and 3 modulo any two of them. **Corollary 40** follows as stated. The proofs were read: P169 (a) (the shift l → l − 1 and the q-Pascal rule), (b) (the substitution l → l + N/2, the N/2 consecutive l), (c) ([N − 1 choose a]_p = (−1)^a p^{−a(a+1)/2}, the involution l → 1 − l); Theorem 172 (a) as the sum of two instances of (R1), (b) by induction on s with q^{1+i} = p^{k−1}, (c) by elimination; Theorem 173 (the limit along j′ = −s − i, the orthogonality sum); Theorem 174 (4t and 3t at q = −1, Ξ_{4,6}(−1) = Ξ_{2,4}(−1) = 2√2·r). No gap. Two slips of my own: a dict literal {1 + i: 1, 0: −1} lost a term at i = −1, so my check of (c) first failed there; and I first read "one more stays free" in M51 (b) as a count of members rather than of dimensions (both recorded in `docs/checking-pitfalls.md`).

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P169** extended to `s ≤ 12, |k| ≤ 18` and exact in `ℤ[ζ_N]` for **even `N ≤ 30`** (`T_{s+N} = 2 T_s`); **Theorem 172** (a)–(c) verified constructively to **`q³⁰⁰`** (all 45 pairs of (b)); **Theorem 173** (i)–(v) verified at **all 45 primitive even roots `N ≤ 20`** (`max rel. defect 1.08·10⁻⁴¹`); **Theorem 174** verified in 110-dps certified Arb ball arithmetic (identity (c) relative defect **`1.21·10⁻¹⁰⁶`**, limits `−(1 + √2)`, `r/2`, `r`, `1/4`); **Corollary 40** confirmed; **Observation M51** (a) **extended to all even `N ≤ 160`** modulo two primes `P ≡ 1 (mod N)` each (`3,320` total zeros, `1,890` for `N ≤ 120`, `0` extra zeros), and (b) free dimensions `2` and `3` confirmed mod `2⁶¹ − 1`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically or by exact computation in a finite range, no proof), **classical**.

Notation of v171: 𝔉(d, e) = Σ_{m,n≥0} q^{m²−mn+n²+(dm+en)/2}/((−q)_m(−q)_n) for even integers d, e of either sign, 𝔉(d, e) = 𝔉(e, d); d1151 = 𝔉(0, 0), d1243 = 𝔉(2, 2). Φ(e) = Σ_n q^{n²+en/2}/(−q)_n, f₀ = Φ(0), f₁ = Φ(2). ζ is a primitive root of unity of even order N, q = ζe^{−t}, x = 2^{−1/N}, E₂ = Σ_{b₁,b₂} of the terms of d1151 at (Nb₁, Nb₂), and

    Ξ_{d,e}(ζ) = Σ_{c₁,c₂<N} ζ^{c₁²−c₁c₂+c₂²+(dc₁+ec₂)/2}·v_{c₁}v_{c₂},    v_c = x^c/(−ζx; ζ)_c,

so that 𝔉(d, e)/E₂ → x^{(d+e)/2}·Ξ_{d,e}(ζ) (Theorem 165 of v171 for d, e ≥ 0, Theorem 170 of v174 for all even d, e). Ξ_{d,e}(ζ) depends on (d, e) mod 2N. Further

- the weight of 𝔉(d, e) is (d + e)/2;
- 𝒮 is the set of combinations of 1, f₀, f₁ with Laurent polynomials in q with integer coefficients as coefficients; every Φ(e) is in 𝒮 (Lemma P156 of v161);
- [s choose a]_p is the Gaussian binomial coefficient (0 unless 0 ≤ a ≤ s), H_s(p) = Σ_a [s choose a]_p, and

      T_s(k; p) = Σ_{l∈ℤ} (−1)^l·p^{l²}·[s choose k − 2l]_p        (s ≥ 0, k an integer).

---

## 0. Summary

1. **Lemma P169 (proved; §1).** (a) T₀(k) = (−1)^{k/2}p^{k²/4} for even k and 0 for odd k; T_s(k) = T_{s−1}(k − 1) − p^{k−1}·T_{s−1}(k − 2); T_s(s − k) = T_s(k). (b) If p is a primitive N-th root of unity, N even: T_s(k + N) = T_s(k), and Σ_{k mod N} T_s(k) = g(p)·H_s(p) with g(p) = Σ_{l=0}^{N/2−1} (−1)^l p^{l²}. (c) For such p and 4 | N: T_{N−1}(N/2) = T_{N−1}(N/2 − 1) = 0.
2. **Theorem 172 (proved, given Lemma P156 of v161 and Lemma P169; §2).** (a) For every integer k:

       𝔉(−2k, 2k) + q^{1+k}·𝔉(−2k − 4, 2k + 4) = 2Φ(−2k) + 2q^{1+k}·Φ(2k + 4).

   (b) For integers i, j with s = −(i + j) ≥ 0:

       𝔉(2i, 2j) = (−1)^s·T_s(−i; 1/q)·𝔉(0, 0) + an element of 𝒮.

   In particular 𝔉(−2k, 2k) is in 𝒮 for odd k (𝔉(−2, 2) = 2f₁, which is Corollary 32 of v161; 𝔉(−6, 6) = 2Φ(6) + 2q^{−2}(2 − f₀)), and 𝔉(−4l, 4l) = (−1)^l q^{−l²}·𝔉(0, 0) + an element of 𝒮. (c) For every integer i: 𝔉(2i, 2i + 4) = (q^{1+i} − 1)·𝔉(2i + 2, 2i + 4) + 2Φ(2i + 4), and

       𝔉(2, 2) = q²(q³ − 1)(q² − 1)·𝔉(4, 6) − (1 + q³)·𝔉(2, 4) + 2Φ(2) + 2q³Φ(4) + 2q⁵Φ(6).

3. **Theorem 173 (proved, given Theorem 172, Theorem 170 of v174 and Theorem 161 (i) of v168; §3).** Let ζ be a primitive root of unity of even order N and ζ̄ = 1/ζ.
   - (i) Ξ_{0,0}(ζ) ≠ 0. So t·log|d1151(ζe^{−t})| → π²/(6N²): d1151 has the exponent 1/24 at every root of unity of even order.
   - (ii) For all integers i, j, with s in {0, …, N − 1}, s ≡ −(i + j) mod N:

         Ξ_{2i,2j}(ζ) = (−x)^s·T_s(−i; ζ̄)·Ξ_{0,0}(ζ).

   - (iii) Ξ_{0,0}(ζ) = N²/(g(ζ̄)·Σ_{s=0}^{N−1} (−x)^s H_s(ζ̄)). So every leading constant of the class lies in ℚ(ζ, 2^{1/N}). Ξ_{0,0}(−1) = 4/(1 − √2) = −4(1 + √2).
   - (iv) Ξ_{2i,2j}(ζ) = 0 exactly when T_s(−i; ζ̄) = 0. This is the case for i + j ≡ 0 mod N with i odd (and not with i even), and, if 4 | N, for (i, j) ≡ (N/2, N/2 + 1) or (N/2 + 1, N/2) mod N.
   - (v) For the sign twist (−1)^m of the class: Ξ⁻_{d,e}(ζ) = Ξ_{d+N,e}(ζ). So the constants of Theorem 170 of v174 for the twist are given by (ii), (iii) as well.
4. **Theorem 174 (proved, given Theorem 172 (c), Theorem 165 of v171 and Theorem 161 (i) of v168; §4).** At q = −e^{−t}, t → 0:

       d1243/(t·E₂) → −(1 + √2),        d1243/(t·d1151) → 1/4,        t·log|d1243| → π²/24.

   So d1243 has the exponent 1/24 at q = −1. This is Observation M47 (a) of v171 as a limit.
5. **Corollary 40 (proved, given Theorems 173, 174 and the results listed in §5; §5).** (i) Each of the 24 functions of the four classes without saddle volume (v160) has its census exponent proved, with a leading term, at q = −1 or q = 1. (ii) The zeros of Observation M50 (a) of v174 are zeros for every N. (iii) A zero of Ξ does not always mean a factor of order t: 𝔉(−2k, 2k) with k odd is a combination of fifth-order functions, with the exponent at most 1/60 at every root of even order, while d1243 = 𝔉(2, 2), in the same residue class at N = 2, is t/4 times d1151.
6. **Observation M51 (verified; §5).** (a) Exactly in ℤ[ζ_N], for every even N ≤ 120: T_s(k; ζ̄) = 0 only in the cases of Theorem 173 (iv). So for N ≤ 120 the zeros listed there are all zeros of Ξ; among the members with d, e in {0, 2, 4} the only zero is d1243 at N = 2, and for the sign twist the zeros are d1187, d1315 at N = 2, d1254, d1279 at N = 4, d1315 at N = 6. (b) The relations (R1), (R2) of Lemma P156, with the symmetry, leave the two members 𝔉(0, 0), 𝔉(0, 2) free modulo single sums (as in Corollary 32 of v161); for the sign twist, which has no symmetry, they leave three: 𝔉⁻(0, 0), 𝔉⁻(0, 2), 𝔉⁻(2, 0). (c) Numerically (ii), (iii) hold at all primitive roots of even order N ≤ 16 to 10⁻¹¹, and the limits of Theorem 174 are approached as in the table of §4.

---

## 1. The polynomials T_s

**Lemma P169 (proved).** The statements of §0 item 1.

*Proof.* (a) For s = 0 only k = 2l contributes. Substituting l → l − 1 in T_{s−1}(k − 2) gives T_{s−1}(k − 2) = −Σ_l (−1)^l p^{l²−2l+1}·[s − 1 choose k − 2l]_p, so

    T_{s−1}(k − 1) − p^{k−1}T_{s−1}(k − 2) = Σ_l (−1)^l p^{l²}·([s − 1 choose k − 2l − 1]_p + p^{k−2l}·[s − 1 choose k − 2l]_p) = T_s(k),

by [s choose a]_p = [s − 1 choose a − 1]_p + p^a·[s − 1 choose a]_p (**classical**). The symmetry is l → −l with [s choose a]_p = [s choose s − a]_p.

(b) Substitute l → l + N/2 in T_s(k + N): the factor is (−1)^{N/2}·p^{lN}·p^{N²/4} = 1, since p^{N/2} = −1 and so p^{N²/4} = (−1)^{N/2}. The same computation shows that (−1)^l p^{l²} has the period N/2 in l. In Σ_{k=0}^{N−1} T_s(k) put a = k − 2l: for each a in {0, …, s} the l with 0 ≤ a + 2l ≤ N − 1 are N/2 consecutive integers, and their sum of (−1)^l p^{l²} is g(p).

(c) For a primitive N-th root p: [N − 1 choose a]_p = Π_{r=1}^{a} (1 − p^{−r})/(1 − p^r) = (−1)^a p^{−a(a+1)/2}. With k = N/2 and a = k − 2l the term of T_{N−1}(k) is (−1)^k p^{−k(k+1)/2}·(−1)^l p^{−l²+(2k+1)l}, and p^{(2k+1)l} = p^{(N+1)l} = p^l. The l that occur are those with 0 ≤ N/2 − 2l ≤ N − 1, that is l = −N/4 + 1, …, N/4. This set is mapped to itself by l → 1 − l, which keeps −l² + l and changes the sign (−1)^l. So the sum is 0. T_{N−1}(N/2 − 1) = T_{N−1}(N/2) by the symmetry of (a). ∎

*Remark.* H_s(p) = Σ_a [s choose a]_p is the Rogers–Szegő polynomial at 1, and Σ_k T_s(k)z^k = H_s(z; p)·Σ_l (−1)^l p^{l²}z^{2l}: a theta series in p = 1/q times a Rogers–Szegő polynomial (as formal series in z).

---

## 2. The identities

For this class Lemma P156 of v161 reads, as identities of formal Laurent series and for all even d, e:

    (R1)   𝔉(d, e) + 𝔉(d + 2, e) = 2Φ(e) + q^{1+d/2}·𝔉(d + 4, e − 2),        Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}·Φ(e + 4).

By the second relation, read upwards and downwards, every Φ(e) is in 𝒮.

**Theorem 172 (proved, given Lemma P156 of v161 and Lemma P169).** The statements of §0 item 2.

*Proof.* (a) (R1) at (−2k − 4, 2k + 4), multiplied by q^{1+k}, and (R1) at (2k, −2k) with the symmetry:

    q^{1+k}𝔉(−2k − 4, 2k + 4) + q^{1+k}𝔉(−2k − 2, 2k + 4) = 2q^{1+k}Φ(2k + 4) + 𝔉(−2k, 2k + 2),
    𝔉(−2k, 2k) + 𝔉(−2k, 2k + 2) = 2Φ(−2k) + q^{1+k}𝔉(−2k − 2, 2k + 4).

The sum of the two lines is (a).

(b) Write ≡ for equality up to an element of 𝒮 and Z_k = 𝔉(−2k, 2k) = Z_{−k}. (a) with k = −1 is 2Z₁ = 4Φ(2). (a) in general is Z_{k+2} ≡ −q^{−1−k}Z_k. So Z_k ≡ 0 for odd k, and Z_{2l} ≡ (−1)^l q^{−(1+3+⋯+(2l−1))}Z₀ = (−1)^l q^{−l²}Z₀. This is (b) for s = 0, by Lemma P169 (a) with p = 1/q. For s ≥ 1, (R1) at (2i, 2j) gives 𝔉(2i, 2j) ≡ q^{1+i}𝔉(2i + 4, 2j − 2) − 𝔉(2i + 2, 2j), where both terms on the right have the weight −(s − 1). By induction, with k = −i and q^{1+i} = p^{k−1}:

    𝔉(2i, 2j) ≡ (−1)^{s−1}·(p^{k−1}T_{s−1}(k − 2) − T_{s−1}(k − 1))·𝔉(0, 0) = (−1)^s T_s(k)·𝔉(0, 0).

All coefficients that occur are Laurent polynomials in q. The two examples: Z₁ = 2Φ(2), and (a) with k = 1 gives q²Z₃ = 2Φ(−2) + 2q²Φ(6) − Z₁ with Φ(−2) = 2 + f₁ − f₀.

(c) (R1) at (2i, 2i + 4) is 𝔉(2i, 2i + 4) + 𝔉(2i + 2, 2i + 4) = 2Φ(2i + 4) + q^{1+i}𝔉(2i + 4, 2i + 2), and the last function is 𝔉(2i + 2, 2i + 4). For the second identity use (R1) at (2, 2), (0, 6), (2, 4) and the symmetry:

    𝔉(2, 2) + 𝔉(2, 4) = 2Φ(2) + q²𝔉(0, 6),     𝔉(0, 6) + 𝔉(2, 6) = 2Φ(6) + q𝔉(4, 4),     𝔉(2, 4) + 𝔉(4, 4) = 2Φ(4) + q²𝔉(2, 6).

Eliminating 𝔉(4, 4) and then 𝔉(0, 6): 𝔉(2, 2) = q²(q³ − 1)·𝔉(2, 6) − (1 + q³)·𝔉(2, 4) + 2Φ(2) + 2q³Φ(4) + 2q²Φ(6). With 𝔉(2, 6) = (q² − 1)·𝔉(4, 6) + 2Φ(6) (the first identity, i = 1) this is the claim. ∎

`psi_star/v175/constants.py`, part 1, checks (a) for k = −4, …, 3, the two identities of (c) (the first for i = −3, …, 3), and (b) for the 45 pairs with |i|, |j| ≤ 4 as Laurent series below q²⁸ at least; for (b) it replays the proof, carries the element of 𝒮 along, and compares with the series. Examples of the polynomial in (b): 𝔉(−2, 0): −1; 𝔉(−2, −2): 1 + q^{−1}; 𝔉(−6, −2): 1 − q^{−4}; 𝔉(−4, −4): 1 − q^{−1} + 2q^{−2} + q^{−3} + q^{−4}.

*Remarks.* 1. Corollary 32 of v161 has the cases 𝔉(−2, 2) = 2f₁ and 𝔉(−2, 0) = 2f₀ + 2f₁ − d1151, and expresses the six members of the census by d1151 and d1243. New here are the relation (a) along the line d + e = 0, the closed form (b) on the half-plane d + e ≤ 0, where d1243 does not occur, and the identity of (c) for d1243.

2. (a) and (b) say that the double sum over the quadrant, on the half-plane of weights ≤ 0, behaves like a theta series: along d + e = 0 the factor from one member to the next is −q^{−1−k}, as for the terms of Σ (−1)^l q^{−l²}z^{2l}.

---

## 3. The constants at the roots of even order

**Theorem 173 (proved, given Theorem 172, Theorem 170 of v174 and Theorem 161 (i) of v168).** The statements of §0 item 3.

*Proof.* (ii) Let j′ = −s − i, so j′ ≡ j mod N and i + j′ = −s. By Theorem 172 (b), 𝔉(2i, 2j′) = (−1)^s T_s(−i; 1/q)·𝔉(0, 0) + σ with σ in 𝒮. Divide by E₂ and let t → 0 at q = ζe^{−t}. On the left the limit is x^{−s}·Ξ_{2i,2j′}(ζ) = x^{−s}·Ξ_{2i,2j}(ζ) (Theorem 170 of v174). On the right T_s(−i; 1/q) → T_s(−i; ζ̄), 𝔉(0, 0)/E₂ → Ξ_{0,0}(ζ), and σ/E₂ → 0: the coefficients of σ are bounded, |f₀|, |f₁| ≤ (C/t²)·e^{π²/(15N²t)} (Theorem 161 (i) of v168), and |E₂| ≥ c·t²·e^{π²/(6N²t)}. By Lemma P169 (b) the right side depends on i mod N only.

(i), (iii) The map (i, j) → (s, k) = (−(i + j), −i) is a bijection of (ℤ/N)². By the orthogonality of the characters of (ℤ/N)², and v₀ = 1,

    Σ_{(i,j) mod N} Ξ_{2i,2j}(ζ) = Σ_{c₁,c₂<N} ζ^{c₁²−c₁c₂+c₂²}v_{c₁}v_{c₂}·Σ_i ζ^{ic₁}·Σ_j ζ^{jc₂} = N².

By (ii) and Lemma P169 (b) the left side is Ξ_{0,0}(ζ)·Σ_s (−x)^s Σ_k T_s(k; ζ̄) = Ξ_{0,0}(ζ)·g(ζ̄)·Σ_s (−x)^s H_s(ζ̄). So Ξ_{0,0}(ζ) ≠ 0, with the value (iii), and the exponent follows from Theorem 165 of v171. For N = 2: g = 1, H₀ = 1, H₁ = 2, x = 2^{−1/2}, so Ξ_{0,0}(−1) = 4/(1 − √2).

(iv) By (i) and (ii). For s = 0, T₀(k) = 0 exactly for odd k (Lemma P169 (a)), and k = −i. For 4 | N and s = N − 1, that is i + j ≡ 1: Lemma P169 (c) with k = −i ≡ N/2, or k ≡ N/2 − 1, that is i ≡ N/2 + 1.

(v) (−1)^{c₁} = ζ^{Nc₁/2}, so the sign changes the exponent (dc₁)/2 of ζ into ((d + N)c₁)/2. ∎

Examples. At ζ = −1 (N = 2, x = 2^{−1/2}, r = 1 + √2): T₀(0) = 1, T₀(1) = 0, T₁(0) = T₁(1) = 1, so Ξ_{d,e}(−1)/Ξ_{0,0}(−1) is 1 for d ≡ e ≡ 0 mod 4, 0 for d ≡ e ≡ 2 mod 4, and −x = −1/√2 for d ≢ e mod 4. These are the values −4r, 0, 2 + 2r of Corollary 38 of v171, now from the identities. At ζ = i: Ξ_{0,0}(i) = 16/((1 + i)(1 − 2x + (3 − i)x² − (2 − 2i)x³)) with x = 2^{−1/4}, which is −6.2838 − 19.8568i.

*Remarks.* 1. **What decides a constant.** The relations of §2 hold for every q; at a root of unity they give the ratios of the constants, and the one sum Σ Ξ = N², which comes from the explicit form of Ξ (Theorem 165), fixes the scale. Without Theorem 165 the identities alone give only: if 𝔉(0, 0)/E has a limit for some normalisation E that dominates f₀ and f₁, so do all members of weight ≤ 0, with these ratios.

2. **The same value from two representatives.** For s ≥ N the theorem's proof gives Ξ_{2i,2j} = (−x)^s T_s(−i; ζ̄)Ξ_{0,0} as well, so T_{s+N}(k; ζ̄) = 2·T_s(k; ζ̄) must hold. It does (checked numerically for N ≤ 16; it also follows from the q-Lucas theorem [s + N choose a]_p = [s choose a]_p + [s choose a − N]_p for 0 ≤ s < N, **classical**, from memory).

3. **(iv) and the census.** The first family of zeros is the line d + e ≡ 0 mod 2N with d ≡ 2 mod 4: these classes contain the members 𝔉(−2k, 2k), k odd, which are combinations of fifth-order functions. The second family (4 | N) comes from a cancellation in a quadratic Gauss sum over half a period. Whether T_s(k; ζ̄) has further zeros is a question about sums of roots of unity; none for N ≤ 120 (Observation M51).

---

## 4. d1243 at q = −1

**Theorem 174 (proved, given Theorem 172 (c), Theorem 165 of v171 and Theorem 161 (i) of v168).** The statements of §0 item 4.

*Proof.* At q = −e^{−t}: q²(q³ − 1)(q² − 1) = e^{−2t}(1 + e^{−3t})(1 − e^{−2t}) = 4t + O(t²) and 1 + q³ = 1 − e^{−3t} = 3t + O(t²). By Theorem 165, 𝔉(4, 6)/E₂ → 2^{−5/2}·Ξ_{4,6}(−1) and 𝔉(2, 4)/E₂ → 2^{−3/2}·Ξ_{2,4}(−1), and both Ξ are 2 + 2r = 2√2·r with r = 1 + √2 (Corollary 38 of v171, the case ε_d ≠ ε_e). So the limits are r/2 and r. The three single sums in Theorem 172 (c) are at most (C/t²)·e^{π²/(60t)}, and |E₂| ≥ c·t²·e^{π²/(24t)}. Hence

    d1243/(t·E₂) → 4·(r/2) − 3·r = −r.

d1151/E₂ → Ξ_{0,0}(−1) = −4r gives the second limit, and t·log|E₂| → π²/24 (Theorem 165) the third. ∎

Numerics (`constants.py`, part 4; ball arithmetic; the identity of Theorem 172 (c) holds at these q with a relative defect below 10⁻⁹³, the working precision):

| t | d1243/(t·E₂) | 𝔉(4, 6)/E₂ | 𝔉(2, 4)/E₂ | d1243/(t·d1151) | t·log\|d1243\| |
| --- | --- | --- | --- | --- | --- |
| 0.01 | −2.43330 | 1.25346 | 2.44536 | 0.25252 | 0.4089 |
| 0.005 | −2.42373 | 1.23012 | 2.42977 | 0.25125 | 0.4100 |
| 0.0025 | −2.41897 | 1.21857 | 2.42198 | 0.25063 | 0.4106 |
| extrapolated (linear) | −2.41420 | 1.20703 | 2.41420 | 0.25000 | |
| limit | −(1 + √2) = −2.41421 | r/2 = 1.20711 | r = 2.41421 | 1/4 | π²/24 = 0.4112 |

*Remarks.* 1. The proof gives the limit of d1243/(t·d1151), not the error term O(t²) of Observation M47 (a); that would need the rate of convergence in Theorem 165.

2. Why the next term could be found: the identity has two coefficients that vanish at q = −1, each in front of a member whose constant is not 0. The line 𝔉(2i, 2i + 4) = (q^{1+i} − 1)·𝔉(2i + 2, 2i + 4) + 2Φ(2i + 4) is the source of such coefficients; it comes from the symmetry of the class.

---

## 5. Consequences and checks

**Corollary 40 (proved, given Theorems 173, 174 and the results named in the proof).** The statements of §0 item 5.

*Proof.* (i) For 23 functions this is the closing statement of §0 of v171 (Corollaries 34, 36 to 38 and Theorem 163 of v167 to v171); d1243 is Theorem 174. (ii) Theorem 173 (iv), with (v) for the sign twist. (iii) Theorem 172 (b): for odd k, 𝔉(−2k, 2k) is in 𝒮, and |f₀|, |f₁| ≤ (C/t²)·e^{π²/(15N²t)}; d1243 is Theorem 174, and (2, 2) ≡ (−2, 2) mod 4. ∎

**Observation M51 (verified).** The statement of §0 item 6.

`constants.py`, parts 2, 3 and 5.

(a) In ℤ[x]/(cyclotomic polynomial of N), for the 60 even N ≤ 120: all T_s(k; ζ̄) with 0 ≤ s, k < N; 1,890 of them are 0, exactly those of Theorem 173 (iv). It is enough to take one primitive root for each N, since the vanishing is invariant under the Galois group. For the members with d, e in {0, 2, 4} and N ≤ 120:

| class | zeros of the constant |
| --- | --- |
| class of d1151, six members | d1243 at N = 2 |
| sign twist, nine members | d1187 (0, 2) and d1315 (4, 2) at N = 2; d1254 (2, 2) and d1279 (2, 4) at N = 4; d1315 at N = 6 |

So d1176, d1201, d1268, d1328 have the exponent 1/24 at every root of even order N ≤ 120 (d1151 at every even order, d1243 at these orders except N = 2, where Theorem 174 applies).

(b) Linear algebra modulo the prime 2⁶¹ − 1 at q = 3, on the box |d|, |e| ≤ 14, with the single sums set to 0: modulo 𝔉(0, 0) and 𝔉(0, 2) no member stays free except the two corners of the box, which lie in no relation; modulo 𝔉(0, 0) alone one more stays free. For the sign twist the same holds with the three members 𝔉⁻(0, 0), 𝔉⁻(0, 2), 𝔉⁻(2, 0). This counts what the relations leave free; it is not a proof that the members named are independent.

(c) Theorem 173 (ii), (iii) in floating point at the 31 primitive roots of even order N ≤ 16: largest relative defect 5·10⁻¹² and 2·10⁻¹³; Σ Ξ = N² to 3·10⁻¹⁰. |Ξ_{0,0}(e(1/N))| = 9.657, 20.827, 32.090, 43.377, 54.674, 65.977 for N = 2, 4, …, 12.

---

## 6. Remarks

1. **The class of d1151, as it stands.** At every root of even order all members have the limit 𝔉(d, e)/E₂ → x^{(d+e)/2}Ξ_{d,e}(ζ) (v171, v174), the constants are explicit multiples of Ξ_{0,0}(ζ) ≠ 0 (Theorem 173), and their zeros are known for N ≤ 120 and, in two families, for all N. At the roots of odd order the members are bounded with the radial limit (v165). What d1151 and d1243 are as functions is v162 (d1151 = θ₄·f + 4R, (1 − q)·d1243 = Θ·f + 4R′).

2. **The sign twist.** Its constants are known (Theorem 173 (v)), but the order t at its zeros (Observation M50 (b) of v174) is not proved: the twist has no symmetry, its module has three free members, and no identity with a vanishing coefficient as in Theorem 172 (c) was found.

3. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the coefficient of t for d1243 from the relation (q − 1)·d1243 = d1151 + 2·d1176 − … of Corollary 32 | the leading terms cancel at q = −1 (c_{0,0} + 2c_{0,2} = 0), and the next term needs d1176/d1151 to first order in t, which no exact relation between the two generators gives | an identity is needed in which the coefficients themselves vanish at q = −1; Theorem 172 (c) is one |
| a guess from the numerics: d1243 = (1 + q)·𝔉(4, 4) up to single sums (both sides are t·(−r)·E₂ to first order) | in the module over ℚ(q) with the basis D = d1151, B = 𝔉(0, 2) (`module.py`): 𝔉(2, 2) = (D + 2B)/(q − 1), 𝔉(4, 4) = ((q² − q + 2)D + 2(q² + 1)B)/(q(q − 1)³(q² + q + 1)); not proportional | the agreement is in the leading term only |
| an identity of the kind of Theorem 172 (c) for the sign twist, for d1187 at q = −1 | the reduction of the twist to its three free members (`module.py`) shows poles at q = −1 in the coefficients, for example (1 + q)·𝔉⁻(2, 2) = −(𝔉⁻(0, 0) + 𝔉⁻(0, 2) + 𝔉⁻(2, 0)) up to single sums, but no member times a vanishing coefficient | open; see open item 1 |
| a proof that T_s(k; ζ̄) has no zeros other than the two families, for all N | only the exact computation for N ≤ 120 | a statement about half Gauss sums with Gaussian binomial weights; not attempted further |

---

## 7. Open

1. The sign twist at its zeros: the order t and the coefficient (Observation M50 (b) of v174), which numerically is ζ times another constant of the class.
2. T_s(k; ζ̄) ≠ 0 outside the two families for all even N (Observation M51 (a)).
3. The same structure for the classes (2, 1, 2; ±, +) of v174 (they have (R1), (R2) too; no zeros were seen there), and a closed form for their Ξ.
4. The rate of convergence in Theorem 165, which would give d1243/d1151 = t/4 + O(t²).
5. A check of this addendum by the second instance.

## Scripts

`psi_star/v175/constants.py` with `run_log.txt` (20 seconds; python-flint; reads `census2/cands2.json`, writes nothing); `psi_star/v175/module.py` with `module_log.txt` (the reduction of both classes to their free members over ℚ(q), on a box; sympy; a few seconds); `psi_star/v175/README.md`.
