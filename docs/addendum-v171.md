# Mock theta search: addendum v171 (the class of d1151 at the roots of unity of even order N, by the method of v167 in two variables: the terms of the double sum peak at q^m = q^n = 2^{−1/N} with the size e^{π²/(6N²t)}, which is the census exponent 1/24, and each function tends to an explicit finite sum Ξ_{d,e}(ζ) times one part of d1151; at q = −1 the six functions are in the proportions 1, −1/2, 1/2, 0, −1/4, 1/4, and d1243 is smaller than d1151 by the factor t/4)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v170.md`. Task: open item 3 of v169, the last of the four classes without saddle volume.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v171/check_v171.py`, own code from the text; nothing from `d1151_class.py`; one minute). **Lemma P165** (b): the maximum of H_N is π²/(6N²) at u = v = (log 2)/N (N = 2, 4, 6, on a grid), Li₂(½) = π²/12 − ½log²2; (a) at q = −e^{−t}, t = 0.01: |log|τ_{m,n}| − H₂(mt, nt)/t| ≤ 0.74·log(1/t). **Corollary 38** (ii): Ξ_{d,e}(−1) from its definition equals 1 − (ε_d + ε_e)r − ε_dε_e r², and the ratios to d1151 are −½, ½, 0, −¼, ¼. **Theorem 165** at q = −e^{−t}: the six census functions (ids checked) from their double sums in ball arithmetic: the table of §3 to the printed digits, extrapolated to 2^{−(d+e)/4}Ξ_{d,e}(−1) within 6·10⁻⁷ (a wrong power of 2 fails); at ζ = i (mpmath, q^E = i^E·e^{−tE}) d1151 and d1243 extrapolate to their constants to the printed digits; the four relations of Remark 1 among the six constants at q = i hold to 10⁻¹⁴. **Observation M47** (a): d1243/(t·d1151) = 0.2525, 0.2513, 0.2506 as stated; (b) the smallest moduli for N ≤ 10 as in the table of §4, and Ξ_{2,2}(−1) is the only zero for N ≤ 20. The proofs were read: P165 (a) from Lemma P162 (d) twice, (b) (Hessian at most −1, the critical point e^{−Nu} = ½, the value), (c); Theorem 165 (the ratio inside a block with y_i = q^{Nb_i} > 0, the ratio of blocks with Π(1 + yζ^j) = 1 − y^N ≥ 1 − e^{Nε₀}/2, the drift of the argument over at most 4ε/(Nt) steps, the outside bound); Corollary 38 (ii) term by term. No gap. A slip of my own: my first control used 2^{−1/2}, which for (d, e) = (0, 2) and N = 2 is the right factor, so it could not fail (recorded in `docs/checking-pitfalls.md`).

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P165** (`max H_N = π²/(6N²)`, `Li₂(1/2)` to 45 dps), **Theorem 165** and **Corollary 38** (all 6 members at `q = −e^{−t}` within `2·10⁻⁵`, Remark 1 relations at `ζ = i` to `< 10⁻⁴⁰`), and **Observation M47** (a) (`d1243/(t·d1151) → 0.250000`) confirmed; (b) **extended to even `N ≤ 24`** (unique zero `Ξ_{2,2}(−1) = 0`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical** (from memory, not looked up).

Notation. 𝔉(d, e) = Σ_{m,n≥0} q^{m²−mn+n²+(dm+en)/2}/((−q)_m(−q)_n) for even d, e (the class (2, −1, 2) of v161). In the census: d1151 = 𝔉(0, 0), d1176 = 𝔉(0, 2), d1201 = 𝔉(0, 4), d1243 = 𝔉(2, 2), d1268 = 𝔉(2, 4), d1328 = 𝔉(4, 4). ζ = e(h/N) is a primitive root of unity of even order N = 2M and q = ζe^{−t}, 0 < t ≤ t₀. Further

- τ_{m,n} = q^{m²−mn+n²}/((−q)_m(−q)_n), the terms of d1151; E₂ = Σ_{b₁,b₂≥0} τ_{Nb₁,Nb₂}, the part of d1151 with m ≡ n ≡ 0 mod N;
- g_N(u) = (π²/6 − Li₂(e^{−Nu}))/N², H_N(u, v) = −(u² − uv + v²) + g_N(u) + g_N(v), u° = (log 2)/N, x° = e^{−u°} = 2^{−1/N};
- Ξ_{d,e}(ζ) = Σ_{c₁,c₂=0}^{N−1} ζ^{c₁²−c₁c₂+c₂²+(dc₁+ec₂)/2}·x°^{c₁+c₂}/((−ζx°; ζ)_{c₁}(−ζx°; ζ)_{c₂}).

---

## 0. Summary

1. **Lemma P165 (proved, given Lemma P162 (d) of v168; §1).** (a) e^{−2C_N}·t²·e^{H_N(mt,nt)/t} ≤ |τ_{m,n}| ≤ (e^{2C_N}/t²)·e^{H_N(mt,nt)/t}. (b) H_N(u, v) ≤ π²/(6N²) − ½((u − u°)² + (v − u°)²), with equality at u = v = u°. (c) The terms with |mt − u°| > ε or |nt − u°| > ε add up to at most (C/(εt³))·e^{(π²/(6N²) − ε²/2)/t}.
2. **Theorem 165 (proved, given Lemma P165; §2).** For even d, e ≥ 0, at q = ζe^{−t}, t → 0: c·t²·e^{π²/(6N²t)} ≤ |E₂|, |𝔉(d, e)| ≤ (C/t⁴)·e^{π²/(6N²t)}, and

       𝔉(d, e)/E₂ → 2^{−(d+e)/(2N)}·Ξ_{d,e}(ζ).

3. **Corollary 38 (proved, given Theorem 165; §3).** (i) Where Ξ_{d,e}(ζ) ≠ 0, t·log|𝔉(d, e)| → π²/(6N²): the census exponent 1/24. (ii) At ζ = −1, with r = 1 + √2 and ε_d = (−1)^{d/2}: Ξ_{d,e} = 1 − (ε_d + ε_e)r − ε_dε_e r², which is −4r, 2 + 2r, −4r, 0, 2 + 2r, −4r for the six functions. So at q = −1

       d1176/d1151 → −1/2,   d1201/d1151 → 1/2,   d1243/d1151 → 0,   d1268/d1151 → −1/4,   d1328/d1151 → 1/4,

   and the exponent 1/24 is proved there for the five functions other than d1243.
4. **Observation M47 (verified here; proved in part: the limit d1243/(t·d1151) → 1/4 of (a) is Theorem 174 of v175, and the zero of (b) belongs to the families of Theorem 173 there, which are all zeros for N ≤ 120; §4).** (a) At q = −e^{−t}: d1243/d1151 = t/4 + O(t²) (0.2525·t, 0.2513·t, 0.2506·t at t = 0.01, 0.005, 0.0025). (b) For the primitive roots of even order N ≤ 20 the only zero among the constants of the six functions is Ξ_{2,2}(−1) = 0. (c) Numerically the six functions agree with their constants at ζ = −1, i, e(1/6) to between 2·10⁻⁷ and 9·10⁻⁶ after extrapolation.

With v166 to v170 this covers all four classes without saddle volume (v160) at the roots where they grow: the exponents of the census are proved, with leading constants, for 23 of the 24 functions at q = −1 or q = 1; for d1243 at q = −1 the leading term cancels, and the next term, (t/4)·d1151 with the same exponent 1/24, is Theorem 174 of v175. So all 24 are done. v175 also gives every Ξ_{d,e}(ζ) as an explicit multiple of Ξ_{0,0}(ζ) ≠ 0. Theorem 170 of v174 is Theorem 165 for every form with even d, e and all signs (the sign twist of this class, and the classes (2, 1, 2)); Observation M50 there describes the zeros of Ξ as a function of (d, e) mod 2N.

---

## 1. The terms

**Lemma P165 (proved, given Lemma P162 (d) of v168).** The statements of §0 item 1; in (c), 0 < ε ≤ 1.

*Proof.* (a) |q^{m²−mn+n²}| = e^{−(m²−mn+n²)t}, and by Lemma P162 (d), log(1/|(−q)_n|) = g_N(nt)/t up to an error of at most C_N + log(1/t).

(b) g_N′(u) = −(1/N)·log(1 − e^{−Nu}) and g_N″ ≤ 0. The quadratic part has the Hessian [[−2, 1], [1, −2]] with eigenvalues −1 and −3, so the Hessian of H_N is at most −1 everywhere. ∂H_N/∂u = −2u + v + g_N′(u) vanishes at u = v = u°, where e^{−Nu} = ½: −u° + (log 2)/N = 0. The value is −u°² + 2g_N(u°) = −log²2/N² + 2(π²/6 − Li₂(½))/N² = π²/(6N²), with Li₂(½) = π²/12 − ½·log²2 (**classical**; checked numerically).

(c) By (a) and (b) the terms are at most (e^{2C_N}/t²)·e^{π²/(6N²t)}·e^{−(mt−u°)²/(2t)}·e^{−(nt−u°)²/(2t)}. Σ_{|mt−u°|>ε} e^{−(mt−u°)²/(2t)} ≤ (4/ε)·e^{−ε²/(2t)} and Σ_n e^{−(nt−u°)²/(2t)} ≤ C/t. ∎

---

## 2. The limits

**Theorem 165 (proved, given Lemma P165).** The statement of §0 item 2.

*Proof.* The argument of Theorem 161 of v168 in two variables. Let 0 < ε₀ < u°/2. For b₁, b₂ ≥ 0 put y_i = e^{−Nb_it} = q^{Nb_i}.

*Inside a block.* For 0 ≤ c₁, c₂ < N the term of 𝔉(d, e) at (Nb₁ + c₁, Nb₂ + c₂), divided by τ_{Nb₁,Nb₂}, is

    B_c(y₁, y₂, t) = y₁^{2c₁−c₂+d/2}·y₂^{2c₂−c₁+e/2}·q^{c₁²−c₁c₂+c₂²+(dc₁+ec₂)/2}/((−y₁q; q)_{c₁}(−y₂q; q)_{c₂}),

continuous for |log(y_i/x°)| ≤ ε₀ and 0 ≤ t ≤ t₁ (the factors 1 + y_iζ^je^{−jt} are bounded away from 0, for j ≡ M because y_i < 1). Σ_c B_c(x°, x°, 0) = x°^{(d+e)/2}·Ξ_{d,e}(ζ).

*From block to block.* τ_{N(b₁+1),Nb₂}/τ_{Nb₁,Nb₂} = e^{−N²(2b₁+1−b₂)t}/Π_{j=1}^{N}(1 + y₁ζ^je^{−jt}), and the product is 1 − y₁^N + O(t) with 1 − y₁^N ≥ 1 − e^{Nε₀}/2 > 0. So the argument of this ratio is O(t), uniformly; the same holds in the second index.

*The window.* Let η > 0. Choose ε ≤ ε₀ such that |Σ_c B_c(y₁, y₂, t) − x°^{(d+e)/2}Ξ_{d,e}| ≤ η for |log(y_i/x°)| ≤ ε, t ≤ ε, and such that the arguments of the τ_{Nb₁,Nb₂} with b₁, b₂ in 𝒫 = {b : |Nbt − u°| ≤ ε − Nt} lie in an arc of length κ ≤ 1 (possible: any two such blocks are joined by at most 4ε/(Nt) steps). With E_w = Σ_{b₁,b₂∈𝒫} τ_{Nb₁,Nb₂}: |E_w| ≥ cos κ·Σ|τ_{Nb₁,Nb₂}|, and the part of 𝔉(d, e) in these blocks differs from x°^{(d+e)/2}Ξ_{d,e}·E_w by at most (η/cos κ)·|E_w|.

*Outside.* The other terms have |mt − u°| > ε/2 or |nt − u°| > ε/2 (for t ≤ ε/(4N)), and |q^{(dm+en)/2}| ≤ 1; by Lemma P165 (c) they add up to at most (C/(εt³))·e^{(π²/(6N²) − ε²/8)/t}. One block of 𝒫² has |Nb_it − u°| ≤ Nt, so |E_w| ≥ c·t²·e^{π²/(6N²t)} by Lemma P165 (a), (b). Hence E₂/E_w → 1 and limsup |𝔉(d, e)/E₂ − x°^{(d+e)/2}Ξ_{d,e}| ≤ η/cos κ for every η. The upper bound for |𝔉(d, e)| is the sum of the bounds of Lemma P165. ∎

---

## 3. Consequences

**Corollary 38 (proved, given Theorem 165).** The statement of §0 item 3.

*Proof.* (i) From the two bounds of Theorem 165 and the non-zero limit. (ii) For N = 2: x° = 2^{−1/2}, (−ζx°; ζ)₁ = 1 − x°, and x°/(1 − x°) = 1 + √2 = r. The four terms (c₁, c₂) = (0, 0), (1, 0), (0, 1), (1, 1) are 1, −ε_d r, −ε_e r, −ε_dε_e r². With r² = 2r + 1: ε_d = ε_e = 1 gives −4r; opposite signs give 1 + r² = 2 + 2r; ε_d = ε_e = −1 gives 1 + 2r − r² = 0. The factors 2^{−(d+e)/4} are 1, 2^{−1/2}, ½, ½, 2^{−3/2}, ¼, and (2 + 2r)/(4r) = 2^{−1/2}. ∎

Numerics (`psi_star/v171/d1151_class.py`, part 2; 𝔉(d, e)/E₂ at q = −e^{−t}):

| function | t = 0.01 | 0.005 | 0.0025 | extrapolated | constant |
| --- | --- | --- | --- | --- | --- |
| d1151 | −9.63618 | −9.64653 | −9.65170 | −9.65685 | −4r = −9.65685 |
| d1176 | 4.84230 | 4.83536 | 4.83189 | 4.82843 | 2r = 4.82843 |
| d1201 | −4.86639 | −4.84741 | −4.83792 | −4.82843 | −2r |
| d1243 | −0.02433 | −0.01212 | −0.00605 | 0.00000 | 0 |
| d1268 | 2.44536 | 2.42977 | 2.42198 | 2.41421 | r = 2.41421 |
| d1328 | −2.46969 | −2.44188 | −2.42803 | −2.41421 | −r |

At ζ = i and ζ = e(1/6) (t = 0.002, 0.001, 0.0005) the six functions agree with 2^{−(d+e)/(2N)}Ξ_{d,e}(ζ) to 3·10⁻⁷ and 9·10⁻⁶ after two Richardson steps (constants of modulus 10 to 56). The bound of Lemma P165 (a): log|τ_{m,n}| − H_N(mt, nt)/t lies between −0.43·log(1/t) and 0.78·log(1/t) (the bound is ±2(C_N + log(1/t))).

*Remarks.* 1. The limits at q = −1 agree with the exact relations of Corollary 32 of v161, given d1243/d1151 → 0: 2𝔉(0, 2) = −d1151 + (smaller), q·𝔉(0, 4) = 𝔉(0, 2) + (smaller), (1 − q)q·𝔉(2, 4) = −q·𝔉(0, 4) + (smaller), (1 − q³)·𝔉(4, 4) = −2𝔉(2, 4) + (smaller) give −1/2, 1/2, −1/4, 1/4. At q = i, where d1243 is of the same size as d1151, the six constants satisfy the same four relations with the smaller terms dropped (from the numbers −6.284 − 19.857i, 6.284 + 19.857i, 6.786 − 13.070i, 6.786 − 13.070i, −9.928 + 3.142i, 9.928 − 3.142i: 2·d1176 = −d1151 − (1 − i)·d1243, i·d1201 = d1176 + d1243, (1 + i)·d1268 = −i·d1201, (1 + i)·d1328 = −d1243 − 2·d1268, each to the printed digits).

2. The maximum sits where q^m and q^n have the modulus 2^{−1/N}, against φ^{−1/N} for the classes built on the fifth-order functions. The number 1 + √2 plays the part of φ.

3. d1151 = θ₄·f + 4R with the third-order function f (`docs/d1151-identity.md`). The single sum f = Σ q^{n²}/(−q)_n² has its largest terms at the same place, e^{−2nt} = ½ at q = −1, with the same exponent π²/24.

---

## 4. d1243 at q = −1

**Observation M47 (verified here; proved in part: Theorems 173, 174 of v175).** The statement of §0 item 4.

d1243/d1151 = 0.002525, 0.001256, 0.000627 at t = 0.01, 0.005, 0.0025; divided by t: 0.2525, 0.2513, 0.2506; the order in t between consecutive values is 1.007 and 1.004. So d1243 ≈ (t/4)·d1151 at q = −1, and the exponent of d1243 is 1/24 there too, with one more power of t; this is the census cell (d1243 at e(1/2): exponent 1/24). It is not proved: the theorem gives the limit of the ratio, here 0, and not the next term.

The smallest moduli of 2^{−(d+e)/(2N)}Ξ_{d,e}(ζ) over the primitive roots of order N (`d1151_class.py`, part 1):

| N | d1151 | d1176 | d1201 | d1243 | d1268 | d1328 |
| --- | --- | --- | --- | --- | --- | --- |
| 2 | 9.66 | 4.83 | 4.83 | 0 | 2.41 | 2.41 |
| 4 | 20.8 | 20.8 | 14.7 | 14.7 | 10.4 | 10.4 |
| 6 | 32.1 | 42.5 | 42.5 | 55.6 | 42.5 | 32.1 |
| 8 | 43.4 | 61.3 | 40.7 | 52.5 | 22.0 | 35.5 |
| 10 | 54.7 | 69.8 | 66.3 | 99.2 | 41.0 | 32.2 |
| 12 to 20 | 66.0 to 111 | 64.7 to 216 | 31.2 to 115 | 90.4 to 240 | 15.9 to 70.1 | 73.6 to 92.6 |

The census has 20 cells of these six functions at roots of even order (d1151 at twelve roots of order 2 to 14), all with the exponent 1/24.

*Remarks.* 1. **What did not work.**

   | what was tried | test and outcome | what it means |
   | --- | --- | --- |
   | The guess that d1243/d1151 is of order √t at q = −1 (from (1 − q)·d1243 = Θ·f + 4R against d1151 = θ₄·f + 4R, with θ₄(−e^{−t}) of order t^{−1/2} and Θ taken as bounded) | The measured order is 1.00, and the ratio is t/4 | Θ·f + 4R is smaller than the guess; Θ and R at q = −1 were not examined |
   | The exact relations of Corollary 32 of v161 as a source for d1243/d1151 | They are five relations among the six functions and f₀, f₁; d1151 and d1243 stay free | The factor t/4 needs the next term of the expansion in the window, or the asymptotics of Θ and R |

2. The cancellation is special to q = −1: Ξ_{2,2}(ζ) ≠ 0 at the other roots tested.

---

## 5. Open

1. A check of this addendum by the second instance.
2. d1243 at q = −1: the limit d1243/(t·d1151) → 1/4 is Theorem 174 of v175, from an exact identity with two coefficients that vanish at q = −1. Open: the error term O(t²), which needs the rate of convergence in Theorem 165.
3. Ξ_{0,0}(ζ) ≠ 0 for all even N and a closed form of every Ξ_{d,e}(ζ), in ℚ(ζ, 2^{1/N}), are Theorem 173 of v175. Open: Ξ_{d,e}(ζ) ≠ 0 for the other five members at all even N (exact for N ≤ 120, Observation M51 there).
4. The roots of odd order: the three classes with two factors 1/(−q) are bounded there (Theorem 156 of v165); the fourth class, with (−q)_m, grows like e^{π²/(60N²t)} (Theorem 166 of v172).

## Scripts

`psi_star/v171/d1151_class.py` with `run_log.txt` (1 minute; python-flint, mpmath; reads `census2/`, writes nothing); `psi_star/v171/README.md`.
