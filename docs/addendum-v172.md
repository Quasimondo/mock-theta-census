# Mock theta search: addendum v172 (the class with (−q)_m at the roots of unity of odd order N: it grows like e^{π²/(60N²t)}, which is the exponent 1/240 of the census at every root of odd order and not only at q = 1, and each member tends to an explicit finite sum Ω_{d,e}(ζ) times one part of ψ₁ or ψ₀/q; with this the four classes without saddle volume are known at every root of unity)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v171.md`. Task: open item 4 of v171 and of v169, the fourth class at the roots of odd order N > 1.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v172/check_v172.py`, own code from the text; nothing from `classc_odd.py`; one minute). The six ids are (1, 1, 2; +, +; (−q), 1/(−q)) with the stated (d, e). **Lemma P166** (b): k_N′(u₁) = 0, k_N(u₁) = π²/(60N²) and k_N″ ≤ −1 for N = 1, 3, 5, 7, 21 (mpmath), Li₂(−1/φ) = −π²/15 + ½log²φ; (a) log|(−q)_m| minus the integral stays in [−0.52, 0], [−0.64, 0.07], [−1.21, 0.61] at the orders 3, 5, 7, the same for three values of t sixteen times apart (the ranges of §3); (c) |T_n(0)| ≤ e^{C_N}(1 + 1/e)^{−n/N} with that C_N; (d) P_e(w) from its series equals the closed form at |w| up to 1.05, and P_e(xζ^c) = (2φ/√5)·Σ_{r<N}. **Theorem 166**: 𝔉_C(d, e)/E_C from the double sums (the inner sum over n as a matrix product) at ζ = 1, e(1/3), e(2/5), e(1/7) and the addendum's t, two Richardson steps, against Ω_{d,e}(ζ) computed with P_e from its series: within 7.5·10⁻⁷, 5.2·10⁻⁶, 5.7·10⁻⁷, 8.9·10⁻⁷ (relative), the table at e(1/3) to the printed digits, and t·log|E_C| decreasing to π²/(60N²); a control with x = 1/φ in place of φ^{−1/N} fails. **Observation M48** (a): the smallest moduli of Ω for N ≤ 21 as in the table (N = 1 to 7) and in the ranges given for 9 to 21, smallest 0.8950 (d349, order 3), no zero. The proofs were read: P166 (a) with Π_c(1 + wζ^c) = 1 + w^N for odd N, (b) (k_N′ and k_N″, the value at u₁), (c) the two ranges of n, (d) (−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r and 1/(1 − 1/(2φ)) = 2φ/√5; Theorem 166 (the ratio inside a block with q^{Nbc} = y^c and c(c + d) even, the ratio of blocks q^{N(2Nb+N+d)/2}·(1 + y^N + O(t)) with N + d even, the window, the outside bound from k_N″ ≤ −1). No gap. A slip of my own: my series for P_e ran on after its denominator overflowed, a complex infinity gave nan, and nan fails every comparison silently (recorded in `docs/checking-pitfalls.md`).

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P166** (`max k_N = π²/(60N²)`, `P_e(w)` series vs closed form `< 10⁻³⁵`), **Theorem 166** (all 6 class-C members at `e(1/3), e(2/5), e(1/7)`, max rel. `5.17·10⁻⁶`), and **Observation M48** **extended to all primitive odd roots `N ≤ 25`** (zero zeros, min modulus `0.8950` at `d349, N = 3`) confirmed.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical** (from memory, not looked up).

Notation of v169: 𝔉_C(d, e) = Σ_{m,n≥0} q^{(m²+2mn+2n²+dm+en)/2}·(−q)_m/(−q)_n = Σ_m b_m·Φ(e + 2m) with b_m = q^{m(m+d)/2}(−q)_m, d ≥ 1 odd, e ≥ 0 even; Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n; ψ_d = Σ_m b_m; φ = (1 + √5)/2. Here ζ = e(h/N) is a primitive root of unity of odd order N ≥ 1, q = ζe^{−t} with 0 < t ≤ 1/N, and

- k_N(u) = −u²/2 + (Li₂(−e^{−Nu}) + π²/12)/N², u₁ = (log φ)/N, x = e^{−u₁} = φ^{−1/N};
- E_C = Σ_{b≥0} b_{Nb}, the part of ψ_d with m ≡ 0 mod N;
- P_e(w) = Σ_{n≥0} ζ^{n²+en/2}w^n/(−ζ; ζ)_n for |w| < 2^{1/N};
- Ω_{d,e}(ζ) = Σ_{c=0}^{N−1} x^c·ζ^{c(c+d)/2}·(−ζx; ζ)_c·P_e(xζ^c).

---

## 0. Summary

1. **Lemma P166 (proved, given Lemma P155 (i) of v159; §1).** At q = ζe^{−t}, ζ of odd order: (a) |log|(−q)_m| − (1/(Nt))∫₀^{mt} log(1 + e^{−Ns})ds| ≤ C_N for all m. (b) e^{−C_N}·e^{k_N(mt)/t − dmt/2} ≤ |b_m| ≤ e^{C_N}·e^{k_N(mt)/t − dmt/2}; k_N″ ≤ −1, and the maximum of k_N is π²/(60N²), at u₁. (c) |T_n(e)| ≤ C·θ₀^n with θ₀ < 1, uniformly in t, and T_n(e) → ζ^{n²+en/2}/(−ζ; ζ)_n. (d) P_e(w) = (Σ_{r<N} ζ^{r²+er/2}w^r/(−ζ; ζ)_r)/(1 − w^N/2); in particular P_e(xζ^c) = (2φ/√5)·Σ_{r<N} ζ^{r²+er/2+cr}x^r/(−ζ; ζ)_r.
2. **Theorem 166 (proved, given Lemma P166; §2).** At q = ζe^{−t}, t → 0: c·e^{π²/(60N²t)} ≤ |E_C|, |𝔉_C(d, e)| ≤ (C/t)·e^{π²/(60N²t)}, and

       𝔉_C(d, e)/E_C → Ω_{d,e}(ζ).

   For N = 1 this is Theorem 163 of v169 (E_C = ψ_d, Ω = 2φ/√5). Where Ω_{d,e}(ζ) ≠ 0, t·log|𝔉_C(d, e)| → π²/(60N²): the exponent 1/240 in the normalisation of the census.
3. **Observation M48 (verified; §3).** (a) Ω_{d,e}(ζ) ≠ 0 for the six census functions at all primitive roots of odd order N ≤ 21 (smallest modulus 0.895, for d349 at order 3). (b) Numerically the six functions agree with Ω at ζ = e(1/3), e(2/5), e(1/7) to between 6·10⁻⁷ and 5·10⁻⁶ (relative, extrapolated from t down to 6.25·10⁻⁵).

So the class with (−q)_m grows at every root of unity: with the exponent 1/60 at even order (Corollary 36 of v169) and 1/240 at odd order. The census had probed it at q = 1 only. The other three classes are bounded at odd order (Theorem 156 of v165) and grow at even order (v166 to v171).

---

## 1. Bounds at a root of odd order

**Lemma P166 (proved, given Lemma P155 (i) of v159).** The statements of §0 item 1.

*Proof.* (a) As in Lemma P162 (d) of v168, with F_c(s) = log|1 + ζ^c e^{−s}|. For odd N no ζ^c is −1, so every F_c is bounded and of bounded variation on [0, ∞), and the sum over j ≡ c differs from (1/(Nt))∫₀^{mt} F_c by at most Var F_c + 2·sup|F_c|. Σ_c F_c(s) = log|Π_c (1 + ζ^c e^{−s})| = log(1 + e^{−Ns}), since Π_{c<N}(1 + wζ^c) = 1 + w^N for odd N.

(b) |q^{m(m+d)/2}| = e^{−(mt)²/(2t) − dmt/2} and (1/N)∫₀^u log(1 + e^{−Ns})ds = (Li₂(−e^{−Nu}) + π²/12)/N². k_N′(u) = −u + (1/N)·log(1 + e^{−Nu}) vanishes where y = e^{−Nu} solves y² + y = 1; k_N″ = −1 − e^{−Nu}/(1 + e^{−Nu}); and with Li₂(−1/φ) = −π²/15 + ½·log²φ (**classical**; checked in v169): k_N(u₁) = −log²φ/(2N²) + (π²/12 − π²/15 + ½·log²φ)/N² = π²/(60N²).

(c) |T_n(e)| ≤ 1/|(−q)_n| ≤ e^{C_N}·exp(−(1/(Nt))∫₀^{nt} log(1 + e^{−Ns})ds) by (a). For nt ≤ 1/N the integrand is at least log(1 + 1/e), which gives e^{C_N}(1 + 1/e)^{−n/N}. For nt > 1/N, |T_n(e)| ≤ e^{C_N}·e^{−n²t} ≤ e^{C_N}·e^{−n/N}. The limit is termwise.

(d) (−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r (Lemma P155 (i)), ζ^{(n+N)²+e(n+N)/2} = ζ^{n²+en/2} for even e, so the series is a geometric series in w^N/2 over the residues r. At w = xζ^c: w^N = x^N = 1/φ and 1/(1 − 1/(2φ)) = 2φ/√5. ∎

---

## 2. The limit

**Theorem 166 (proved, given Lemma P166).** The statement of §0 item 2.

*Proof.* The argument of Theorem 161 of v168 with the inner sums of Theorem 163 of v169. Let 0 < ε₀ < u₁/2, and for b ≥ 0 put y = e^{−Nbt} = q^{Nb}.

*The inner sums.* Φ(e + 2m) = Σ_n T_n(e)·(q^m)^n, and for m = Nb + c, q^m = y·q^c. By Lemma P166 (c) the series Σ_n T_n(e)w^n converges to P_e(w) uniformly for |w| ≤ 1 as t → 0, and is bounded by C/(1 − θ₀) there. So Φ(e + 2(Nb + c)) − P_e(yζ^c) → 0 uniformly in b, and |Φ(e + 2m)| ≤ C′ for all m.

*Inside a block.* b_{Nb+c}/b_{Nb} = y^c·q^{c(c+d)/2}·(−yq; q)_c, continuous in (y, t), with the value x^c ζ^{c(c+d)/2}(−ζx; ζ)_c at (x, 0).

*From block to block.* b_{N(b+1)}/b_{Nb} = q^{N(2Nb+N+d)/2}·Π_{j=1}^{N}(1 + yq^j) = e^{−N(2Nb+N+d)t/2}·(1 + y^N + O(t)); the exponent of q is N times an integer because N and d are odd. So the argument of this ratio is O(t).

*The window.* Let η > 0. Choose ε ≤ ε₀ such that for |log(y/x)| ≤ ε and t ≤ ε the sum Σ_{c<N} (b_{Nb+c}/b_{Nb})·Φ(e + 2(Nb + c)) is within η of Ω_{d,e}(ζ), and such that the arguments of the b_{Nb} with b in 𝒫 = {b : |Nbt − u₁| ≤ ε − Nt} lie in an arc of length κ ≤ 1. With E_w = Σ_{b∈𝒫} b_{Nb}: |E_w| ≥ cos κ·Σ_{b∈𝒫}|b_{Nb}|, and the part of 𝔉_C in these blocks differs from Ω_{d,e}·E_w by at most (η/cos κ)·|E_w|.

*Outside.* By Lemma P166 (b), |b_m| ≤ e^{C_N}·e^{π²/(60N²t)}·e^{−(mt−u₁)²/(2t)}, so the terms with |mt − u₁| > ε/2 add up to at most C′·e^{C_N}·(8/ε)·e^{(π²/(60N²) − ε²/8)/t}, and |E_w| ≥ cos κ·|b_{Nb*}| ≥ c·e^{π²/(60N²t)} for the b* with |Nb*t − u₁| ≤ Nt. Hence E_C/E_w → 1 and limsup |𝔉_C(d, e)/E_C − Ω_{d,e}| ≤ η/cos κ for every η. The upper bound for |𝔉_C| is C′·Σ_m |b_m|. ∎

*Remarks.* 1. Unlike at the roots of even order, the bounds have no factor t^{±1}: for odd N no factor of (−q)_m is small.

2. For a function with the factor (−q)_m and s₁ = +1, Lemma P155 of v159 gives the regularised value with the factor 1/(1 − 2) at a root of odd order, and v160 had noted that such a function is unbounded on the radius there. Theorem 166 gives the growth.

3. At q = 1 the sum over n is a bounded factor 2φ/√5. At a root of odd order it is P_e(xζ^c), which depends on the residue c of m, and Ω_{d,e} mixes the residues of m and of n.

---

## 3. Numerics

**Observation M48 (verified).** The statement of §0 item 3.

`psi_star/v172/classc_odd.py`, part 2, at ζ = e(1/3) (𝔉_C/E_C):

| function | t = 0.002 | 0.001 | 0.0005 | extrapolated | Ω_{d,e} |
| --- | --- | --- | --- | --- | --- |
| d262 = 𝔉_C(1, 0) | 1.51706 + 0.86290i | 1.51686 + 0.86238i | 1.51676 + 0.86212i | 1.51665 + 0.86187i | 1.51666 + 0.86186i |
| d290 = 𝔉_C(1, 2) | 1.22281 + 2.93438i | 1.23260 + 2.95727i | 1.23758 + 2.96891i | 1.24261 + 2.98069i | 1.24262 + 2.98071i |
| d319 = 𝔉_C(1, 4) | 0.90401 − 3.31156i | 0.90729 − 3.33941i | 0.90897 − 3.35358i | 0.91066 − 3.36791i | 0.91067 − 3.36792i |
| d349 = 𝔉_C(3, 0) | 0.34418 + 0.82173i | 0.34427 + 0.82390i | 0.34433 + 0.82498i | 0.34438 + 0.82607i | 0.34438 + 0.82607i |
| d379 = 𝔉_C(3, 2) | 0.86664 − 3.19400i | 0.86579 − 3.19639i | 0.86536 − 3.19758i | 0.86492 − 3.19875i | 0.86493 − 3.19877i |
| d407 = 𝔉_C(3, 4) | 3.02524 − 3.16746i | 3.04098 − 3.19033i | 3.04900 − 3.20197i | 3.05712 − 3.21375i | 3.05713 − 3.21376i |

Largest relative difference after two Richardson steps: 8·10⁻⁷ at ζ = 1 (t = 0.01, 0.005, 0.0025), 5·10⁻⁶ at e(1/3), 6·10⁻⁷ at e(2/5) (t = 0.0005, 0.00025, 0.000125), 9·10⁻⁷ at e(1/7) (t = 0.00025, 0.000125, 0.0000625). Lemma P166 (b): log|b_m| − (k_N(mt)/t − dmt/2) lies in [−0.28, 0], [−0.52, 0], [−0.64, 0.07], [−1.21, 0.61] at these four roots.

The smallest modulus of Ω_{d,e}(ζ) over the primitive roots of order N (part 1):

| N | d262 | d290 | d319 | d349 | d379 | d407 |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | 1.447 | 1.447 | 1.447 | 1.447 | 1.447 | 1.447 |
| 3 | 1.744 | 3.229 | 3.489 | 0.895 | 3.314 | 4.436 |
| 5 | 2.100 | 5.497 | 7.881 | 3.740 | 3.740 | 5.773 |
| 7 | 1.270 | 8.158 | 13.07 | 4.462 | 2.201 | 7.505 |
| 9 to 21 | 0.903 to 6.73 | 11.6 to 38.8 | 19.2 to 75.7 | 2.09 to 10.5 | 3.48 to 10.1 | 12.4 to 41.6 |

*Remarks.* 1. **What did not work:** nothing in the mathematics. A first run at ζ = e(2/5) and e(1/7) with t ≥ 0.0005 and 0.00025 left differences of 1.6·10⁻³ and 1.3·10⁻³ after extrapolation (E_C is only of size e^{16} there); with t four times smaller they are below 10⁻⁶. The sums cost O(1/t) operations, because Φ(e) comes from its recurrence.

2. The four classes at all roots of unity:

   | class | even order N | odd order N |
   | --- | --- | --- |
   | (1, 1, 2) and (1, −1, 2), two factors 1/(−q) | e^{π²/(15N²t)}, κ = 1/60 (v166 to v168, v170) | bounded (Theorem 156 of v165) |
   | (1, 1, 2) with (−q)_m | e^{π²/(15N²t)}, κ = 1/60 (Corollary 36 of v169) | e^{π²/(60N²t)}, κ = 1/240 (Theorem 166) |
   | class of d1151 | e^{π²/(6N²t)}, κ = 1/24 (Theorem 165 of v171) | bounded (Theorem 156 of v165) |

   Each entry with growth holds where an explicit constant is not 0; the constants are not 0 for N ≤ 20 or 21 with the one exception d1243 at q = −1, where the next term is proved (Theorem 174 of v175) (Observations M45, M47, M48; proved for the classes (1, 1, 2), (1, −1, 2) at q = −1 and for the class with (−q)_m at q = ±1).

---

## 4. Open

1. A check of this addendum by the second instance.
2. Whether Ω_{d,e}(ζ) ≠ 0 for every odd N.
3. d1243 at q = −1 (v171, open item 2): done in v175 (Theorem 174).
4. The other functions of the census with a factor (−q) at roots of odd order: v173 gives the termwise maximum as a bound for every such function (Theorem 167) and compares it with the census at q = 1: it is attained exactly when no sign sits on a variable with the factor (−q) (Observation M49). The proofs: at q = 1 in v174 and v176; at every root of odd order in v177 (a sign on (−q)) and v181 (Theorem 188 there contains Theorem 166 as the case (2, 1, 1) without a sign, and covers the other 216 functions with a factor (−q) without a sign and a factor 1/(−q)).

## Scripts

`psi_star/v172/classc_odd.py` with `run_log.txt` (35 seconds; python-flint, mpmath; reads `census2/cands2.json`, writes nothing); `psi_star/v172/README.md`.
