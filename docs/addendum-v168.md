# Mock theta search: addendum v168 (v166 and v167 at every root of unity of even order N: the expansion of the classes (1, 1, 2) and (1, −1, 2) in the weights (−q; q)_{j−1}, the size e^{π²/(15N²t)} of the fifth-order family, and its leading coefficients as finite sums Λ_e(ζ) at x = φ^{−1/N}; so f₁/f₀ → i/φ at q = i, one of f₀, f₁ drops out when 5 | N, and each of the twelve census functions has the exponent 1/60 at every root where an explicit constant is not 0)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v167.md`. Task: open item 2 of v167 and open item 3 of v166, the proofs at the other roots of even order.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v165/check_v165_168.py`, one script for v165 to v168, own code from the texts; nothing from `cells.py`, `ratio.py`, `shifted.py`, `limits.py`, `evenroots.py`; 6 minutes). Λ_e(ζ) from its definition: **Observation M45** (a) for the 63 primitive roots of even order N ≤ 24 (Λ₀Λ₂ = 0 exactly when 5 | N, then exactly one of them; otherwise |Λ₂/Λ₀| = φ or 1/φ), the table of §5, and Λ_e + Λ_{e+2} = ζ^{1+e/2}Λ_{e+4}; (b) the smallest moduli of the twelve constants of **Corollary 35** for N = 2, …, 20 as listed, and at ζ = −1 the constants of v167 times Λ₀. **Theorem 161** at ζ = i, t = 0.0005: |Φ(e)/E − Λ_e|/max|Λ| = 8·10⁻⁵, 6·10⁻⁵, 5·10⁻⁴ for e = 0, 2, 4 (the last is the same as from the numbers printed in §5, slightly more than the "up to 4·10⁻⁴" stated there). Corollary 35 at ζ = i for d259 and d61 from the double sums: the values of the table at t = 0.002, 0.001 to the printed digits, and two Richardson steps from t = 0.004, 0.002, 0.001 give the constants to 7·10⁻⁴ and 2·10⁻⁵. The proofs were read: Lemma P162 (a) (|(z; q)_N − (1 − z^N)| ≤ Kt|z|, z^N ∈ [0, 1] on 𝓡), (b), (c) (N steps of the equation, θ = 1 − δ′^N/2), (d) (the residue classes, Σ_c F_c = log(1 − e^{−Ns}) for even N, the maximum π²/(15N²)); Theorem 160; Theorem 161 (the ratios inside a block with y = q^{Nb} real, the ratio of blocks, the drift of the argument in the window); Corollary 35 with J = 5N. No gap. A slip of my own: in python-flint the ball (−q; q)_n at q = i·e^{−t} lost all its precision by n = 2000 (cause not traced); parts 11 and 12 use mpmath with q^k = i^k·e^{−tk}.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P162**, **Theorem 160**, **Theorem 161** (`ζ = i, e(1/6), e(1/10), e(3/10)` at `t = 0.0005`, `< 10⁻³`), and **Corollary 35** (`d259, d287, d346, d61, d147` at `ζ = i`, max rel. `4.84·10⁻⁵`) confirmed; **Observation M45** (a), (b) extended to all **95 primitive even roots `N ≤ 30`** (`min |const|` at `N = 22..30`: `14.48, 14.27, 10.65, 18.32, 3.36`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical** (from memory, not looked up).

Notation of v166, v167: Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n; G, σ_r = G(q^r), π_k = G(−q^k); P^{(J)}(z) = −2Σ_{j≤J}(−q)_{j−1}q^j z^{−j}, τ^{(J)} = G − P^{(J)}; 𝔉_B(2r − 1, e) = Σ_n T_n(e)σ_{r+n}, 𝔉_A(2k₀ − 1, e) = Σ_n T_n(e)π_{k₀−n}. Here ζ is a primitive root of unity of even order N = 2M, q = ζ·e^{−t} with 0 < t ≤ t₀, and

- 𝓡 = {z : z^N ∈ [0, 1]} (N segments from 0 to the N-th roots of unity); q^k and −q^k lie in 𝓡 for k ≥ 0;
- ν(J) = the number of 1 ≤ i ≤ J with i ≡ M mod N (the factors 1 + q^i of (−q)_J that are small);
- h_N(u) = −u² + (π²/6 − Li₂(e^{−Nu}))/N², u_N = (log φ)/N, x_N = e^{−u_N} = φ^{−1/N};
- E = Σ_{b≥0} T_{Nb}(0), the part of f₀ with n ≡ 0 mod N;
- Λ_e(ζ) = Σ_{c=0}^{N−1} ζ^{c²+ec/2}·x_N^{2c+e/2}/(−ζx_N; ζ)_c for even e ≥ 0.

For N = 2 these are h, u*, x* of v167, E is the sum of the even terms, Λ₀ = 1 − R* and Λ₂ = x*(1 + R*).

---

## 0. Summary

1. **Lemma P162 (proved; §1).** At q = ζe^{−t}: (a) |(z; q)_i| ≤ C₀ for z in 𝓡 and all i, and |G(z)| ≤ C/t. (b) |(−q)_J| ≤ 2^J(Jt)^{ν(J)} and |(−q)_j| ≤ C₀·|(−q)_J| for j ≥ J. (c) For z in 𝓡 with |z| ≥ δ: |τ^{(J)}(z)| ≤ C₁|(−q)_J| + C₂t^{−1}e^{−c/t}. (d) e^{−C_N}·t·e^{h_N(nt)/t} ≤ |T_n(0)| ≤ (e^{C_N}/t)·e^{h_N(nt)/t}, with h_N″ ≤ −2 and maximum h_N(u_N) = π²/(15N²).
2. **Theorem 160 (proved, given Lemma P162 and Theorem 157 of v166; §2).** For even e ≥ 0 and J ≥ 0, at q = ζe^{−t}:

       𝔉_B(2r − 1, e) = −2·Σ_{j=1}^{J} (−q)_{j−1} q^{j(1−r)}·Φ(e − 2j) + O(t^{ν(J)−2}·e^{π²/(15N²t)})        (r ≥ 1),

   and the sum of Theorem 157 cut after j = J has the error O(t^{ν(J)−3}·e^{π²/(15N²t)}). This is Theorem 158 of v166 at every root of even order; the weights (−q)_{j−1} are of order t^{ν(j−1)}.
3. **Theorem 161 (proved, given Lemma P162; §3).** (i) c·t·e^{π²/(15N²t)} ≤ |E|, and |Φ(e)| ≤ (C/t²)·e^{π²/(15N²t)} for e ≥ 0. (ii) Φ(e)/E → Λ_e(ζ) for every even e ≥ 0. (iii) Φ(e)/E → λ_e for every even e, where λ_e = Λ_e for e ≥ 0 and λ_e = ζ^{1+e/2}λ_{e+4} − λ_{e+2} below. In particular f₁/f₀ → Λ₂(ζ)/Λ₀(ζ) where Λ₀(ζ) ≠ 0.
4. **Corollary 35 (proved, given Theorems 160, 161; §4).** For r ≥ 1, any k₀, even e ≥ 0:

       𝔉_B(2r − 1, e)/E → −2·Σ_{j=1}^{M} (−ζ; ζ)_{j−1} ζ^{j(1−r)} λ_{e−2j},        𝔉_A(2k₀ − 1, e)/E → 2·Σ_{j=1}^{M} (−1)^{j−1} (−ζ; ζ)_{j−1} ζ^{j(1−k₀)} λ_{e+2j}.

   Where the limit is not 0, t·log|𝔉| → π²/(15N²), which is the exponent 1/60 in the normalisation of the census. Also Λ_e + Λ_{e+2} = ζ^{1+e/2}Λ_{e+4} for e ≥ 0.
5. **Observation M45 (verified here; proved in part: (a) is Theorem 162 of v169 with Theorem 164 of v170; (b) and (c) are numerical; §5).** (a) For the 63 primitive roots of even order N ≤ 24: Λ₀Λ₂ = 0 exactly when 5 | N, and then exactly one of the two is 0; otherwise |Λ₂/Λ₀| is φ or 1/φ. Λ₂/Λ₀ = −φ at ζ = −1 and i/φ at ζ = i. (b) The twelve constants of Corollary 35 for the census functions are not 0 at any primitive root of even order N ≤ 20. (c) Numerically Φ(e)/E agrees with Λ_e at ζ = i, e(1/6), e(3/8), e(1/10), e(3/10), and the twelve functions agree with their constants at ζ = i, e(1/6), e(3/8) to between 7·10⁻⁵ and 6·10⁻⁴ (relative, extrapolated from t down to 0.00025).

So Observation M44 (b) of v166 is proved, for every root of even order. The census probed these twelve functions at one root of even order only, q = −1 (exponent 1/60 in all twelve cells); the statement at the other even orders is new information about them. Theorems 181, 182 of v178 give the expansion and the limits of Corollary 35 again, by a contour integral in the block index, together with those of 13 further classes of the census.

---

## 1. Bounds at q = ζe^{−t}

**Lemma P162 (proved).** Let Nt ≤ 1 and K = 2^{N−1}N².

(a) For z in 𝓡 and i ≥ 0: |(z; q)_i| ≤ C₀ = 2^N·e^{2K/N}. Hence |G(z)| ≤ (1 + 2C₀)/t for z in 𝓡.

(b) |(−q)_J| ≤ 2^J·(Jt)^{ν(J)}, and |(−q)_j| ≤ C₀·|(−q)_J| for j ≥ J.

(c) Let J ≥ 0 and 0 < δ ≤ 1. There are C₁, C₂, c, t₀ > 0 with |τ^{(J)}(z)| ≤ C₁·|(−q)_J| + C₂·t^{−1}e^{−c/t} for 0 < t ≤ t₀ and z in 𝓡 with |z| ≥ δ.

(d) There is C_N with |log|(−q)_n| − (1/(Nt))·∫₀^{nt} log(1 − e^{−Ns})ds| ≤ C_N + log(1/t) for all n and t ≤ ½. So e^{−C_N}·t·e^{h_N(nt)/t} ≤ |T_n(0)| ≤ (e^{C_N}/t)·e^{h_N(nt)/t}, and |T_n(e)| ≤ |T_n(0)| for e ≥ 0. h_N″ ≤ −2, h_N′(u_N) = 0, h_N(u_N) = π²/(15N²), h_N(u) ≤ π²/(6N²) − u².

*Proof.* (a) Π_{l<N}(1 − zζ^l) = 1 − z^N. As in step (1) of Theorem 156 of v165, |(z; q)_N − (1 − z^N)| ≤ 2^{N−1}·Σ_{l<N}|z|(1 − e^{−lt}) ≤ K·t·|z| for |z| ≤ 1. For z in 𝓡 the points zq^{bN} = ze^{−bNt} are in 𝓡, so |1 − (zq^{bN})^N| ≤ 1 and |(z; q)_{bN}| ≤ Π_{b′<b}(1 + Kt·e^{−b′Nt}) ≤ exp(Kt/(1 − e^{−Nt})) ≤ e^{2K/N}. Fewer than N factors of modulus ≤ 2 remain. The formula G(z) = 1 + z·Σ_i (−q)^i(z; q)_i (Lemma P160 (a) of v166; its proof uses only |q| < 1) and |(−q)^i| = e^{−it} give the bound for G.

(b) For i ≡ M mod N, |1 + q^i| = 1 − e^{−it} ≤ Jt. And (−q)_j/(−q)_J = (−q^{J+1}; q)_{j−J} with −q^{J+1} in 𝓡.

(c) τ = τ^{(J)} satisfies τ(z) + (1 − z)τ(zq) = s(z), s(z) = 2(−q)_J z^{−J} (Lemma P159 (i)). Applied N times: τ(z) = Σ_{l<N} (−1)^l (z; q)_l·s(zq^l) + (z; q)_N·τ(zq^N), and zq^N = ze^{−Nt}. Let δ′ = δ/2 and t ≤ δ′^N/(2K). For w in 𝓡 with δ′ ≤ |w| ≤ 1: |(w; q)_N| ≤ 1 − |w|^N + Kt ≤ θ = 1 − δ′^N/2, and the sum over l is at most 2N·C₀e^{J}δ′^{−J}·|(−q)_J|. With P = ⌊log 2/(Nt)⌋ steps, |ze^{−pNt}| ≥ δ′ for p ≤ P, and

    |τ(z)| ≤ (4N·C₀e^{J}/δ′^{J+N})·|(−q)_J| + θ^P·((1 + 2C₀)/t + J·2^J δ′^{−J}),        θ^P ≤ e·exp(−δ′^N log 2/(2Nt)).

(d) Let F_c(s) = log|1 + ζ^c e^{−s}|, so log|(−q)_n| = Σ_c Σ_{j≤n, j≡c} F_c(jt). For c ≢ M, F_c is bounded on [0, ∞) and of bounded variation, |F_c′| ≤ e^{−s}/m with m = min over c ≢ M and 0 ≤ w ≤ 1 of |1 + ζ^c w| > 0. Comparing F_c(jt) with its mean over [jt, (j + N)t] gives |Σ_{j≡c, j≤n} F_c(jt) − (1/(Nt))∫₀^{nt} F_c| ≤ Var F_c + 2·sup|F_c|. For c = M, −F_M(s) = −log(1 − e^{−s}) is positive and decreasing, and as in Lemma P161 (b) the sum over j ≡ M differs from (1/(Nt))∫₀^{nt} by at most log(2/t) + 1. And Σ_c F_c(s) = log|Π_c (1 + ζ^c e^{−s})| = log(1 − e^{−Ns}). −(1/N)∫₀^u log(1 − e^{−Ns})ds = (π²/6 − Li₂(e^{−Nu}))/N². h_N′(u) = −2u − (1/N)log(1 − e^{−Nu}) vanishes where y = e^{−Nu} solves y² = 1 − y, and with Li₂(1/φ) = π²/10 − log²φ: h_N(u_N) = −log²φ/N² + (π²/15 + log²φ)/N². ∎

---

## 2. The expansion

**Theorem 160 (proved, given Lemma P162 and Theorem 157 of v166).** The statement of §0 item 2.

*Proof.* The proof of Theorem 158 of v166, with Lemma P162 in place of Lemma P160. Class B: the left side is |Σ_n T_n(e)·τ^{(J)}(q^{r+n})|, and q^{r+n} is in 𝓡. With A = J + 3 and δ = e^{−A}: the at most A/t terms with (r + n)t ≤ A are each at most (e^{C_N}/t)e^{π²/(15N²t)}·(C₁2^J J^{ν(J)}t^{ν(J)} + C₂t^{−1}e^{−c/t}); for the others, u = nt > J + 2, |τ^{(J)}| ≤ (1 + 2C₀)/t + J·2^J e^J e^{Ju} and |T_n| ≤ (e^{C_N}/t)e^{(π²/(6N²) − u²)/t}, which is summable as there. Class A: |ω(q^k)| ≤ 2·Σ_{j>J} |(−q)_{j−1}|e^{−jt} ≤ (4C₀/t)·|(−q)_J| by (b), and Σ_n |T_n(e)| ≤ (C/t²)·e^{π²/(15N²t)} by (d). ∎

---

## 3. The fifth-order family at ζ

**Theorem 161 (proved, given Lemma P162).** The statement of §0 item 3.

*Proof.* Let 0 < ε₀ < u_N/2. For b ≥ 0 put y = e^{−Nbt} = q^{Nb}.

*The ratios inside a block.* T_{Nb+c}(e)/T_{Nb}(0) = y^{2c+e/2}·q^{c²+ec/2}/Π_{j=1}^{c}(1 + yq^j) = A_{c,e}(y, t). For x_Ne^{−ε₀} ≤ y ≤ x_Ne^{ε₀} and 0 ≤ t ≤ t₁ the factors 1 + yζ^je^{−jt} are bounded away from 0 (for j ≡ M because y < 1), so A_{c,e} is continuous there, and Σ_{c<N} A_{c,e}(x_N, 0) = Λ_e(ζ).

*The ratio of blocks.* T_{N(b+1)}(0)/T_{Nb}(0) = e^{−(2b+1)N²t}/D with D = Π_{j=1}^{N}(1 + yζ^je^{−jt}). At t = 0, D = 1 − y^N ≥ d = 1 − e^{Nε₀}/φ > 0, and |D − (1 − y^N)| ≤ Kt. So |arg(T_{N(b+1)}(0)/T_{Nb}(0))| ≤ 2Kt/d for small t.

*The window.* Let η > 0. Choose ε ≤ ε₀ with |Σ_c A_{c,e}(y, t) − Λ_e| ≤ η for |log(y/x_N)| ≤ ε, t ≤ ε, and with κ = 5Kε/(Nd) ≤ 1. Let t ≤ ε/(4N) and 𝒫 = {b : |Nbt − u_N| ≤ ε − Nt}. The set 𝒫 has at most 2ε/(Nt) + 1 elements, so the arguments of the numbers T_{Nb}(0), b in 𝒫, lie in an arc of length κ, and E_w = Σ_{b∈𝒫} T_{Nb}(0) satisfies |E_w| ≥ cos κ·Σ_{b∈𝒫}|T_{Nb}(0)|. Hence

    |Σ_{b∈𝒫} Σ_{c<N} T_{Nb+c}(e) − Λ_e·E_w| ≤ η·Σ_{b∈𝒫}|T_{Nb}(0)| ≤ (η/cos κ)·|E_w|.

*Outside.* Every n = Nb + c with b outside 𝒫 has |nt − u_N| > ε/2. By Lemma P162 (d), as in Lemma P161 (e), these terms add up to at most S = (4e^{C_N}/(εt))·e^{(π²/(15N²) − ε²/4)/t} in absolute value, for every e ≥ 0. There is b* in 𝒫 with |Nb*t − u_N| ≤ Nt, so |E_w| ≥ cos κ·|T_{Nb*}(0)| ≥ c′·t·e^{π²/(15N²t)}, and S/|E_w| → 0.

So E/E_w → 1, which is (i) together with Σ_n |T_n(e)| ≤ (C/t²)e^{π²/(15N²t)}; and limsup |Φ(e)/E − Λ_e| ≤ η/cos κ for every η, which is (ii). (iii) follows from Φ(e) = 2 + q^{1+e/2}Φ(e + 4) − Φ(e + 2) (Lemma P156) and 1/E → 0. ∎

*Remarks.* 1. At a fixed residue of n mod N the terms of f₀ have a slowly turning phase, and the N residues contribute in the fixed proportions A_{c,0}(x_N, 0). There is no cancellation inside a residue class; between the classes there is, and Λ_e(ζ) measures what is left.

2. For 5 | N one of Λ₀, Λ₂ is 0 (Observation M45), and that function is exponentially smaller than E: at ζ = e(1/10), |f₁/E| = 1.3·10⁻², 3·10⁻⁴ and below 5·10⁻⁵ at t = 0.002, 0.001, 0.0005. The theorem does not give its size then.

3. The values Λ₂/Λ₀ are, up to roots of unity, φ or 1/φ. This is the behaviour of the Rogers–Ramanujan continued fraction at roots of unity (**classical**, from memory), as one expects from the mock theta conjectures. Here it comes out of the series alone.

---

## 4. The two classes at ζ

**Corollary 35 (proved, given Theorems 160, 161).** The statement of §0 item 4.

*Proof.* Take J = 5N, so ν(J) = 5. By Theorem 160 and Theorem 161 (i) the errors are O(t)·|E|. A term with M < j ≤ J has (−q)_{j−1} = O(t) by Lemma P162 (b), and Φ(e ∓ 2j)/E is bounded by Theorem 161 (iii). For j ≤ M: (−q)_{j−1} → (−ζ; ζ)_{j−1}, q^{j(1−r)} → ζ^{j(1−r)}, Φ(e ∓ 2j)/E → λ_{e∓2j}. In class A the sum of Theorem 157 has Φ^{≥k₀} in place of Φ, which differs by k₀ terms T_n with |T_n| ≤ 1/|(−q)_n| ≤ (C/t)^n, and there are k₀ more terms T_n(e)π_{k₀−n} with |π_k| ≤ (1 + 2C₀)/t (Lemma P162 (a); −q^k is in 𝓡); divided by E these tend to 0. The statement on t·log|𝔉| follows from Theorem 161 (i) and |𝔉| ≤ C|E| + (error). The identity of the Λ_e is Theorem 161 (ii) in Lemma P156. ∎

At ζ = −1 the limits are those of Corollary 34 of v167 times Λ₀ = 1 − R* (checked).

Numerics at ζ = i (`evenroots.py`, part 4; 𝔉/E):

| function | t = 0.002 | 0.001 | 0.0005 | extrapolated | constant |
| --- | --- | --- | --- | --- | --- |
| d259 | −14.856 − 0.451i | −14.607 − 0.441i | −14.490 − 0.436i | −14.3783 − 0.4315i | −14.3776 − 0.4315i |
| d287 | 5.428 + 3.581i | 5.409 + 3.570i | 5.399 + 3.564i | 5.3899 + 3.5589i | 5.3899 + 3.5589i |
| d346 | 18.708 − 14.272i | 18.446 − 14.049i | 18.322 − 13.944i | 18.2039 − 13.8449i | 18.2032 − 13.8442i |
| d61 | −14.890 + 8.541i | −14.766 + 8.497i | −14.704 + 8.476i | −14.6443 + 8.4543i | −14.6443 + 8.4543i |
| d147 | −17.871 − 8.250i | −17.705 − 8.185i | −17.624 − 8.154i | −17.5439 − 8.1228i | −17.5439 − 8.1228i |

All twelve are in `run_log.txt`; the largest relative difference after extrapolation is 7·10⁻⁵ at ζ = i, 1·10⁻⁴ at e(1/6) and 6·10⁻⁴ at e(3/8) (t = 0.001, 0.0005, 0.00025 for the last two).

---

## 5. The finite sums

**Observation M45 (verified here; proved in part: (a) by Theorem 162 of v169 and Theorem 164 of v170, see §0).** The statement of §0 item 5.

| ζ | Λ₀ | Λ₂ | Λ₂/Λ₀ |
| --- | --- | --- | --- |
| −1 | −1.8901 | 3.0582 | −φ |
| i | 4.4429 + 0.1333i | −0.0824 + 2.7459i | i/φ |
| e(1/6) | −2.0773 + 5.0883i | 3.3653 − 0.4605i | −0.30902 − 0.53523i = e(−1/3)/φ |
| e(1/8) | 1.6615 − 3.5738i | 2.1879 + 5.9899i | −1.14412 + 1.14412i = e(3/8)·φ |
| e(1/10) | 3.7160 + 7.5401i | 0 | 0 |
| e(3/10) | 0 | 6.3822 − 5.4707i | |
| e(1/12) | −4.7329 − 1.0622i | 5.7727 + 5.3173i | −1.40126 − 0.80902i = e(−5/12)·φ |

Theorem 161 numerically, Φ(e)/E at t = 0.0005 against Λ_e for e = 0, 2, 4: at ζ = i, 4.4428 + 0.1337i, −0.0827 + 2.7461i, 2.8812 − 4.3623i against 4.4429 + 0.1333i, −0.0824 + 2.7459i, 2.8792 − 4.3605i; the differences fall linearly in t. At the five roots tested the smaller of the two differences to Λ_e (the value at t = 0.0005, and the value after one extrapolation step) is between 3·10⁻⁷ and 4·10⁻⁴ of the largest Λ_e; at t = 0.0005 without extrapolation it is up to 5·10⁻⁴ at ζ = i (e = 4). Lemma P162 (d): log|T_n(0)| − h_N(nt)/t lies between −0.40·log(1/t) and 0.44·log(1/t) for all n at these roots (t = 0.002, 0.001, 0.0005).

The smallest modulus among the twelve constants of Corollary 35, over the primitive roots of order N: 2.34, 6.46, 13.2, 20.8, 13.8, 17.6, 20.1, 7.55, 20.9, 8.90 for N = 2, 4, …, 20.

---

## 6. Remarks

1. **What did not work.**

   | what was tried | test and outcome | what it means |
   | --- | --- | --- |
   | The twelve ratios at ζ = e(1/6) from the double sums with t = 0.008, 0.004, 0.002 | After extrapolation up to 8 % from the constants in class B (d259: −26.3 against −28.5) | E is only of size e^{10} at t = 0.002, and the corrections are not yet a short power series; the double sums cost O(n²). With σ_k and π_k from their recurrences (O(n), stable downwards for σ and upwards for π) t = 0.00025 is reached and the difference is 10⁻⁴ |
   | Φ(e)/E at the roots of order 8 and 10 with t ≥ 0.001 and linear extrapolation | Differences up to 10⁻² from Λ_e | The same; at t = 0.0005 they are below 4·10⁻⁴ of the largest Λ_e |

2. Not proved: that the constants of Corollary 35 are not 0 for every N (Observation M45 (b) covers N ≤ 20), (the pattern of the zeros of Λ₀, Λ₂ is proved: Theorem 162 of v169, Theorem 164 of v170).

3. The roots of odd order are different: there the two classes are bounded (Theorem 156 of v165), and 1/(−q)_n has no small factors.

---

## 7. Open

1. A check of this addendum by the second instance.
2. Observation M45 (a) is proved: Λ₀Λ₂ ≠ 0 for 5 ∤ N in v169 (Theorem 162), the zero for 5 | N and Λ₂/Λ₀ in closed form in v170 (Theorem 164, from Schur's polynomial identities). A closed form of Λ_e(ζ) itself is open.
3. The size of f₀ or f₁ at a root with 5 | N where its Λ is 0.
4. The class of d1151 by the same method. The fourth class is done in v169 (Corollary 36 at the roots of even order, Theorem 163 at q = 1).
5. Literature: the fifth-order functions at roots of unity; whether the finite sums Λ_e are known.

## Scripts

`psi_star/v168/evenroots.py` with `run_log.txt` (1 minute; python-flint, mpmath; reads `census2/`, writes nothing); `psi_star/v168/README.md`.
