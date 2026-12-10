# Mock theta search: addendum v191 (the radial limits of the false theta function Ψ and of the divisor series V_e at the roots of unity, proved: at a root of even order the series of Ψ ends and the limit is 2·Σ_{i<M} (−1)^i(−ζ; ζ)_i, with an expansion in powers of t; at a root of odd order the series converges at the root, uniformly on the radius, to (2/3)·Σ_{i<N} (−1)^i(−ζ; ζ)_i; and V_e tends to V_e°)

Session of 9 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v190.md`. Task: the radial limits of v186 and v187 that were derivations: that of Ψ at the roots of even order (v187 §4), those of Ψ and V_e at the roots of odd order (v186 §3).

**Independent check** (Claude Opus, 9 Dec 2026, `psi_star/v191/check_v191.py`, own code from the text; nothing from `radial.py`; 35 seconds; 13 checks). Ψ evaluated from its definition Σ a_m with the precision set from the largest term, and Rogers' series as a control (they agree at the points used). **Theorem 199**: the two forms of the limit, 1 − Σ_{j<M}(−1)^jζ^{j+1}P(j) = 2Σ_{i<M}(−1)^iP(i), at three roots each of the orders 2 to 12; (Ψ(ζe^{−t}) − limit)/t at t = 0.2/N² … 0.025/N² settles (2.05 at N = 2, 11.0 at N = 4, 173 at N = 12, close to the text's 2.1, 11.3, 175); Ψ − S₁ = O(t) and Ψ − S₂ = O(t²), better than the exponents J − ½ stated, as the text says; S₃ − S₂ = O(t²), so the coefficients of the expansion up to t¹ do not depend on J. **Lemma P195**: the tail Σ_{g≥G} e^{−tg}|(−q)_g| divided by t^{G/N−1/2} decreases as t → 0 for G = N, 2N, N = 2, 4, 6. **Theorem 200**: a_{m+N}(ζ) = −a_m(ζ)/2, a_{N−1−i}(ζ) = (−1)^iP(i) and the three forms of the limit at three roots each of the orders 1, 3, 5, 7, 9, 15; (Ψ − limit)/t settles (0.074 at N = 1, 0.67 at N = 3, 40 at N = 15); the limit 2/3 at ζ = 1. **Lemma P196**: max_m |a_m(ζe^{−t})|·1.3^{⌊m/N⌋} is 1.0 (N = 3) and 1.618 (N = 5) at t = t₀ = 1/(16D), t₀/10, t₀/100, t₀/1000: bounded, as the lemma says with the constants of its proof (the text's check uses 1.15 and larger t); the numbers in its proof. **Lemma P197**: |V_e(ζe^{−t}) − V_e°(ζ)|/t^{1/2} halves when t is divided by 4 (N = 3, 5, 9; e = −1, 1, 3, 5), so the difference is O(t), as the text observes; γ_{r+N} = −γ_r, c_{r+N}(ζ) = −c_r(ζ). **Corollary 51**: (a) at even order −Σ_{m<0} a_m(ζ) (by the downward recurrence, finite) is the limit of Theorem 199, and a_m(ζ) = 0 below −M; at odd order a_{m−N} = −2a_m and the block −N ≤ m < 0 divided by −3 is the limit of Theorem 200. (b) end to end, without Theorem 193: f_e = Σ_m a_mV_e^{(m)} summed at ζe^{−t} tends to Σ_{−N≤m<0} a_mV_e^{(m)}(ζ) + 4·(lim Ψ)·(lim V_e) (the difference is O(t)) for (N, e) = (3, −1), (5, 1), (7, 3), (5, −3). The proofs were read: Lemma P195 (the bound A(V) ≥ V + V log(1/V) and the ratio h(g + 1)/h(g) ≤ (Nt(g + 1))^{1/N}), the expansion argument of Theorem 199, Lemma P196 (the block product 1 + x^{bN²}, the count of blocks with tbN² ≤ 1, the case B > 1/(tN²)), the second-order Euler–Maclaurin step of Lemma P197 (the cancellation of the integrals between r and r + N, which are of size t^{−1/2}, is exact). No gap found. No slips of my own this time.

**Stress test (round 19)** (Gemini Neon (high), 10 Dec 2026; report `docs/psi-star-stress-test-v19_neon.md`, script `psi_star/v208/stress_v19_neon.py`): **nothing violated; no gap in the proofs read** (all 6 results read line by line and tested independently from definitions). Certified Arb-ball + analytic audit of `Lemma P195` (`A(V) ≥ V + V log(1/V)`, min gap `2.500e-09`) and `Lemma P196` (`1 + e⁻¹ − 1/16 = 1.305379… > 1.3`); `Lemma P195` tail bound extended to `N = 2..10, G = N, 2N, 3N`; `Theorem 199` at 28 even roots (`N = 2..20`) + `S_J` expansion through `J = 4`; `Lemma P196` (`N = 1..9`) & `Theorem 200` at 50 odd roots (`N = 1..19`); `Lemma P197` (`N = 3..11, e = −3..5`, confirming sharper `O(t)`) & `Corollary 51 (a),(b)` end-to-end `f_e`.

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified** (numerically), **from memory**.

Notation of v186 and v187. (−q)_m = (−q; q)_m; a_m(q) = (−1)^m q^{m(m+1)/2}/(−q)_m; for e odd, c_n(q) = (−1)^n q^{n²+(e+1)n/2}/(1 + q^n) and V_e = 1 + 2·Σ_{n≥1} c_n. Here Ψ is defined by

    Ψ(q) = Σ_{m≥0} a_m(q)        (|q| < 1),

the series that enters the four functions f_e = Σ_m a_m·V_e^{(m)} (Theorem 192 of v186). That Ψ = Σ_{n≥0} q^{n(3n+1)/2}(1 − q^{2n+1}), Rogers' false theta function, is **classical, from memory** (v186; since then Lemma P200 of v193, from the Rogers–Fine identity) and is not used in any proof below; the script uses it to evaluate Ψ. ζ is a primitive root of unity of the order N, q = ζe^{−t}, t → 0+; for even N, M = N/2. P(i) = (−ζ; ζ)_i. C denotes constants that depend on N (and on J, G where these occur).

---

## 0. Summary

1. **Theorem 199 (Ψ at the roots of even order; proved, given Lemma P174 of v180 and Lemma P181 of v185; §1).** Let N = 2M. For every J ≥ 1: Ψ(ζe^{−t}) = 1 − Σ_{j<NJ} (−1)^j q^{j+1}(−q)_j + O(t^{J−1/2}), the sum taken at q = ζe^{−t}. Hence

       lim_{t→0+} Ψ(ζe^{−t}) = 1 − Σ_{j<M} (−1)^j ζ^{j+1}·P(j) = 2·Σ_{i<M} (−1)^i·P(i),

   and Ψ(ζe^{−t}) has an asymptotic expansion in powers of t to every order, whose coefficient of tⁿ is that of the finite sum with J = n + 1. This is the formula of v187 §4.
2. **Theorem 200 (Ψ at the roots of odd order; proved, given Lemma P183 of v187; §2).** Let N be odd. The series Σ_m a_m converges at q = ζ, and

       lim_{t→0+} Ψ(ζe^{−t}) = Σ_{m≥0} a_m(ζ) = (2/3)·Σ_{m<N} a_m(ζ) = (2/3)·Σ_{i<N} (−1)^i·P(i) = Ψ°(ζ),

   the number Ψ°(ζ) of v186. At ζ = 1 the limit is 2/3.
3. **Lemma P197 (V_e at the roots of odd order; proved; §3).** For N odd and e odd: V_e(ζe^{−t}) = V_e°(ζ) + O(t^{1/2}), V_e°(ζ) = 1 + Σ_{r=1}^{N} c_r(ζ).
4. **Corollary 51 (proved, given Theorem 193 of v187; §4).** (a) At every root of unity the radial limit of Ψ is minus the sum of the a_m over the negative indices, Ψ(ζ) = −Σ_{m<0} a_m(ζ): at even order the sum is finite (a_m(ζ) = 0 for m < −M), at odd order it is the geometric series with the ratio −2 over the periods, summed as 1/(1 + 2). (b) For N odd the radial limits satisfy lim f_e = Σ_{−N≤m<0} a_m(ζ)V_e^{(m)}(ζ) + 4·(lim Ψ)·(lim V_e): the term 4Ψ°V_e° of Theorem 193 is four times the product of the radial limits of the two ingredients.
5. **The tools.** Lemma P195 (proved, given Lemma P174 of v180): Σ_{g≥G} e^{−tg}·|(−q)_g| ≤ C·t^{G/N−1/2} at a root of even order. Lemma P196 (proved): at a root of odd order |a_m(ζe^{−t})| ≤ C·1.3^{−⌊m/N⌋} for all m and all small t.
6. **Not treated.** V_e at the roots of even order (its terms have poles there); the size of the limits for large N (Observations M71, M72); whether the identity "the value at a root of unity is minus the sum over the negative indices" is in the literature (the same remark as in v187).

---

## 1. Even order

**Lemma P195 (proved, given Lemma P174 of v180).** Let N = 2M, q = ζe^{−t}, 0 < t ≤ 1, and G ≥ 0 an integer. Then Σ_{g≥G} e^{−tg}·|(−q)_g| ≤ C·t^{G/N−1/2}.

*Proof.* This is Lemma P174 (c) of v180 with the weight e^{−tg} in the place of e^{−atg²/2+C₁tg}, and the proof is the same. By Lemma P174 (a), |(−q)_g| ≤ C·t^{−1/2}·exp(−A(Ntg)/(N²t)) with A(V) = ∫₀^V −log(1 − e^{−s})ds ≥ V + V·log(1/V), so |(−q)_g| ≤ C·t^{−1/2}·h(g), h(g) = (Ntg/e)^{g/N}. For 1 ≤ g < g₁ = 1/(2^N Nt) − 1: h(g + 1)/h(g) ≤ (Nt(g + 1))^{1/N} ≤ ½ and h(1) ≤ ½h(0), so Σ_{G≤g≤g₁} h(g) ≤ 2h(G) ≤ C·t^{G/N}. For g > g₁ and small t: Ntg ≥ 2^{−N−1}, A(Ntg) ≥ a₁ > 0, and these terms add up to at most C·t^{−1/2}·e^{−a₁/(N²t)}·Σ_g e^{−tg} ≤ C·t^{−3/2}·e^{−a₁/(N²t)}, less than any power of t. For t in a compact part of (0, 1] the sum is bounded. ∎

**Theorem 199 (proved, given Lemma P174 of v180 and Lemma P181 of v185).** The statements of §0 item 1.

*Proof.* By Lemma P181 (a) of v185 at z = 1, for |q| < 1: Ψ(q) = 1 − Σ_{j≥0} (−1)^j q^{j+1}(−q)_j. By Lemma P195 with G = NJ the terms with j ≥ NJ add up to at most C·t^{J−1/2} in modulus at q = ζe^{−t}. This is the first statement.

*The limit.* Take J = 1. The terms with j < N are polynomials in q, and at q = ζ those with j ≥ M vanish, because (−ζ; ζ)_j contains the factor 1 + ζ^M = 0. So the limit is 1 − Σ_{j<M} (−1)^j ζ^{j+1}P(j) = 1 − ζ·K(ζ), with K(z) = Σ_{i<M} (−z)^i P(i) as in v187 §3. There (1 + z)·K(z) = 1 − zζ·K(zζ) is shown; at z = 1 it gives 1 − ζK(ζ) = 2K(1) = 2·Σ_{i<M} (−1)^i P(i).

*The expansion.* Let S_J(t) = 1 − Σ_{j<NJ} (−1)^j q^{j+1}(−q)_j at q = ζe^{−t}, an entire function of t. For j ≥ N(n + 1), Lemma P174 (b) of v180 gives |(−q)_j| ≤ C·t^{⌊(j+M)/N⌋} ≤ C·t^{n+1} for bounded j, so S_J(t) − S_{n+1}(t) = O(t^{n+1}) for every J > n + 1: the Taylor coefficients ψ₀, …, ψ_n of S_J at 0 do not depend on J ≥ n + 1. By the first statement with J = n + 2: Ψ(ζe^{−t}) = S_{n+2}(t) + O(t^{n+3/2}) = Σ_{k≤n} ψ_kt^k + O(t^{n+1}). ∎

*Check* (script, part 2): the identity 2K(1) = 1 − ζK(ζ) at 11 roots of the orders 2 to 12; (Ψ(ζe^{−t}) − limit)/t tends to a constant (2.1 at N = 2, 11.3 at N = 4, 175 at N = 12, for t = 0.05/N²); Ψ − S₁ = O(t) and Ψ − S₂ = O(t²) (the theorem states the exponents J − ½; the expansion gives J); the tail of Lemma P195 with G = N, divided by t, is bounded (2.1, 86, 1390 for N = 2, 6, 12). At ζ = −1 the limit is 2.

---

## 2. Odd order

**Lemma P196 (proved).** Let N be odd. There are t₀ > 0 and C such that |a_m(ζe^{−t})| ≤ C·1.3^{−⌊m/N⌋} for all m ≥ 0 and 0 < t ≤ t₀.

*Proof.* Let x = e^{−t}, q = ζx, and D = 2^{N−1}N², t₀ = 1/(16D).

(1) For complex numbers a_i, b_i of modulus ≤ 1: |Π_{i≤N}(1 + a_i) − Π_{i≤N}(1 + b_i)| ≤ 2^{N−1}·Σ|a_i − b_i| (replace one factor at a time). For N odd, Π_{i=1}^{N}(1 + wζ^i) = 1 + w^N.

(2) *A full block.* Let b ≥ 0 and 𝔹_b = Π_{i=1}^{N}(1 + q^{bN+i}). With a_i = ζ^i x^{bN+i} and b_i = ζ^i x^{bN}: |a_i − b_i| = x^{bN}(1 − x^i) ≤ Nt·x^{bN}, so by (1) |𝔹_b − (1 + x^{bN²})| ≤ Dt·x^{bN}. Hence |𝔹_b| ≥ 1 − Dt·x^{bN} ≥ exp(−2Dt·x^{bN}) for every b (as Dt ≤ ½), and |𝔹_b| ≥ 1 + e^{−1} − Dt ≥ 1.3 if tbN² ≤ 1. Since Σ_{b≥0} t·x^{bN} = t/(1 − e^{−tN}) ≤ 1/N + t, the product of the |𝔹_b| over any set of b is at least c₁ = e^{−2D(1/N+1)}.

(3) *A part of a block.* c₂ = min{|1 + ζ^iy|: 1 ≤ i ≤ N, 0 ≤ y ≤ 1} is positive, because ζ^i ≠ −1 for odd N, and c₂ ≤ 1. So a product of r < N factors 1 + q^{k} has the modulus ≥ c₂^N.

(4) Let m = BN + r, 0 ≤ r < N. By (2), (3): |(−q)_m| ≥ c₁c₂^N·1.3^{min(B, 1/(tN²))} (at least min(B, 1/(tN²)) of the blocks b < B have tbN² ≤ 1). So |a_m| = x^{m(m+1)/2}/|(−q)_m| ≤ C·e^{−tm²/2}·1.3^{−min(B, 1/(tN²))}. If B ≤ 1/(tN²) this is at most C·1.3^{−B}. If B > 1/(tN²): tm²/2 ≥ tB²N²/2 > B/2, and e^{−B/2} < 1.3^{−B}. ∎

**Theorem 200 (proved, given Lemma P183 of v187).** The statements of §0 item 2.

*Proof.* For N odd no factor 1 + ζ^k vanishes, so every a_m is continuous at q = ζ. By Lemma P196 the series Σ_m a_m(ζe^{−t}) has the majorant C·Σ_m 1.3^{−⌊m/N⌋} < ∞ for 0 < t ≤ t₀, so the limit t → 0 may be taken term by term: lim Ψ(ζe^{−t}) = Σ_{m≥0} a_m(ζ). By Lemma P183 (b) of v187, a_{m+N}(ζ) = −a_m(ζ)/2, so the sum is Σ_{m<N} a_m(ζ)·Σ_{k≥0} (−½)^k = (2/3)·Σ_{m<N} a_m(ζ). By the same lemma, a_{m−N} = −2a_m and a_{−1−i} = −2(−1)^i P(i), so a_{N−1−i}(ζ) = (−1)^i P(i) for 0 ≤ i < N, which gives the last form. For N = 1: a₀ = 1 and the limit is 2/3. ∎

*Check* (script, part 3): a_{m+N} = −a_m/2 and the two forms of the limit at 11 roots of the orders 1 to 15; max over t = 1, …, 10⁻⁴ and m ≤ 30N of |a_m(ζe^{−t})|·1.15^{⌊m/N⌋}: 1.0, 1.0, 1.6, 2.2, 2.9, 7.7 for N = 1, 3, 5, 7, 9, 15; (Ψ(ζe^{−t}) − Ψ°(ζ))/t tends to a constant (0.075 at N = 1, 0.67 at N = 3, 33 at N = 15).

---

## 3. The divisor series at odd order

**Lemma P197 (proved).** The statement of §0 item 3.

*Proof.* Let γ_r = (−1)^r ζ^{r²+(e+1)r/2} (the exponent is an integer, because e is odd), u_r(y) = 1/(1 + ζ^r y) and W_r(x) = e^{−t(x²+(e+1)x/2)}·u_r(e^{−tx}) for x ≥ 0. Then c_n(ζe^{−t}) = γ_r·W_r(n) for n ≡ r mod 2N, γ_r has the period 2N in r, and

    γ_{r+N} = −γ_r,        W_{r+N} = W_r,

because N is odd ((−1)^{r+N} = −(−1)^r, and the exponent of ζ changes by a multiple of N). The functions u_r are smooth on [0, 1] with bounded derivatives (ζ^r ≠ −1).

*The sum over a progression.* The Euler–Maclaurin formula of the second order (**classical**): for F twice continuously differentiable on [0, ∞) with F, F′, F″ integrable and F, F′ → 0, |Σ_{k≥0} F(k) − ∫₀^∞ F − F(0)/2| ≤ |F′(0)|/12 + (1/12)·∫₀^∞ |F″|. Apply it to F(k) = W_r(r + 2Nk), 1 ≤ r ≤ 2N. Uniformly in x ≥ 0: |W_r′(x)| ≤ C·t^{1/2}, and ∫₀^∞ |W_r″(x)|dx ≤ C·t^{1/2} (the derivatives of e^{−t(x²+βx)} are t(2x + β)·e^{…} and (t²(2x + β)² − 2t)·e^{…}, of the sizes t^{1/2} and t with the integral t^{1/2}; those of u_r(e^{−tx}) bring factors t). On [0, 2N]: W_r(x) = u_r(1) + O(t). So ∫₀^∞ F = (1/2N)·∫₀^∞ W_r − (r/2N)·u_r(1) + O(t), F(0) = u_r(1) + O(t), and

    Σ_{k≥0} W_r(r + 2Nk) = (1/2N)·∫₀^∞ W_r(x)dx + u_r(1)·(½ − r/(2N)) + O(t^{1/2}).

*The sum over r.* Σ_{n≥1} c_n(ζe^{−t}) = Σ_{r=1}^{2N} γ_r·Σ_k W_r(r + 2Nk). The integrals cancel between r and r + N. Since γ_r u_r(1) = c_r(ζ) and c_{r+N}(ζ) = −c_r(ζ), the rest is Σ_{r=1}^{N} c_r(ζ)·[(½ − r/(2N)) − (½ − (r + N)/(2N))] = ½·Σ_{r=1}^{N} c_r(ζ). So V_e = 1 + 2Σ c_n → 1 + Σ_{r≤N} c_r(ζ). ∎

*Check* (script, part 4): |V_e(ζe^{−t}) − V_e°(ζ)|/t^{1/2} at t = 10⁻³, 2.5·10⁻⁴, 6.25·10⁻⁵ for e = −1, 1, 3, 5 and N = 3, 5, 9: it halves from one t to the next (0.126, 0.063, 0.031 for N = 3, e = −1; 3.7, 1.8, 0.88 for N = 9), so the difference is O(t) in these cases; the lemma states t^{1/2}.

---

## 4. What follows for the four functions

**Corollary 51 (proved, given Theorem 193 of v187).** The statements of §0 item 4.

*Proof.* (a) Even order: a_{−1−i} = −2(−1)^i(−q)_i (Lemma P183 (a) of v187), which vanishes at ζ for i ≥ M; so −Σ_{m<0} a_m(ζ) = 2·Σ_{i<M} (−1)^i P(i), the limit of Theorem 199. Odd order: a_{m−N} = −2a_m, so the sum over m < 0 is formally Σ_{−N≤m<0} a_m(ζ)·Σ_{k≥0} (−2)^k; with the value 1/3 for the geometric series this is (1/3)·Σ_{i<N} (−2)(−1)^i P(i) = −Ψ°(ζ), minus the limit of Theorem 200. (b) Theorem 193 of v187 (lim f_e = φ(ζ) = Σ_{−N≤m<0} a_mV_e^{(m)} + 4Ψ°V_e°) with Theorem 200 and Lemma P197. ∎

**Remarks.** 1. *Two ways in which a series has a value at a root of unity.* At even order the second form of Ψ, 1 − Σ (−1)^j q^{j+1}(−q)_j, ends at ζ, and the first, Σ a_m, has poles there. At odd order the first form converges at ζ, geometrically, and the second does not end. In both cases the value is the one that the continuation to negative indices predicts (Corollary 51 (a)).
2. *Even order in Theorem 194.* There φ(ζ) = −Σ_{−M≤m<0} a_mV_e^{(m)} + Δ_e, and the sum is 2·Σ_{i<M} (−1)^i P(i)·(V_{−e}^{(i)} − 1): the weights 2(−1)^i P(i) are the terms of lim Ψ (Theorem 199), each multiplied by a partial sum of V_{−e} minus 1. V_e itself has no finite radial limit to put next to it (its terms have poles at ζ), and the place of 4Ψ°V_e° is taken by Δ_e.
3. *The rates.* The differences Ψ(ζe^{−t}) − lim are O(t) in all cases computed, with constants that grow with N (175 at N = 12, 33 at N = 15): the limit is seen only for t well below 1/N².

**What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the checks of Theorems 199, 200 at t = 0.02, 0.01, 0.005 for all N ≤ 15 | the quotients (Ψ − limit)/t grow for N ≥ 8 (N = 10: 3.8, 87, 171) | not yet the limit: the terms with j ≥ M are of the size tN·P(j), and t must be well below 1/N²; the checks use t = 0.4/N², …, 0.05/N² |
| a bound for the tail at even order with each factor that is not small replaced by a constant | the sum over the blocks is Σ_B G^B·(tN)^B·B!, which diverges for every t | the factors that are not small must be taken a period at a time (Π_c (1 + ζ^c w) = 1 − w^N), which is Lemma P174 (a) of v180 |

**Open.** The check by the second instance. V_e at the roots of even order. The asymptotics of the two limits for large N (Ψ(ζ) ≈ −e^{iπ/4}·N^{1/2}·e^{iπN/3} at even N and one third of it at odd N; Observations M71, M72): proved in v193 (Theorem 203, Corollary 54), from a formula for Ψ with Dawson's function, not from the finite sums. The literature on identities of this kind.

## Scripts

`psi_star/v191/radial.py` with `run_log.txt` (9 checks, 25 seconds; mpmath); `psi_star/v191/README.md`.
