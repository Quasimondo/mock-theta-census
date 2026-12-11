# Mock theta search: addendum v178 (two factors 1/(−q) at the roots of unity of even order, one variable with an odd quadratic coefficient: its blocks of N terms alternate, and the contour of v176 and v177 shows that its sum is minus the sum of its terms continued to negative indices, up to a power of t; this gives the limits of 144 census functions of R type in 15 classes, all with the exponent 1/60, as finite sums of the fifth-order constants; it contains the classes (1, ±1, 2) of v166 to v168 with a new and uniform proof, and it completes the functions that stay below the termwise bound)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v177.md`. Task: open item 3 of v176, the functions of R type below the termwise bound at the roots of even order.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v178/check_v178.py`, own code from the text; nothing from `alternating.py`; under two minutes). The 15 classes with 144 functions (two factors 1/(−q), one quadratic coefficient odd, the other 2) and their 186 census cells at roots of even order, all 1/60. **Lemma P172** (a): Φ⁻(ε)/E extrapolates to φ^{1/2}λ_{ε+N} at −1 and i for ε = −4, …, 4; (b) D_r(k) at integers on both sides of Nk + r = 0; (d) on the line κ = −J − ½ the bound holds up to a constant (largest excess 3.96 in the logarithm, J = 1, 2, 3, N = 2, 4). **Theorem 181** and **Observation M54** (a): |I_g + Σ_{j≤NJ} c_j(g)| for the four samples and J = 1, 2, 3 as in the table, all to the printed digits. **Theorem 182**: f/f₀ at q = −e^{−t} for all 144 functions from the double sums (the sum over the odd variable as a polynomial in the block index evaluated at a real point), two Richardson steps: every class within its error in the table (largest 4.4·10⁻⁴), each limit C_f(−1)/Λ₀(−1) real and of the form ±2φ^k with the exponents of the table; at ζ = i the six functions within 1.6·10⁻⁴; S on a 401 × 301 grid: 0.349 (α = 3, b = −1), 0.164 (b = 1, 2), −1.809 for α = 1 (the bound −π²/6 holds); **Observation M54** (c): the smallest |C_f| for N ≤ 20 is 1.8366, d966 at −1, equal to 2φ^{−3/2}|Λ₀(−1)|. **Corollary 43** follows as stated; part (ii) rests on the numerical value of S, as the addendum says. The proofs were read: P172 (a) (the sign inside a block, (−1)^c = ζ^{Nc/2}, the relation Φ⁻(ε) + Φ⁻(ε + 2) = 2 − q^{1+ε/2}Φ⁻(ε + 4)), (b), (c) (monotone pieces, Π_c(1 + wζ^c) = 1 − w^N, ∫ log|1 − e^{−iΘ−s}| = −Re Li₂), (d) (the J factors with ζ^{i′} = 1 of size O(t(1 + |τ|))); Theorem 181 (the phase identity with δ odd, the terms at negative h, (α/2 − ¼)Θ₀ = π/4); Theorem 182 (T_g(ε)q^{−bjg} = T_g(ε − 2bj), J = 5, the bound S ≤ −π²/6 for α = 1). No gap, and no slip of my own this time.

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Corollary 43** (`15` classes, `144` R-type functions, `186` even-order cells all `1/60`, `max err 2.89·10⁻⁹`); **Lemma P172** (a)–(d) verified (exact recurrence to `q¹⁵⁰`, limits at `−1, i, e(1/6)`, `(b) < 10⁻³⁵`, line max log excess `1.28`); **Theorem 181** / **Observation M54** (a) (all `4 × 3 × 3` cases match table digits and `O(t^J)`); **Theorem 182** / **M54** (b) (all `144` at `−1` `max rel err 4.39·10⁻⁴`, `6` at `i` `1.64·10⁻⁴`); and **M54** (c) **extended to all even `N ≤ 28`** (`12,528` values of `C_f`: zero vanishings, `min = 1.8366` at `d966, −1`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical**.

Notation of v168 and v173. ζ is a primitive root of unity of even order N = 2M, q = ζe^{−t}, t → 0⁺. Both factors are 1/(−q). One variable, h, has an odd quadratic coefficient α (the alternating variable), with the linear coefficient δ (odd) and the sign σ; the other, g, has the quadratic coefficient 2 (the growing variable), with the linear coefficient ε (even) and the sign σ′; b couples them:

    f = Σ_{g,h≥0} σ′^g σ^h q^{g²+εg/2 + bgh + (αh²+δh)/2}/((−q)_g(−q)_h) = Σ_g σ′^g T_g(ε)·I_g,     I_g = Σ_h σ^h q^{(αh²+δh)/2+bgh}/(−q)_h,

with T_g(ε) = q^{g²+εg/2}/(−q)_g. For a census class (a, b, 2; s₁, s₂) with a odd: (α, δ, σ) = (a, d, s₁) and (ε, σ′) = (e, s₂); for (2, b, c; s₁, s₂) with c odd: (α, δ, σ) = (c, e, s₂) and (ε, σ′) = (d, s₁). Further

- Φ^±(ε) = Σ_g (±1)^g T_g(ε), so Φ⁺ = Φ; E = Σ_b T_{Nb}(0); λ_ε = lim Φ(ε)/E as in v168; A(u) = π²/6 − Li₂(e^{−u});
- the terms of I_g continued to h = −j, j ≥ 1: c_j(g) = 2σ^j·q^{((α−1)j²−(δ−1)j)/2−bjg}·(−q)_{j−1};
- for 0 ≤ r < N: D_r(k) = (−e^{−Ntk}q^{r+1}; q)_∞/(−q; q)_∞, an entire function of k;
- Θ₀ = π/(2α − 1), and

      S = sup_{U,V≥0} (−αU²/2 − bUV − V² + A(V) + π²/6 − Re Li₂(e^{−U−iΘ₀})) + αΘ₀²/2 − πΘ₀.

---

## 0. Summary

1. **Lemma P172 (proved, given the proof of Theorem 161 and Lemma P162 of v168; §1).** (a) Φ⁻(ε)/E → λ⁻_ε(ζ) = φ^{1/2}·λ_{ε+N}(ζ) for every even ε, and |Φ⁻(ε)| ≤ (C/t²)·e^{π²/(15N²t)}. (b) D_r(k) = 1/(−q)_{Nk+r} for integers k with Nk + r ≥ 0, and D_r(k) = 2q^{−j(j−1)/2}(−q)_{j−1} if Nk + r = −j < 0. (c) For k = κ + iτ with κ ≥ −J − ½ and Θ = N²t|τ| ≤ 2π: |D_r(k)| ≤ (C/t^p)·exp((π²/6 − Re Li₂(e^{−U⁺−iΘ}))/(N²t)), U = N²tκ. (d) On the line κ = −J − ½: |D_r(k)| ≤ C·t^{J−1}(1 + |τ|)^J·e^{(πΘ/2−Θ²/4)/(N²t)}.
2. **Theorem 181 (the alternating sum; proved, given Lemma P172; §2).** For J ≥ 1 and all g ≥ 0, with v = gt and V = Nv:

       I_g = −Σ_{j=1}^{NJ} c_j(g) + R_g,     |R_g| ≤ C·e^{C₁v}·t^{J−1} + (C/t^p)·e^{C₁v}·exp((W(V) + αΘ₀²/2 − πΘ₀)/(N²t)),

   where W(V) = sup_{U≥0} (−αU²/2 − bVU + π²/6 − Re Li₂(e^{−U−iΘ₀})). The sum over h ≥ 0 is minus the sum of the same terms over h < 0, as an asymptotic expansion.
3. **Theorem 182 (proved, given Theorem 181, Lemma P172 and Theorem 161 of v168; §3).** If S < π²/15, then

       f/E → C_f(ζ) = −2·Σ_{j=1}^{M} σ^j·ζ^{((α−1)j²−(δ−1)j)/2}·(−ζ; ζ)_{j−1}·λ^{σ′}_{ε−2bj}(ζ),

   and where C_f(ζ) ≠ 0, t·log|f| → π²/(15N²): κ(ζ) = 1/60. At ζ = −1: C_f = −2σ·(−1)^{(α−δ)/2}·λ^{σ′}_{ε−2b}(−1), which is not 0, and f/f₀ is ±2φ^k for σ′ = +1 and ±2φ^{k+1/2} for σ′ = −1, with an integer k. For α = 1 and |b| ≤ 1 the hypothesis holds (S ≤ −π²/6).
4. **Corollary 43 (§4).** The census has 15 classes of this kind with 144 functions, all of R type, with the measured exponent 1/60 in all 186 cells at roots of even order. (i) **(proved)** For the six classes with α = 1 (36 functions: the classes A and B of v166, their sign twists (1, −1, 2; +, +) and (1, 1, 2; −, +), and (2, ±1, 1; −, +)) Theorem 182 applies; for A and B it is Theorems 157, 160 and Corollary 35 of v166 to v168 with another proof. (ii) **(proved, given Lemma P173 (b) of v179, which proves the inequality S < π²/15 by bounds on the cells of a grid)** For the nine classes with α = 3 (108 functions) S ≤ 0.359 (b = −1) and S ≤ 0.171 (b = 1, 2), against π²/15 = 0.658; on the grid of the script here S = 0.35 and 0.16. (iii) With v176: every sign-twist function of the census that grows below the termwise bound is now explained: 166 of the class "neither" and 28 of R type at q = 1 (Theorem 176), 144 of R type at the roots of even order.
5. **Observation M54 (verified; §4).** (a) The remainder of Theorem 181 with J = 1, 2, 3 is of the order t^J in four samples at ζ = −1 and i. (b) All 144 functions at q = −e^{−t}: f/E extrapolates to C_f(−1) within 4.4·10⁻⁴ (relative); six functions at ζ = i within the error of §4. (c) C_f(ζ) ≠ 0 for all 144 at the primitive roots of even order N ≤ 20.

---

## 1. The continuation and the signed fifth-order sums

**Lemma P172 (proved, given the proof of Theorem 161 and Lemma P162 of v168).** The statements of §0 item 1; C and p depend on N and J.

*Proof.* (a) In the proof of Theorem 161 of v168 the sign enters only inside a block: (−1)^{Nb+c} = (−1)^c, since N is even. So the ratios inside a block are (−1)^c·A_{c,ε}(y, t), the ratio of blocks and the bounds are unchanged, and Φ⁻(ε)/E → Λ⁻_ε = Σ_{c<N} (−1)^c ζ^{c²+εc/2}x^{2c+ε/2}/(−ζx; ζ)_c for ε ≥ 0, with x = φ^{−1/N}. Since (−1)^c = ζ^{Nc/2}, Λ⁻_ε = x^{−N/2}·Λ_{ε+N} = φ^{1/2}Λ_{ε+N}. For ε < 0: Φ⁻(ε) + Φ⁻(ε + 2) = 2 − q^{1+ε/2}Φ⁻(ε + 4) (Lemma P156 of v161), and φ^{1/2}λ_{ε+N} satisfies the limit of this relation, because ζ^{N/2} = −1 turns the recurrence of λ at ε + N into it.

(b) For Nk + r = m ≥ 0: (−q^{m+1}; q)_∞/(−q; q)_∞ = 1/(−q)_m (here e^{−Ntk} = q^{Nk}). For m = −j: (−q^{1−j}; q)_∞/(−q; q)_∞ = Π_{i=1−j}^{0} (1 + q^i) = 2·Π_{i=1}^{j−1} (1 + q^{−i}) = 2q^{−j(j−1)/2}(−q)_{j−1}.

(c) By Lemma P162 (d), 1/|(−q; q)_∞| ≤ (C/t)·e^{π²/(6N²t)}. For the numerator put ϑ = Ntτ and F_c(x) = log|1 + ζ^c e^{−iϑ}e^{−x}|. As a function of e^{−x} each F_c is monotone on at most two intervals, and F_c ≤ log 2 for x ≥ 0. For such a function the sum over the points of a progression with step Nt is at most (1/(Nt))·∫ F_c + 2·log 2 (on an interval where it decreases compare each term with the integral to its left, where it increases with the integral to its right). With Π_{c<N} (1 + wζ^c) = 1 − w^N for even N, Σ_c F_c(x) = log|1 − e^{−iΘ}e^{−Nx}|, and ∫_y^∞ log|1 − e^{−iΘ−s}|ds = −Re Li₂(e^{−y−iΘ}). The finitely many factors with |e^{−Ntk}q^i| > 1 (for κ < 0) are at most 3 each, and replacing the lower limit N²tκ + Nt(r + 1) by U⁺ costs a power of t at most.

(d) At k = −J − ½ + iτ: e^{−Ntk}q^i = −e^{−iϑ}q^{i−NJ−M}, because e^{Nt(J+½)} = e^{t(NJ+M)} and ζ^{NJ+M} = −1. So

    (−e^{−Ntk}q^{r+1}; q)_∞ = Π_{i=r+1−NJ−M}^{0} (1 − e^{−iϑ}q^i)·(e^{−iϑ}q; q)_∞.

The finite product contains the factors with i = 0, −N, …, −N(J − 1), each of modulus at most |ϑ| + e^{NJt} − 1 ≤ Nt(|τ| + 2J), and its other factors are at most 3. As in (c), |(e^{−iϑ}q; q)_∞| ≤ C·e^{−Re Li₂(e^{−iΘ})/(N²t)}, and Re Li₂(e^{iΘ}) = π²/6 − πΘ/2 + Θ²/4 for 0 ≤ Θ ≤ 2π (**classical**). ∎

---

## 2. The alternating sum

**Theorem 181 (proved, given Lemma P172).** The statement of §0 item 2.

*Proof.* Write h = Nk + r. For every integer k, σ^{Nk+r}·ζ^{E₁(Nk+r)+b(Nk+r)g} = σ^r ζ^{E₁(r)+brg}·(−1)^k with E₁(h) = (αh² + δh)/2: indeed E₁(Nk + r) − E₁(r) = (N/2)·(αNk² + 2αkr + δk), ζ^{N/2} = −1, and αNk² + 2αkr + δk ≡ k mod 2 because N is even and δ is odd. Put

    g_r(k) = σ^r ζ^{E₁(r)+brg}·e^{−t(E₁(Nk+r)+b(Nk+r)g)}·D_r(k),

an entire function of k. By Lemma P172 (b), (−1)^k g_r(k) is the term of I_g at h = Nk + r if h ≥ 0, and it is c_j(g) if h = −j < 0. The residue theorem for g_r(k)·π/sin(πk) on the rectangle with the corners −J − ½ ± iτ₀, K + ½ ± iτ₀, τ₀ = Θ₀/(N²t), summed over r, gives for K → ∞

    I_g + Σ_{j=1}^{NJ} c_j(g) = (the integrals over the left side) + (the integrals over the horizontal sides).

*The horizontal sides.* As in Theorem 178, |e^{−t(E₁(Nk+r)+b(Nk+r)g)}| = exp((−αU²/2 − bVU + αΘ²/2)/(N²t))·e^{O(|U|+v)}, so with Lemma P172 (c) and |1/sin(πk)| ≤ 4e^{−πΘ₀/(N²t)} these integrals are at most (C/t^{p+1})·e^{C₁v}·exp((W(V) + αΘ₀²/2 − πΘ₀)/(N²t)).

*The left side.* There |1/sin(πk)| = 1/cosh(πτ) ≤ 2e^{−π|τ|}, and by Lemma P172 (d) the integrand is at most

    C·t^{J−1}(1 + |τ|)^J·e^{C₁v}·exp((α/2 − ¼)N²tτ² − π|τ|/2) ≤ C·t^{J−1}(1 + |τ|)^J·e^{C₁v}·e^{−π|τ|/4},

since (α/2 − ¼)N²t|τ| ≤ (α/2 − ¼)Θ₀ = π/4. ∎

*Remarks.* 1. The roles of the three exponential factors: the Gaussian grows like e^{αΘ²/(2N²t)} off the axis, the continued factor 1/(−q) like e^{(πΘ/2−Θ²/4)/(N²t)} at most, and 1/sin decays like e^{−πΘ/(N²t)}. For a factor (−q)_h (v176) the middle term was e^{Θ²/(4N²t)}; for 1/(−q)_h half of the decay of 1/sin is used up, which is why the left side gives a power of t and not an exponentially small term.

2. Compare v166: there the expansion of σ_r and π_k in the weights (−q)_{j−1} came from a formula for G(z) and its q-difference equation, for α = 1 only. The c_j(g) are those terms (for α = 1 their sum is −P^{(NJ)}(z) of Lemma P159 of v166 at z = q^{(δ+1)/2+bg}), now read as the terms of the series at negative indices. The remainder is O(t^{J−1}) by the proof; comparing J with J + 1 gives O(t^J)·e^{C₁v} for its first part, since c_j(g) = O(t^J)·e^{C₁v} for j > NJ (as in Theorem 183 of v179), and t^J is the order in the samples of §4.

---

## 3. The limits

**Theorem 182 (proved, given Theorem 181, Lemma P172 and Theorem 161 of v168).** The statement of §0 item 3.

*Proof.* Σ_g σ′^g T_g(ε)·c_j(g) = 2σ^j q^{((α−1)j²−(δ−1)j)/2}(−q)_{j−1}·Φ^{σ′}(ε − 2bj), because T_g(ε)q^{−bjg} = T_g(ε − 2bj). So by Theorem 181 with J = 5

    f = −2·Σ_{j=1}^{5N} σ^j q^{((α−1)j²−(δ−1)j)/2}·(−q)_{j−1}·Φ^{σ′}(ε − 2bj) + Σ_g σ′^g T_g(ε)·R_g.

By Lemma P162 (d), |T_g(ε)| ≤ (C/t)·e^{(−V²+A(V))/(N²t)}·e^{|ε|v/2} with V = N·gt, and Σ_g |T_g(ε)|e^{C₁v} ≤ (C/t²)·e^{π²/(15N²t)}. So the first part of R_g contributes O(t²)·e^{π²/(15N²t)} and the second at most (C/t^{p+2})·e^{S/(N²t)}; both are o(E), since |E| ≥ c·t·e^{π²/(15N²t)} (Theorem 161 (i)) and S < π²/15. In the sum over j: for j ≤ M the term divided by E tends to the term of C_f(ζ) (Theorem 161 (iii), Lemma P172 (a)); for j > M, (−q)_{j−1} → (−ζ; ζ)_{j−1} = 0 while Φ^{σ′}(ε − 2bj)/E converges. The exponent follows from f = (C_f(ζ) + o(1))·E and c·t·e^{π²/(15N²t)} ≤ |E| ≤ (C/t²)·e^{π²/(15N²t)}.

*ζ = −1.* M = 1 and only j = 1 is left: C_f = −2σ·ζ^{(α−δ)/2}·λ^{σ′}_{ε−2b}. With λ(e) = λ_e(−1)/λ₀(−1): λ(4k) = φ^{−k} and λ(4k + 2) = −φ^{1−k} for all integers k (Corollary 34 of v167 and Λ_{e+2N} = Λ_e/φ, Lemma P163 of v169, with the recurrence downwards), and λ⁻_ε = φ^{1/2}λ_{ε+2}. None is 0.

*α = 1, |b| ≤ 1.* Θ₀ = π, and π²/6 − Re Li₂(−e^{−U}) ≤ π²/6 + π²/12. Also −U²/2 + |UV| − V² ≤ −V²/2 and A(V) − V²/2 ≤ π²/12 (the maximum, at V = log 2). So S ≤ π²/12 + π²/4 + π²/2 − π² = −π²/6. ∎

*Remarks.* 1. **The rule at even order for two factors 1/(−q).** From one block of N terms to the next the phase changes by (−1)^δ for the variable with (α, δ). So a variable with an odd coefficient alternates and a variable with an even coefficient does not; the sign s = ±1 plays no role in this, since s^N = 1. Both even: the termwise bound is attained (Theorem 170 of v174). One odd: the alternating variable contributes its terms at negative indices, of which only the first M survive at ζ, and the other variable grows like a fifth-order function: exponent 1/60 (Theorem 182). Both odd: the census finds these functions bounded at all probed roots (the classes (1, ±1, 3), (3, ±1, 1), (3, ±1, 3), (3, 2, 3)); they are bounded, with the limit f^♭(ζ), the sum of the terms at negative indices in both variables (Theorem 184 of v179, by a contour in two variables).

2. **Compare the odd roots.** There a factor (−q) with a sign alternates and a factor 1/(−q) never does (v177). At even order it is the factor 1/(−q) with an odd coefficient. In both cases the sum of an alternating variable is a boundary term: there the value of a divergent geometric series, here the terms at negative indices.

---

## 4. The census and the numerics

**Corollary 43.** The statements of §0 item 4, with the labels given there.

*Proof.* The classes and counts are in `alternating.py`, part 0. (i) Theorem 182 with its last statement. For B: (α, δ, σ, b) = (1, 2r − 1, +, 1) gives −2Σ_j (−ζ; ζ)_{j−1}ζ^{j(1−r)}λ_{e−2j}; for A: (1, 2k₀ − 1, −, −1) gives 2Σ_j (−1)^{j−1}(−ζ; ζ)_{j−1}ζ^{j(1−k₀)}λ_{e+2j}; these are the limits of Corollary 35 of v168. (ii) S is evaluated on a grid of 101 × 81 points in `alternating.py`, part 1; that is not a proof of the inequality, and the proof is Lemma P173 (b) of v179 (the monotonicity of the two functions under the supremum and bounds on 10⁶ cells). (iii) By Observation M49 of v173 with the counts of v176 and of part 0: the 172 functions of R type below the bound are the 28 of Theorem 176 and these 144. ∎

**Observation M54 (verified).** The statement of §0 item 5.

`psi_star/v178/alternating.py` (ball arithmetic).

(a) |I_g + Σ_{j≤NJ} c_j(g)| for J = 1, 2, 3:

| ζ | (α, δ, σ, b), g | N²t = 0.04: J = 1, 2, 3 | N²t = 0.02 | N²t = 0.01 |
| --- | --- | --- | --- | --- |
| −1 | (1, 1, +, 1), g = 3 | 4.5·10⁻², 2.8·10⁻³, 2.9·10⁻⁴ | 2.1·10⁻², 6.5·10⁻⁴, 3.3·10⁻⁵ | 1.0·10⁻², 1.6·10⁻⁴, 3.9·10⁻⁶ |
| −1 | (3, 1, −, −1), g = 2 | 3.6·10⁻², 1.5·10⁻³, 2.2·10⁻⁴ | 1.9·10⁻², 5.3·10⁻⁴, 2.3·10⁻⁵ | 9.8·10⁻³, 1.4·10⁻⁴, 3.3·10⁻⁶ |
| i | (1, 3, −, −1), g = 5 | 3.8·10⁻², 2.2·10⁻³, 2.0·10⁻⁴ | 2.0·10⁻², 5.7·10⁻⁴, 2.8·10⁻⁵ | 9.9·10⁻³, 1.5·10⁻⁴, 3.6·10⁻⁶ |
| i | (3, −1, +, 2), g = 1 | 3.9·10⁻², 1.8·10⁻³, 8.1·10⁻⁵ | 2.0·10⁻², 5.5·10⁻⁴, 2.4·10⁻⁵ | 9.9·10⁻³, 1.4·10⁻⁴, 3.4·10⁻⁶ |

|I_g| is about 2 in the four samples (the first term c₁ has the modulus 2 to leading order). Halving t divides the remainder by about 2^J.

(b) At q = −e^{−t}, N²t = 0.04, 0.02, 0.01, two Richardson steps; f/f₀ → C_f(−1)/Λ₀(−1):

| class (a, b, c; s₁, s₂) | functions | largest relative error | the values of f/f₀ in the class |
| --- | --- | --- | --- |
| (1, −1, 2; −, +), the class A | 6 | 1.2·10⁻⁵ | ±2/φ, ±2, ±2φ |
| (1, −1, 2; +, +) | 6 | 2.2·10⁻⁵ | ±2/φ, ±2, ±2φ |
| (1, 1, 2; −, +) | 6 | 1.4·10⁻⁴ | ±2, ±2φ, ±2φ² |
| (1, 1, 2; +, +), the class B | 6 | 2.0·10⁻⁴ | ±2, ±2φ, ±2φ² |
| (3, −1, 2; −, +) | 12 | 1.3·10⁻⁴ | ±2/φ, ±2, ±2φ |
| (3, 1, 2; −, +) | 12 | 5.9·10⁻⁵ | ±2, ±2φ, ±2φ² |
| (3, 2, 2; −, +) | 12 | 4.4·10⁻⁴ | ±2, ±2φ, ±2φ² |
| (2, −1, 1; −, +) | 6 | 2.8·10⁻⁵ | ±2φ^{−3/2}, ±2φ^{−1/2}, ±2φ^{1/2} |
| (2, 1, 1; −, +) | 6 | 2.1·10⁻⁴ | ±2φ^{−1/2}, ±2φ^{1/2}, ±2φ^{3/2} |
| (2, −1, 3; −, +) | 12 | 1.1·10⁻⁴ | ±2φ^{−3/2}, ±2φ^{−1/2}, ±2φ^{1/2} |
| (2, −1, 3; +, +) | 12 | 9.9·10⁻⁵ | ±2/φ, ±2, ±2φ |
| (2, 1, 3; −, +) | 12 | 5.1·10⁻⁵ | ±2φ^{−1/2}, ±2φ^{1/2}, ±2φ^{3/2} |
| (2, 1, 3; +, +) | 12 | 4.6·10⁻⁵ | ±2, ±2φ, ±2φ² |
| (2, 2, 3; −, +) | 12 | 3.9·10⁻⁴ | ±2φ^{1/2}, ±2φ^{3/2}, ±2φ^{5/2} |
| (2, 2, 3; +, +) | 12 | 3.2·10⁻⁴ | ±2, ±2φ, ±2φ² |

For the classes A and B these are the twelve limits of Corollary 34 of v167. The half-integer powers of φ occur where the growing variable carries the sign (σ′ = −1).

At ζ = i, N²t = 0.04, 0.02, 0.01: d259, d53, d2973, d3511, d1660, d1054 (the classes B, (1, −1, 2; +, +), (3, −1, 2), (3, 2, 2), (2, −1, 3; −, +), (2, 1, 1)) agree with C_f(i) within 1.6·10⁻⁴ (relative) after extrapolation.

(c) The smallest |C_f(ζ)| over the 144 functions and the primitive roots of even order N ≤ 20 is 1.837, at ζ = −1 (d966: 2φ^{−3/2}·|Λ₀(−1)|).

---

## 5. Remarks

1. **What is settled for the sign-twist functions of the census (916, no coupling factor).** At q = 1: all (v176). At the roots of odd order: the functions bounded there have the radial limit f°(ζ) (v165, v177); the growing ones are done for the class C and for two factors (−q) with a sign (v172, v177), and for the other 222 + 6 in v181. At the roots of even order: two factors 1/(−q) with both coefficients even (v171, v174, v175), one odd (here) or both odd (v179); (−q)_m, 1/(−q)_n with c = 2 (v174). The classes with a factor (−q) and c ≠ 2 or two factors (−q), which the census finds bounded at even order or did not probe: v180 (Theorems 185 to 187 there). So at even order every one of the 916 has a proved leading behaviour, up to the vanishing of constants.

2. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the hypothesis in the crude form κ_term(even) < 1/60 + 1/(16(2α − 1)), from the full off-axis growth e^{(πΘ/2−Θ²/4)/(N²t)} of the continued factor | holds for α = 1 and for (3, 1, 2), (3, 2, 2), fails for (3, −1, 2) and (2, −1, 3): 0.0372 against 0.0292 | the growth of the continued factor depends on U; with π²/6 − Re Li₂(e^{−U−iΘ}) in place of its supremum the hypothesis S < π²/15 holds for all classes (0.35 against 0.66) |
| the test "remainder of Theorem 181 decreases with J" at N²t = 0.08 | failed for α = 3: 3.5·10⁻³, 5.7·10⁻², 6.1·10⁻² for J = 1, 2, 3 | the expansion is asymptotic; at N²t = 0.08 the exponentially small part is not small yet. The script tests at N²t ≤ 0.04 |
| the limits at ζ = i from N²t = 0.08, 0.04, 0.02 | extrapolated error 1.1·10⁻² | the script uses 0.04, 0.02, 0.01 there |
| a second run of the script started while the first was still writing the log | garbled log, again (see v177) | the script was rerun alone |

---

## 6. Open

1. A check of this addendum by the second instance.
2. A proof of S < π²/15 for α = 3: done in v179 (Lemma P173 (b), Corollary 45 there), by a finite computation with the margin 0.30.
3. Two factors 1/(−q) with both quadratic coefficients odd at the roots of even order (the census: bounded): done in v179 (Theorems 183, 184 there) for all 126 functions, by the contour in both variables at once.
4. C_f(ζ) ≠ 0 for every even N (checked for N ≤ 20).
5. Open items 4, 5 of v176 (expansions in t; the functions with a factor 1/(q)_n or the coupling factor).

## Scripts

`psi_star/v178/alternating.py` with `run_log.txt` (2 minutes; python-flint, scipy, mpmath; reads `census2/`, writes nothing); `psi_star/v178/README.md`.
