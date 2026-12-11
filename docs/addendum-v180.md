# Mock theta search: addendum v180 (a factor (−q) at the roots of unity of even order: the weights (−q)_g vanish at ζ for g ≥ N/2, so the sum over such a variable is finite up to any power of t; with the alternating sum of v178 this gives 272 census functions as bounded there with an explicit limit; two factors (−q) give the terminating series at ζ itself, 200 functions; Theorem 171 of v174 holds with a sign on the growing variable, 66 functions; with v179 all 916 sign-twist functions of the census now have a proved leading behaviour at every root of even order)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v179.md`. Task: open item 5 of v179, the classes with a factor (−q) at the roots of even order outside Theorem 171 of v174.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v180/check_v180.py`, own code from the text; nothing from `truncating.py`; one minute). The 62 classes with 616 functions: cases A 272, B 200, C 144 (66 with a sign on the growing variable); the census at even order: 128 functions of case A in 1,536 cells, all 0; 66 of case C in 126 cells, all 1/60; case B not probed. **Lemma P174** (a): with the factor t^{−1/2} the maximum over g of log|(−q)_g| + A(Ntg)/(N²t) is bounded as t falls by 16 (N = 2, 4, 6); without it it grows by 0.69 and 0.92 for N = 4, 6, that is like t^{−1/4} and t^{−1/3}, as in the table of §5; (b) (−ζ; ζ)_g = 0 exactly for g ≥ M (N ≤ 20); (c) the quotients by t^{G/N−1/2} fall like t^{1/2}. **Lemma P175**: the twelve forms of case A; b ≥ 0 or α = 1 with a_g ≥ b² except for (a_g, −1, 3), where my cells give −0.4470 (grid value −0.4498) for a_g = 1, 2, 3. **Theorems 185** and **186** with **Observation M56** (a): the nine samples as in the table, with the orders of the table (2.70 the smallest for J = 3); (b): all 272 functions of case A within 6.1·10⁻⁵ of the sum with g < 6, j ≤ 6 (limit +2 for 136), all 200 of case B within 2.6·10⁻⁵; the seven functions at other roots as in the table. **Theorem 187**: −φ^{3/2}, φ^{−1/2}, −φ^{1/2} at q = −1; all 144 functions of case C extrapolate to their constants within 2.2·10⁻⁴ at q = −1, four at i within 8.7·10⁻⁵ (my four; the text has 6.8·10⁻⁵ for its four). **M56** (c): smallest moduli 0.758 (case A, 12,240 values), 0.350 (case B), 1.335 (Theorem 187, d1583 at i). **Corollary 46** follows: 126 + 272 + 200 = 598, 144 + 144 = 288, 30. The proofs were read: P174 (a) (the residue class c = M with x_K > tg and −F_M ≤ log(1/x) + x, Π_c(1 + ζ^c w) = 1 − w^N), (c) (A(V) ≥ V + V·log(1/V), h(g + 1)/h(g) ≤ (Nt(g + 1))^{1/N}); P175; Theorem 185 (J₁ = J + 3, Ψ_F ≤ C − (a_gα − b²)V²/(2α)); Theorem 186; Theorem 187 (only Φ^{σ′}/E → λ^{σ′} is new). No gap. Two slips of my own, both of reading (pattern E of `docs/checking-pitfalls.md`): I first tested P174 (a) for a constant maximum where the lemma says bounded above (for N = 2 it falls), and I first took the smallest constant over all 144 functions of case C (1.168, which is |Λ₄(−1)| of Theorem 171) where the text means the 66 of Theorem 187.

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Corollary 46** (`62` classes / `616` functions: `A = 272`, `B = 200`, `C = 144`, `916 = 598 + 288 + 30`); **Lemma P174** (a)–(c) verified with **(b) extended to even `N ≤ 30`**; **Lemma P175** certified independently on `10⁶` cells in Arb ball arithmetic (`S_F ≤ −0.4470`, grid `−0.4498`); **Theorems 185, 186** / **Observation M56** (a), (b) (all `9` samples; at `q = −e^{−0.005}` all `272` A `max err 6.08·10⁻⁵`, all `200` B `2.61·10⁻⁵`); **Theorem 187** (all `144` C at `−1` `max rel err 2.21·10⁻⁴`, `4` signed C at `i` `8.68·10⁻⁵`); and **M56** (c) **extended to all even `N ≤ 24`** (zero vanishings: `min = 0.7579` A, `0.3504` B, `1.3347` C signed).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical**.

Notation of v178 and v179. ζ is a primitive root of unity of even order N = 2M, q = ζe^{−t}, t → 0⁺. The functions are

    f = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+dm)/2 + bmn + (cn²+en)/2}·F₁(m)F₂(n),     F = (−q)_k or 1/(−q)_k,     ac > b²,

with at least one factor (−q). Three cases:

- **A**: one factor (−q), the other 1/(−q) with an odd quadratic coefficient;
- **B**: two factors (−q);
- **C**: one factor (−q), the other 1/(−q) with the quadratic coefficient 2.

In the cases A and C the variable with (−q) is called g, with the coefficients (a_g, d_g) and the sign s_g, and the other one h, with (α, δ) and the sign σ (in case C: (2, ε) and σ′). So for a census class (a, b, c; s₁, s₂) with F₁ = (−q): (a_g, d_g, s_g) = (a, d, s₁), (α, δ, σ) = (c, e, s₂); with F₂ = (−q) the roles are exchanged. Then

    f = Σ_{g≥0} T_g·I_g,     T_g = s_g^g q^{(a_g g²+d_g g)/2}(−q)_g,     I_g = Σ_{h≥0} σ^h q^{(αh²+δh)/2+bgh}/(−q)_h,

and I_g is the alternating sum of v178, with c_j(g) = 2σ^j·q^{((α−1)j²−(δ−1)j)/2−bjg}·(−q)_{j−1}, its term at h = −j. Further A(V) = π²/6 − Li₂(e^{−V}), R(U; Θ) = π²/6 − Re Li₂(e^{−U−iΘ}), Θ₀ = π/(2α − 1), W(α) as in v179, and

    S_F = sup_{U,V≥0} (−αU²/2 − bUV − a_gV²/2 − A(V) + R(U; Θ₀)) + αΘ₀²/2 − πΘ₀.

Φ^±(ε), E, λ_ε and λ⁻_ε = φ^{1/2}λ_{ε+N} are those of v168 and v178.

---

## 0. Summary

1. **Lemma P174 (the weights (−q)_g; proved; §1).** (a) |(−q)_g| ≤ C·t^{−1/2}·exp(−A(Ntg)/(N²t)) for all g ≥ 0 and 0 < t ≤ 1. (b) For bounded g: |(−q)_g| ≤ C·t^{⌊(g+M)/N⌋}; and (−ζ; ζ)_g = 0 exactly for g ≥ M. (c) For real a > 0, C₁ ≥ 0 and an integer G ≥ 0: Σ_{g≥G} e^{−atg²/2+C₁tg}·|(−q)_g| ≤ C·t^{G/N−1/2}.
2. **Lemma P175 (the inequality S_F < 0; proved for b ≥ 0 and for α = 1; for α = 3 and b = −1 proved, given the computation of §1 on the cells of a grid).** If b ≥ 0: S_F = W(α). If α = 1 and a_g ≥ b²: S_F ≤ −π²/4. If α = 3, b = −1 and a_g = 1, 2, 3: S_F ≤ −0.446. These are the twelve forms (a_g, b, α) of case A in the census.
3. **Theorem 185 (case A; proved, given Lemma P174 and Theorem 181 of v178; §2).** Let α be odd and S_F < 0. Then for every J ≥ 0

       f = −Σ_{g=0}^{NJ−1} Σ_{j=1}^{NJ} T_g·c_j(g) + O(t^J).

   So f is bounded on the radius at ζ, it has an asymptotic expansion in powers of t to all orders, and

       f(ζe^{−t}) → f^♮(ζ) = −2·Σ_{g=0}^{M−1} Σ_{j=1}^{M} s_g^g σ^j·ζ^{(a_g g²+d_g g)/2 + ((α−1)j²−(δ−1)j)/2 − bjg}·(−ζ; ζ)_g(−ζ; ζ)_{j−1}     in ℤ[ζ].

   At ζ = −1: f^♮(−1) = −2σ(−1)^{(α−δ)/2} = ±2. The sign s_g and the parity of a_g play no role.
4. **Theorem 186 (case B; proved, given Lemma P174; §2).** For two factors (−q) and every J ≥ 0: f = Σ_{m,n<NJ} s₁^m s₂^n q^{E(m,n)}(−q)_m(−q)_n + O(t^J), with E(m, n) the exponent above. So f(ζe^{−t}) → f(ζ) = Σ_{m,n<M} s₁^m s₂^n ζ^{E(m,n)}(−ζ; ζ)_m(−ζ; ζ)_n, the value of the series at ζ, where it terminates; f(−1) = 1; and there is an expansion to all orders.
5. **Theorem 187 (case C with a sign; proved, given the proof of Theorem 171 of v174 and Lemma P172 (a) of v178; §3).** Theorem 171 of v174 holds for either sign σ′ on the variable with 1/(−q): if a_g ≥ 1, b ≥ −1 and ε is even, then

       f/E → Σ_{g=0}^{M−1} s_g^g·ζ^{(a_g g²+d_g g)/2}·(−ζ; ζ)_g·λ^{σ′}_{ε+2bg}(ζ),

   and where this is not 0, κ(ζ) = 1/60. At ζ = −1 the limit is λ^{σ′}_ε(−1), and with a sign f/f₀ → φ^{1/2}λ(ε + 2): −φ^{3/2}, φ^{−1/2}, −φ^{1/2} for ε = 0, 2, 4.
6. **Corollary 46 (the census; proved, given Theorem 185, Theorem 186, Theorem 187, Lemma P175 and Theorem 171 of v174; §4).** The census has 62 classes with a factor (−q), the other factor (−q) or 1/(−q), and no coupling factor: 616 functions. Case A: 272 (the census probed 128 of them at roots of even order: the exponent 0 in all 1,536 cells); they are bounded there with the limit f^♮(ζ). Case B: 200 (not probed): bounded with the limit f(ζ). Case C: 144, with the exponent 1/60 where the constant is not 0: 78 without a sign on the growing variable (Theorem 171; the 66 that were probed have 1/60 in all 126 cells) and 66 with one (Theorem 187; not probed). With Corollary 44 of v179 every one of the 916 sign-twist functions of the census has a proved leading behaviour at every root of even order: 598 are bounded with an explicit limit in ℤ[ζ], 288 are a constant times the fifth-order part E, and 30 attain the termwise bound, in the last two groups up to the vanishing of the constants.
7. **Observation M56 (verified; §4).** (a) The remainders of Theorems 185, 186 are O(t^J) in nine samples. (b) At q = −e^{−t}, t = 0.005: all 272 functions of case A within 6.1·10⁻⁵ of the terms with g < 6, j ≤ 6 (the limit is +2 for 136 and −2 for 136); all 200 of case B within 2.6·10⁻⁵ of the terms with m, n < 6. Case C: 78 functions at ζ = −1 within 2.2·10⁻⁴ (relative) of the constant after extrapolation, four at ζ = i within 6.8·10⁻⁵. (c) For N ≤ 20 none of the limits is 0: the smallest moduli are 0.758 (A, 12,240 values), 0.350 (B) and 1.335 (the constants of Theorem 187; d1583 at i).

---

## 1. The weights (−q)_g and the inequality

**Lemma P174 (proved).** The statements of §0 item 1; C depends on N and in (b), (c) on the bound for g, on a, C₁ and G.

*Proof.* (a) Let F_c(x) = log|1 + ζ^c e^{−x}|, so log|(−q)_g| = Σ_{c mod N} Σ_{i≤g, i≡c} F_c(ti). Let c ≢ M mod N. Then ζ^c ≠ −1, the segment 1 + ζ^c w, 0 ≤ w ≤ 1, does not meet 0, and |F_c| ≤ C_N; as a function of w = e^{−x}, F_c is monotone on at most two intervals. For a function that is monotone on an interval and bounded by C there, the sum over the points of a progression with step Nt in the interval differs from 1/(Nt) times its integral by at most 5C (the two ends, and the variation). So

    Σ_{i≤g, i≡c} F_c(ti) ≤ (1/(Nt))·∫₀^{tg} F_c(x)dx + 10C_N.

For c = M: F_M(x) = log(1 − e^{−x}) is negative and increasing. The points are x_k = t(M + Nk), 0 ≤ k < K = ⌊(g + M)/N⌋, and F_M(x_k) ≤ (1/(Nt))·∫_{x_k}^{x_k+Nt} F_M. Since x_K > tg and F_M < 0,

    Σ_k F_M(x_k) ≤ (1/(Nt))·∫_{tM}^{max(tM, tg)} F_M = (1/(Nt))·(∫₀^{tg} F_M + ∫₀^{min(tM, tg)} (−F_M)).

With −F_M(x) ≤ log(1/x) + x the last integral is at most tM(1 + log(1/(tM)) + tM/2), and M/N = ½. Finally Σ_c F_c(x) = log(1 − e^{−Nx}), because Π_c (1 + ζ^c w) = 1 − w^N for even N, and ∫₀^{y} log(1 − e^{−Nx})dx = −A(Ny)/N. Together: log|(−q)_g| ≤ −A(Ntg)/(N²t) + ½·log(1/t) + C.

(b) (−q)_g = Π_{i≤g} (1 + q^i); each factor is at most 2, and for i ≡ M mod N it is 1 − e^{−ti} ≤ ti. There are ⌊(g + M)/N⌋ such i up to g, and none if g < M, where (−ζ; ζ)_g ≠ 0.

(c) A(V) = ∫₀^V −log(1 − e^{−s})ds ≥ V + V·log(1/V), so by (a) the term is at most C·t^{−1/2}·h(g)·e^{C₁tg}, h(g) = (Ntg/e)^{g/N}. For 1 ≤ g < g₁ = 1/(2^N Nt) − 1: h(g + 1)/h(g) = (Nt(g + 1)/e)^{1/N}(1 + 1/g)^{g/N} ≤ (Nt(g + 1))^{1/N} ≤ ½, and h(1) ≤ ½h(0). So Σ_{G≤g≤g₁} h(g) ≤ 2h(G) ≤ C·t^{G/N}, and e^{C₁tg} ≤ e^{C₁} there. For g > g₁: V = Ntg ≥ 2^{−N−1} for small t, so A(V) ≥ a₁ > 0, and by (a) these terms add up to at most (C/t^{3/2})·e^{−a₁/(N²t)}, which is less than any power of t. For t in a compact part of (0, 1] the sum is bounded. ∎

*Remark.* The exponent in (c) is not sharp: by (b) the sum is of the order t^{⌊(G+M)/N⌋} (in the script the quotients by t^{G/N−1/2} decrease like t^{1/2}). The factor t^{−1/2} in (a) is needed for N ≥ 4: at g = M − 1 no factor of (−q)_g is small, while exp(−A(Ntg)/(N²t)) is of the order t^{(M−1)/N}.

**Lemma P175 (proved for b ≥ 0 and for α = 1; for α = 3 and b = −1 proved, given the computation described here).** The statements of §0 item 2.

*Proof.* If b ≥ 0: −bUV − a_gV²/2 − A(V) ≤ 0 with equality at V = 0, so S_F = W(α). If α = 1: Θ₀ = π, R(U; π) ≤ π²/4 (Lemma P173 of v179), −U²/2 − bUV − a_gV²/2 ≤ 0 for a_g ≥ b², and −A ≤ 0; so S_F ≤ π²/4 + π²/2 − π² = −π²/4. If α = 3 and b = −1: R(·; π/5) increases and −A decreases, so on a cell [u, u + h] × [v, v + h] the function under the supremum is at most −3u²/2 − a_gv²/2 + (u + h)(v + h) − A(v) + R(u + h; π/5). With the grid of Lemma P173 of v179 (h = 0.004 on [0, 4]², the bound outside the square, grid values in ball arithmetic) this gives S_F ≤ −0.4470 for a_g = 1, 2, 3; the value at the grid points is −0.4498, which is W(3). The forms of the census: `truncating.py`, part 1. ∎

---

## 2. A factor (−q) and an alternating variable; two factors (−q)

**Theorem 185 (proved, given Lemma P174 and Theorem 181 of v178).** The statements of §0 item 3.

*Proof.* The double series converges absolutely (Theorem 167 of v173), so f = Σ_g T_g I_g. Let J₁ = J + 3. By Theorem 181 of v178, for all g ≥ 0, with v = gt and V = Nv,

    I_g = −Σ_{j=1}^{NJ₁} c_j(g) + R_g,     |R_g| ≤ C·e^{C₁v}·t^{J₁−1} + (C/t^p)·e^{C₁v}·exp((W(V) + αΘ₀²/2 − πΘ₀)/(N²t)).

*The remainder.* By Lemma P174 (c), Σ_g |T_g|·e^{C₁v}·t^{J₁−1} ≤ C·t^{J₁−3/2}. By Lemma P174 (a), |T_g| ≤ C·t^{−1/2}·e^{|d_g|v/2}·exp((−a_gV²/2 − A(V))/(N²t)), so the second part of R_g contributes at most

    (C/t^{p+1/2})·Σ_g e^{C₂v}·exp(Ψ_F(V)/(N²t)),     Ψ_F(V) = −a_gV²/2 − A(V) + W(V) + αΘ₀²/2 − πΘ₀.

By the definition of W(V), sup_V Ψ_F = S_F; and W(V) ≤ b²V²/(2α) + π²/4, so Ψ_F(V) ≤ C − (a_gα − b²)V²/(2α). So this is at most (C/t^{p+3/2})·e^{S_F/(N²t)}, less than any power of t.

*The main terms.* |c_j(g)| ≤ C·e^{C₁v}·t^{⌊(j−1+M)/N⌋} for j ≤ NJ₁ (Theorem 183 of v179 for the size, and |q^{−bjg}| ≤ e^{|b|jv}). By Lemma P174 (c) with G = NJ₁, Σ_{g≥NJ₁} |T_g c_j(g)| ≤ C·t^{J₁−1/2}. So

    f = −Σ_{g<NJ₁} Σ_{j≤NJ₁} T_g c_j(g) + O(t^{J+3/2}).

Of these finitely many terms, those with g ≥ NJ or j > NJ are O(t^J) each (Lemma P174 (b) and the bound on c_j). This is the expansion. Each T_g c_j(g) is an entire function of t, which gives the expansion to all orders as in Theorem 184 of v179. For J = 1 the terms with g ≥ M or j > M vanish at t = 0, and the others tend to the terms of f^♮(ζ). At ζ = −1 only g = 0, j = 1 is left. ∎

**Theorem 186 (proved, given Lemma P174).** The statements of §0 item 4.

*Proof.* The form is positive definite: (am² + 2bmn + cn²)/2 ≥ λ(m² + n²) with λ > 0. So the term at (m, n) is at most e^{−λtm²+|d|tm/2}|(−q)_m|·e^{−λtn²+|e|tn/2}|(−q)_n| in modulus, and by Lemma P174 (c), with G = N(J + 1) for one variable and G = 0 for the other, the terms with m ≥ N(J + 1) or n ≥ N(J + 1) add up to at most C·t^{J+1−1/2}·t^{−1/2} = C·t^J. Of the remaining finitely many terms those with m ≥ NJ or n ≥ NJ are O(t^J) by Lemma P174 (b). At q = ζ the terms with m ≥ M or n ≥ M are 0. ∎

*Remarks.* 1. **The three kinds of variables at even order.** A variable with the factor (−q) is finite at ζ: its weights vanish for g ≥ M. A variable with 1/(−q) and an odd coefficient alternates from block to block, and its sum is minus its terms at the negative indices −1, …, −M (v178). A variable with 1/(−q) and an even coefficient grows like the fifth-order function. So with a factor (−q) the limits of v178 and v179 keep their form, with (−ζ; ζ)_g for 0 ≤ g < M in place of −2(−ζ; ζ)_{j−1} for 1 ≤ j ≤ M. This is more than a likeness: for the coefficient 3 the two functions are mirrors of each other and agree to all orders at every root of even order (v182).

2. **Compare q = 1 and the odd roots.** There (−q)_g does not vanish; it grows, a sign makes the sum over g the value of a divergent geometric series (v176, v177), and without a sign the termwise bound is attained (v174). At even order the sign s_g is irrelevant.

3. **Theorem 186 as a statement of Abel type.** For two factors (−q) the double series converges at ζ, because it terminates there, and f(ρζ) → f(ζ) for ρ → 1. This is not Abel's theorem (the double series is not a power series in ρ), and the corresponding statement at the roots of odd order is false: there the classes with a sign grow (Theorem 180 of v177).

---

## 3. A sign on the growing variable

**Theorem 187 (proved, given the proof of Theorem 171 of v174 and Lemma P172 (a) of v178).** The statements of §0 item 5.

*Proof.* For fixed g the sum over the other variable is Σ_h σ′^h q^{h²+(ε/2+bg)h}/(−q)_h = Φ^{σ′}(ε + 2bg). The proof of Theorem 171 uses of this sum only that Φ(ε + 2bg)/E converges to λ_{ε+2bg} for fixed g, and bounds by absolute values (Lemmas P167, P168 of v174, Theorem 167 of v173), which do not see the sign. For σ′ = −1, Φ⁻(ε)/E → λ⁻_ε for every even ε (Lemma P172 (a) of v178). So the proof gives the limit with λ^{σ′}. At ζ = −1: M = 1, the limit is λ⁻_ε(−1) = φ^{1/2}λ_{ε+2}(−1), and λ_e(−1)/Λ₀(−1) = φ^{−k} for e = 4k and −φ^{1−k} for e = 4k + 2 (Theorem 182 of v178). ∎

---

## 4. The census and the numerics

**Corollary 46.** The statements of §0 item 6, with the labels given there.

*Proof.* The classes and counts are in `truncating.py`, part 0. Case A: the twelve forms (a_g, b, α) are those of Lemma P175, so Theorem 185 applies; the 272 functions are the 128 with (−q)_m, 1/(−q)_n, s₁ = −1 and c odd, their 16 companions (1, ±1, 3; +, +), and the 128 with 1/(−q)_m, (−q)_n, s₁ = −1 and a odd. Case B: Theorem 186. Case C: a_g ≥ 1 and b ≥ −1 in all classes; Theorem 171 for the 66 functions of v174 and the 12 of the classes (1, ±1, 2; +, +), Theorem 187 for the 66 with 1/(−q)_m, s₁ = −1, a = 2. The count for the 916: 126 + 272 + 200 = 598 bounded (Theorem 184 of v179, Theorems 185, 186), 144 + 144 = 288 with E (Theorem 182 of v178; Theorems 171, 187), 30 with both coefficients even (v171, v174, v175). ∎

**Observation M56 (verified).** The statement of §0 item 7.

*The numerics* (`truncating.py`; ball arithmetic as in v179).

(a) The difference between f and the finite sums of Theorems 185, 186 at N²t = 0.04, 0.02, 0.01, with the order between the last two steps:

| case; (a, d, s₁; c, e, s₂; b); factors | ζ | J = 1 | J = 2 | J = 3 |
| --- | --- | --- | --- | --- |
| A; (2, 0, −; 3, 1, +; 1); (−q), 1/(−q) | −1 | 7.6·10⁻², 3.9·10⁻², 2.0·10⁻² (0.98) | 3.8·10⁻³, 1.1·10⁻³, 2.9·10⁻⁴ (1.93) | 1.2·10⁻⁴, 4.8·10⁻⁵, 6.7·10⁻⁶ (2.84) |
| A; (2, 2, −; 1, 1, +; −1); (−q), 1/(−q) | −1 | 8.4·10⁻², 4.1·10⁻², 2.0·10⁻² (1.02) | 4.8·10⁻³, 1.2·10⁻³, 3.0·10⁻⁴ (2.00) | 4.4·10⁻⁴, 5.7·10⁻⁵, 7.3·10⁻⁶ (2.96) |
| A; (3, 1, −; 3, −1, +; −1); 1/(−q), (−q) | −1 | 2.5·10⁻³, 7.8·10⁻⁴, 2.1·10⁻⁴ (1.90) | 3.5·10⁻³, 1.1·10⁻³, 2.8·10⁻⁴ (1.91) | 1.8·10⁻⁴, 3.2·10⁻⁶, 2.5·10⁻⁷ (3.69) |
| A; (1, 1, +; 3, 1, +; −1); (−q), 1/(−q) | i | 6.0·10⁻³, 2.1·10⁻³, 5.7·10⁻⁴ (1.86) | 1.4·10⁻², 4.3·10⁻³, 1.2·10⁻³ (1.91) | 8.9·10⁻⁴, 1.7·10⁻⁶, 6.5·10⁻⁸ (4.67) |
| A; (2, 0, −; 3, 3, +; 2); (−q), 1/(−q) | i | 2.4·10⁻¹, 1.2·10⁻¹, 6.0·10⁻² (1.00) | 1.2·10⁻², 3.4·10⁻³, 8.8·10⁻⁴ (1.96) | 6.5·10⁻⁴, 1.5·10⁻⁴, 2.1·10⁻⁵ (2.88) |
| A; (3, −1, −; 1, 3, +; 1); 1/(−q), (−q) | e(1/6) | 3.4·10⁻³, 7.2·10⁻⁴, 2.0·10⁻⁴ (1.88) | 1.5·10⁻², 4.6·10⁻³, 1.2·10⁻³ (1.91) | 1.2·10⁻³, 9.8·10⁻⁶, 6.2·10⁻⁷ (3.97) |
| B; (2, 1, −; 3, 1, +; −1) | −1 | 3.6·10⁻², 1.9·10⁻², 9.7·10⁻³ (0.96) | 1.8·10⁻³, 5.1·10⁻⁴, 1.4·10⁻⁴ (1.89) | 1.3·10⁻⁴, 2.2·10⁻⁵, 3.2·10⁻⁶ (2.77) |
| B; (3, 1, −; 3, −1, +; 2) | i | 1.2·10⁻¹, 6.6·10⁻², 3.5·10⁻² (0.94) | 5.6·10⁻³, 1.7·10⁻³, 4.8·10⁻⁴ (1.84) | 3.8·10⁻⁴, 7.0·10⁻⁵, 1.1·10⁻⁵ (2.70) |
| B; (1, 1, −; 2, 0, +; 1) | e(1/6) | 5.9·10⁻³, 1.7·10⁻³, 4.8·10⁻⁴ (1.88) | 1.2·10⁻², 3.5·10⁻³, 9.3·10⁻⁴ (1.91) | 2.8·10⁻⁵, 1.1·10⁻⁶, 3.6·10⁻⁸ (4.92) |

The order is at least J, as the theorems say. In four samples the order for J = 1 is about 2 and the difference for J = 1 is smaller than for J = 2: the terms of order t cancel there (not examined).

(b) Case C at ζ = −1, the constant divided by Λ₀(−1): 1, −φ, 1/φ for ε = 0, 2, 4 without a sign and −φ^{3/2} = −2.05817, φ^{−1/2} = 0.78615, −φ^{1/2} = −1.27202 with a sign.

Other roots, N²t = 0.02:

| function | case | ζ | limit | f | differences for J = 1, 2, 3 |
| --- | --- | --- | --- | --- | --- |
| d2190, (−q), 1/(−q), (2, 1, 3; −, +) | A | i | −2 | −2.066 + 0.005i | 4.1·10⁻², 1.2·10⁻³, 5.3·10⁻⁵ |
| d3902, (−q), 1/(−q), (3, −1, 3; −, +) | A | e(1/6) | 7 − √3·i | 7.003 − 1.711i | 4.5·10⁻³, 3.7·10⁻³, 1.7·10⁻⁵ |
| d4699, 1/(−q), (−q), (3, 2, 3; −, +) | A | e(3/8) | −3.515 − 1.029i | −3.506 − 1.016i | 3.1·10⁻³, 1.9·10⁻³, 1.2·10⁻⁵ |
| d126, 1/(−q), (−q), (1, −1, 2; −, +) | A | e(1/10) | 56.867 − 17.119i | 57.643 − 17.546i | 1.2, 3.4·10⁻², 1.6·10⁻³ |
| d788, (−q), 1/(−q), (1, 1, 3; +, +) | A | i | 2 + 8i | 1.975 + 7.932i | 1.8·10⁻³, 4.4·10⁻³, 4.4·10⁻⁶ |
| d4705, (−q), (−q), (3, 2, 3; −, +) | B | e(1/6) | 4 − 2√3·i | 3.927 − 3.398i | 9.7·10⁻², 2.5·10⁻³, 1.0·10⁻⁴ |
| d1244, (−q), (−q), (2, −1, 2; +, +) | B | e(3/8) | −4.314 − 6.243i | −4.354 − 6.375i | 1.5·10⁻¹, 4.3·10⁻³, 1.9·10⁻⁴ |

---

## 5. Remarks

1. **The roots of even order, complete for the 916 sign-twist functions.**

| factors | functions | behaviour at even order | source |
| --- | --- | --- | --- |
| (−q), (−q) | 200 | bounded, limit f(ζ), the terminating series | Theorem 186 |
| (−q), 1/(−q) with an odd coefficient | 272 | bounded, limit f^♮(ζ) | Theorem 185 |
| (−q), 1/(−q) with the coefficient 2 | 144 | constant times E, exponent 1/60 | Theorem 171 of v174, Theorem 187 |
| 1/(−q), 1/(−q), both odd | 126 | bounded, limit f^♭(ζ) | Theorem 184 of v179 |
| 1/(−q), 1/(−q), one odd | 144 | constant times E, exponent 1/60 | Theorem 182 of v178 |
| 1/(−q), 1/(−q), both even | 30 | the termwise bound is attained | Theorem 170 of v174, v171, v175 |

A sign enters only on a variable with 1/(−q) and an even coefficient (λ⁻ in place of λ, or the twist of v175). The constants of the sixth row vanish at some roots (v174, v175); those of the third and fifth rows are not 0 for N ≤ 20, and it is open whether they vanish for a larger N.

2. **What the census had.** It probed at even order only the functions with (−q)_m, 1/(−q)_n and s₁ = −1 (194), and found 0 or 1/60. For the other 422 functions with a factor (−q) the statements here are predictions for the census; the numerics of §4 are the only data.

3. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| the bound \|(−q)_g\| ≤ C·exp(−A(Ntg)/(N²t)) without a power of t | the maximum over g of the quotient grows like t^{−1/4} for N = 4 and t^{−1/3} for N = 6 (it is bounded for N = 2) | at g = M − 1 no factor is small yet; Lemma P174 (a) has the factor t^{−1/2}, which costs one more block in the proofs and nothing in the statements |
| a check that the quotients of Lemma P174 (c) stay below 50 | failed: 878 at G = 3N, N = 4 | the constant depends on G; the check is now that the quotients do not grow as t decreases (they fall like t^{1/2}) |
| "the remainder decreases with J" as a test | false in four samples: for J = 1 it is of the order t² and smaller than for J = 2 | O(t^J) is an upper bound; the test is the order between two steps |

---

## 6. Open

1. A check of this addendum by the second instance.
2. The non-vanishing of the limits f^♮(ζ), f(ζ) and of the constants of Theorems 171, 187 for every even N (checked for N ≤ 20).
3. The roots of odd order for the functions that grow there and are not in v172 or v177 (Remark 1 of §5 of v178): done in v181 (Theorems 188, 189 there), so the 916 are settled at every root of unity.
4. Open items 2 and 3 of v179 (a uniform bound on the terms; a relation between the limits at even and at odd order).
5. The functions with a factor 1/(q)_n or the coupling factor.

## Scripts

`psi_star/v180/truncating.py` with `run_log.txt` (2 minutes; python-flint, numpy, mpmath; reads `census2/`, writes nothing); `psi_star/v180/README.md`.
