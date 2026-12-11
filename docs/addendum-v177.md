# Mock theta search: addendum v177 (a sign on a variable with the factor (−q)_m at the roots of unity of odd order: the contour of v176 in the block index, with the same gain e^{−π²/((2a+1)N²t)}; the 194 census functions with (−q)_m, 1/(−q)_n and a sign have the radial limit f°(ζ), the regularised value of v159, at every root of odd order, which proves Observation M39 for this type; and the 194 functions with two factors (−q) and a sign grow there like e^{k_c(v_c)/(N²t)} with an explicit constant)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v176.md`. Task: open item 2 of v176.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v177/check_v177.py`, own code from the text; nothing from `oddroots.py`; four and a half minutes). The two families: 194 + 194 functions with 25 triples (a, b, d) each; the 1,115 census cells of the first at odd orders 1 to 13 all have |κ| < 4·10⁻⁵. **Lemma P171**: P_r(k) = (−q)_{Nk+r} at integers; (b) on a grid at e(1/3), e(2/5) up to a constant (largest excess 0.44); (c) (P_r(k)/((−ζ; ζ)_r 2^k) − 1)/t stays near 28 and 86 as t falls by 16. **Theorem 178**: the two samples at e(1/3), N²t = 0.1: I_n and A_n(v)/(1 + 2e^{−bNv}) to the printed digits, |I_n − L_n| = 3.9·10⁻⁸ and 1.9·10⁻¹⁴ against the bounds 9.6·10⁻⁷ and 9.5·10⁻¹³; I₅ minus the limit 7.2·10⁻⁴ and 1.8·10⁻⁴. **Theorem 179**: f(ζe^{−t}) at N²t = 0.02, 0.01, 0.005 from the double sums in ball arithmetic, extrapolated to f°(ζ) within 1.4·10⁻³, 1.8·10⁻³ (194 functions at e(1/3), e(1/5)) and 1.3·10⁻³, 2.2·10⁻³ (36 at e(2/5), e(1/7)), and the raw errors and the values for d900 as in the table (f° = 3 + i/√3 at e(1/3)). **Theorem 180**: f/E_β against Ω⁻(ζ) within 1.5·10⁻³ (194 at e(1/3)) and 1.0·10⁻³ (35 at e(2/5)); N²t·log|E_β| for d69 and d702 as stated; the smallest |Ω⁻| for N ≤ 15 is 0.1448 (d4219 at e(2/7)). **Corollary 42** follows as stated. **Observation M53** (a), (b), (c) are the numbers above. My inner sums were computed differently from the addendum's: with m = Nk + r, I_n = Σ_r ζ^{bnr}ρ^r·P_r(ρ^N) with ρ = e^{−tbn} real and polynomials P_r in the block index, so that complex balls are multiplied only by real ones. The proofs were read: P171 (a) (2hi − N odd), (b) (the distance (π − Θ₁)/N from −1, Π_c(1 + wζ^c) = 1 + w^N, the reduction to φ_Θ of Lemma P170), (c) (Σ_c Log(1 + ζ^c) = log 2); Theorem 178 (ζ^{E₁(Nk+r)} = ζ^{E₁(r)} because k(ak + d)/2 is an integer, (−1)^{Nk+r} = (−1)^{k+r}, the size of g_{n,r} in the scaled variables, the contour below the poles at π/(N²t)); Theorem 179 (the domination by Cϑ^n, the sum over the blocks of n); Theorem 180 (the ratio inside a block with Y^{cs}, the ratio of blocks with c + e even). No gap. A slip of my own: in my sum of logarithms for (−q)_j I indexed the table of powers of ζ with h·j instead of j, applying h twice; it only showed at e(2/5) (recorded in `docs/checking-pitfalls.md`).

**Stress test (round 22)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v22_neon.md`, standalone script `psi_star/v188/stress_v22_neon.py`): nothing violated, no gap in any proof. **Corollary 42** (`1,115` odd-order census cells, `max |κ| = 3.68·10⁻⁵`); **Lemma P171** (a)–(c) verified (`< 10⁻³⁵`, grid excess `−0.312`, `O(t)` ratios); **Theorem 178** / **Observation M53** (a) (`|I_n − L_n| = 3.89·10⁻⁸, 2.00·10⁻¹⁴, 4.25·10⁻⁸` below bounds); **Theorem 179** / **M53** (b) (all `194` at `e(1/3), e(1/5)` and `36` at `e(2/5), e(1/7)`, `max rel ext err 2.16·10⁻³`); **Theorem 180** / **M53** (c) (`194` at `e(1/3)` `1.54·10⁻³`, `35` at `e(2/5)` `1.02·10⁻³`); and **M53** (c) **extended to all odd `N ≤ 21`** (`18,430` values of `Ω⁻`: zero vanishings; `min(N ≤ 15) = 0.1448`, `min(N ≤ 21) = 0.0377` at `d3986, e(14/17)`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical**.

Notation of v176, with q = ζe^{−t}, ζ a primitive root of unity of odd order N, t → 0⁺; F₁(m) = (−q)_m, s₁ = −1. E₁(m) = (am² + dm)/2, E₂(n) = (cn² + en)/2, so E(m, n) = E₁(m) + bmn + E₂(n); ζ^{E(m,n)} depends on m, n mod N, and (−ζ; ζ)_{Nk+r} = 2^k(−ζ; ζ)_r (Lemma P155 of v159). Further, for 0 ≤ r < N:

- P_r(k) = (−q; q)_∞/(−e^{−Ntk}q^{r+1}; q)_∞ for complex k, so P_r(k) = (−q)_{Nk+r} for integers k ≥ 0;
- g_{n,r}(k) = (−1)^r·ζ^{E₁(r)+brn}·e^{−t(E₁(Nk+r)+b(Nk+r)n)}·P_r(k). For integers k, (−1)^k g_{n,r}(k) is the term of I_n = Σ_m (−1)^m q^{E₁(m)+bmn}(−q)_m at m = Nk + r;
- Θ₀ = π/(a + ½), τ₀ = Θ₀/(N²t), and L_n = Σ_{r<N} ½·∫_{−τ₀}^{τ₀} g_{n,r}(−½ + iτ)/cosh(πτ) dτ;
- A_n(v) = Σ_{r<N} (−1)^r ζ^{E₁(r)+brn}·e^{−bvr}·(−ζ; ζ)_r, which depends on n mod N and on v ≥ 0;
- G(U; V) = −aU²/2 − bVU + B(U) and M(V) = sup_{U≥0} G(U; V), as in v176; the scaled variables are U = N·mt, V = N·nt.

---

## 0. Summary

1. **Lemma P171 (proved; §1).** (a) P_r has no pole with |Im k| < π/(N²t). (b) For k = κ + iτ with κ ≥ −½ and Θ = N²t|τ| ≤ Θ₁ < π: |P_r(k)| ≤ C·e^{(B(U⁺)+Θ²/4)/(N²t)}, U = N²tκ. (c) For |k| ≤ S, Re k ≥ −½: P_r(k) = (−ζ; ζ)_r·2^k·(1 + O(t)).
2. **Theorem 178 (the sum over m; proved, given Lemma P171 and Lemma P170 (d) of v176; §2).** For a ≥ 1 and all n ≥ 0, with v = nt: I_n = L_n + T_n, where

       |L_n| ≤ C·e^{C₁v},     L_n − A_n(v)/(1 + 2e^{−bNv}) → 0 uniformly for v ≤ V₀,     |T_n| ≤ (C/t)·e^{C₁v}·e^{(M(Nv) − π²/(2a+1))/(N²t)}.

   This is Theorem 175 of v176 for every odd N: the sum over the blocks k of each residue r is the value at −2e^{−bNv} of a geometric series.
3. **Theorem 179 (the radial limit; proved, given Theorem 178, Lemma P166 of v172 and Lemma P155 of v159; §3).** Let F₂ = 1/(−q)_n, s₂ = ±1, and log²2·c/(2(ac − b²)) < π²/(2a + 1). Then at every root of unity ζ of odd order

       lim_{t→0} f(ζe^{−t}) = f°(ζ) = (1/3)·(1/(1 − s₂/2))·Σ_{0≤r,s<N} (−1)^r s₂^s·ζ^{E(r,s)}·(−ζ; ζ)_r/(−ζ; ζ)_s.

   In particular f is bounded on every radius of odd order. This is Observation M39 of v159 for this type of function.
4. **Theorem 180 (proved, given Theorem 178 and Lemma P166 (a) of v172; §3).** Let F₂ = (−q)_n, s₂ = +1, log²2·(a + c − 2b)/(2(ac − b²)) < π²/(2a + 1), β_n = q^{E₂(n)}(−q)_n and E_β = Σ_b β_{Nb}. Then c₁·e^{k_c(v_c)/(N²t)} ≤ |E_β| ≤ (C/√t)·e^{k_c(v_c)/(N²t)}, and with x = y_c^{1/N}

       f/E_β → Ω⁻(ζ) = (1/(1 + 2y_c^b))·Σ_{s<N} ζ^{E₂(s)}·x^{cs}·(−ζx; ζ)_s·Σ_{r<N} (−1)^r ζ^{E₁(r)+brs}·x^{br}·(−ζ; ζ)_r.

   Where Ω⁻(ζ) ≠ 0, t·log|f| → k_c(v_c)/N² and κ(ζ) = k_c(v_c)/(4π²), the exponent of Theorem 176 at every root of odd order. For N = 1 this is Theorem 176.
5. **Corollary 42 (proved, given Theorems 179, 180; §4).** In the census: (i) the 194 functions with (−, +; (−q)_m, 1/(−q)_n) are bounded on every radius of odd order, with the radial limit f°(ζ); the census has 1,115 cells of these functions at roots of odd order (orders 1 to 13), all with the exponent 0. (ii) With Theorem 156 of v165, Observation M39 is proved for every sign-twist function of the census that is bounded at the roots of odd order: 300 with two factors 1/(−q) and these 194. (iii) The 194 functions with (−, +; (−q)_m, (−q)_n) have the exponent k_c(v_c)/(4π²) at every root of odd order where Ω⁻(ζ) ≠ 0.
6. **Observation M53 (verified; §4).** (a) I_n as an alternating sum and L_n by quadrature agree within the bound for T_n in two samples at ζ = e(1/3). (b) Theorem 179: all 194 functions at e(1/3) and e(1/5), and 36 at e(2/5) and e(1/7), within 2.2·10⁻³ of f°(ζ) after extrapolation. (c) Theorem 180: all 194 functions at e(1/3) and 35 at e(2/5), within the errors of §4; Ω⁻(ζ) ≠ 0 for all 194 at the primitive roots of odd order N ≤ 15.

---

## 1. The factor (−q)_{Nk+r} for complex k

**Lemma P171 (proved).** The statements of §0 item 1; C depends on N, Θ₁ and S.

*Proof.* (a) A zero of (−e^{−Ntk}q^{r+1}; q)_∞ has e^{−Ntk}q^i = −1 for some i ≥ r + 1. The argument gives Nt·Im k ≡ 2πhi/N − π mod 2π, where ζ = e(h/N); 2hi − N is odd, so |Nt·Im k| ≥ π/N.

(b) Put ϑ = Θ/N = Nt|τ| < π/N. The numbers ζ^c e^{∓iϑ} have a distance of at least (π − Θ₁)/N from −1 in argument, so |1 + wζ^c e^{∓iϑ}| ≥ sin((π − Θ₁)/N) for all w ≥ 0. Hence F_c(x) = log|1 + ζ^c e^{∓iϑ}e^{−x}| is bounded and of bounded variation on x ≥ −Nt/2, uniformly, and as in Lemma P166 (a) of v172 the sum of F_c(t(Nκ + i)) over the i ≥ r + 1 with i ≡ c mod N differs from (1/(Nt))·∫_{x₀}^∞ F_c, x₀ = t(Nκ + r + 1), by at most a constant. Since Π_{c<N}(1 + wζ^c) = 1 + w^N for odd N,

    Σ_c F_c(x) = log|1 + e^{∓iΘ}e^{−Nx}|,     so     log|(−e^{−Ntk}q^{r+1}; q)_∞| = (1/(N²t))·∫_{Nx₀}^∞ log|1 + e^{−y∓iΘ}|dy + O(1).

In the same way log|(−q; q)_∞| = π²/(12N²t) + O(1). With φ_Θ of Lemma P170 and Nx₀ = U + O(t):

    log|P_r(k)| = (1/(N²t))·(B(U) + ∫_U^∞ φ_Θ(e^{−y})dy) + O(1) ≤ (B(U⁺) + Θ²/4)/(N²t) + O(1).

(c) P_r(k) = Π_{i=1}^{r}(1 + q^i)·Π_{i>r}(1 + q^i)/(1 + zq^i) with z = e^{−Ntk}, |z − 1| ≤ 2NSt. The first product tends to (−ζ; ζ)_r. The logarithm of the second is −(z − 1)·Σ_{i>r} q^i/(1 + q^i) + O(t), and Σ_{i>r} q^i/(1 + q^i) = (1/(Nt))·Σ_c ∫₀^∞ ζ^c e^{−x}/(1 + ζ^c e^{−x})dx + O(1) = (1/(Nt))·Σ_c Log(1 + ζ^c) + O(1) = (log 2)/(Nt) + O(1), because Π_c (1 + ζ^c) = 2 and the terms c, N − c are complex conjugates. So the second product is 2^k(1 + O(t)). ∎

---

## 2. The sum over m

**Theorem 178 (proved, given Lemma P171 and Lemma P170 (d) of v176).** The statements of §0 item 2.

*Proof.* The proof of Theorem 175 of v176, for each r, in the variable k. By Lemma P171 (a), g_{n,r} is analytic on the rectangle with the corners −½ ± iτ₀, K + ½ ± iτ₀, because N²tτ₀ = Θ₀ < π. So

    Σ_{k=0}^{K} (−1)^k g_{n,r}(k) = (1/2i)·∮ g_{n,r}(k)/sin(πk) dk.

*The size of g_{n,r}.* For k = κ + iτ put μ = Nκ + r, U = N²tκ, V = N·nt, Θ = N²t|τ|. Then Re E₁(Nk + r) = (a(μ² − N²τ²) + dμ)/2 and tμ = U/N + tr, so

    |e^{−t(E₁(Nk+r)+b(Nk+r)n)}| = exp((−aU²/2 − bVU + aΘ²/2)/(N²t))·e^{O(|U|+v+t)},

and with Lemma P171 (b): |g_{n,r}(k)| ≤ C·exp((G(U⁺; V) + (a/2 + ¼)Θ²)/(N²t))·e^{C₁(U⁺+v)} for κ ≥ −½, Θ ≤ Θ₀.

*The right side* tends to 0 for K → ∞. *The left side* gives L_n: there |g_{n,r}| ≤ C·e^{C₁v}·e^{(a/2+¼)N²tτ²} and (a/2 + ¼)N²tτ² ≤ (a/2 + ¼)Θ₀|τ| = π|τ|/2, so the integrand is at most C·e^{C₁v}e^{−π|τ|/2}. For |τ| ≤ T₀ and v ≤ V₀, by Lemma P171 (c),

    g_{n,r}(−½ + iτ) = (−1)^r ζ^{E₁(r)+brn}·e^{−bvr}·(−ζ; ζ)_r·(2e^{−bNv})^k·(1 + O(t)),     k = −½ + iτ,

and Lemma P170 (d) with r = 2e^{−bNv} gives the limit A_n(v)/(1 + 2e^{−bNv}), uniformly. *The horizontal sides* give T_n: |1/sin(πk)| ≤ 4e^{−πΘ₀/(N²t)} there, (a/2 + ¼)Θ₀² − πΘ₀ = −π²/(2a + 1), and ∫_{−½}^∞ e^{G(U⁺;V)/(N²t)+C₁U⁺}dκ ≤ (C/t)·e^{C₁v}·e^{M(V)/(N²t)}. ∎

*Remark.* Everything is Theorem 175 with t replaced by N²t and the variables scaled by N, except the height of the contour in k, which is Θ₀/(N²t) and has to stay below π/(N²t), where the poles of P_r begin. Θ₀ = π/(a + ½) ≤ 2π/3 leaves room.

---

## 3. The two cases

**Theorem 179 (proved, given Theorem 178, Lemma P166 of v172 and Lemma P155 of v159).** The statement of §0 item 3.

*Proof.* f = Σ_n γ_n·I_n with γ_n = s₂^n q^{E₂(n)}/(−q)_n. By Lemma P166 (a), 1/|(−q)_n| ≤ C·e^{−B(V)/(N²t)}, and as in Lemma P166 (c), |γ_n| ≤ C·ϑ^n with ϑ < 1, uniformly in t; γ_n → s₂^n ζ^{E₂(n)}/(−ζ; ζ)_n. So

    |γ_n|·e^{M(V)/(N²t)} ≤ C·exp(sup_U (−Q(U, V) + U·log 2)/(N²t))·e^{C₁v} ≤ C·e^{(Q** − λ(V−V₀)²)/(N²t)}·e^{C₁v},     Q** = log²2·c/(2(ac − b²)),

and Σ_n |γ_n||T_n| → 0 exponentially by the hypothesis. In Σ_n γ_nL_n the terms are at most C·(ϑe^{C₁t})^n, and for fixed n, L_n → A_n(0)/3. So

    f(ζe^{−t}) → (1/3)·Σ_{n≥0} s₂^n ζ^{E₂(n)}/(−ζ; ζ)_n·Σ_{r<N} (−1)^r ζ^{E₁(r)+brn}(−ζ; ζ)_r.

With n = Nl + s and Lemma P155, the sum over l is Σ_l (s₂/2)^l = 1/(1 − s₂/2) (N is odd, so s₂^{Nl} = s₂^l). ∎

**Theorem 180 (proved, given Theorem 178 and Lemma P166 (a) of v172).** The statement of §0 item 4.

*Proof.* The argument of Theorem 166 of v172 with the inner sums I_n.

*The terms β_n.* By Lemma P166 (a), |log|β_n| − k_c(V)/(N²t)| ≤ C(1 + v) with V = N·nt; k_c″ ≤ −c and the maximum is at V = v_c. This gives the bounds for E_β as there.

*The part T.* As in Theorem 176, |β_n|·e^{M(V)/(N²t)} ≤ C·e^{(Q* − λ(V−V₀)²)/(N²t)}e^{C₁v} with Q* = log²2·(a + c − 2b)/(2(ac − b²)), so Σ_n |β_n||T_n| → 0 exponentially.

*Inside a block.* For n = Nb₂ + s put Y = e^{−Nb₂t}. Then β_{Nb₂+s}/β_{Nb₂} = ζ^{E₂(s)}·Y^{cs}·e^{−tE₂(s)}·Π_{j=1}^{s}(1 + Yζ^je^{−jt}), continuous in (Y, t), with the value ζ^{E₂(s)}x^{cs}(−ζx; ζ)_s at (x, 0). And L_{Nb₂+s} − A_s(v)/(1 + 2e^{−bNv}) → 0 uniformly (Theorem 178), where A_s(v)/(1 + 2e^{−bNv}) is continuous in v and e^{−v} = Y·e^{−st}; at Y = x, where e^{−bvr} = x^{br} and e^{−bNv} = y_c^b, it is (1/(1 + 2y_c^b))·Σ_r (−1)^r ζ^{E₁(r)+brs}x^{br}(−ζ; ζ)_r. So Σ_{s<N} (β_{Nb₂+s}/β_{Nb₂})·L_{Nb₂+s} → Ω⁻(ζ) for Y → x, t → 0.

*From block to block.* β_{N(b₂+1)}/β_{Nb₂} = e^{−t(E₂(N(b₂+1))−E₂(Nb₂))}·Π_{j=1}^{N}(1 + Yζ^je^{−jt}), and the product is 1 + Y^N + O(t). So the argument of this ratio is O(t).

*The window and the rest* are as in Theorem 166: for the blocks with |N²b₂t − v_c| ≤ ε the β_{Nb₂} lie in an arc of length at most 1 and their part of Σ β_nL_n is within a small multiple of |E_β| of Ω⁻·E_β; outside, |L_n| ≤ C·e^{C₁v} and the β_n are smaller by e^{−cε²/(8N²t)}. ∎

*Remark.* Ω⁻(ζ) is the constant Ω of Theorem 166 with the inner sum replaced: there the variable with 1/(−q)_n contributed P_e(xζ^c), a geometric series over the blocks with the ratio x^N/2; here the variable with the sign and (−q)_m contributes the same kind of sum over the residues with the factor 1/(1 + 2y_c^b), the value of a divergent one.

---

## 4. The census and the numerics

**Corollary 42 (proved, given Theorems 179, 180).** The statements of §0 item 5.

*Proof.* The hypotheses are those of Corollary 41 of v176 and hold for the 19 forms. The count of cells is in `oddroots.py`, part 0. For (ii): the sign-twist functions of the census that are bounded at the roots of odd order are those with two factors 1/(−q) (Theorem 156 of v165) and those with (−q)_m, 1/(−q)_n and the sign on m; a function with a factor (−q) without a sign on it, or with two factors (−q), grows at q = 1 (v173, v176). ∎

**Observation M53 (verified).** The statement of §0 item 6.

`psi_star/v177/oddroots.py` (ball arithmetic; powers of q are formed as ζ^{k mod N}·e^{−tk}).

(a) At ζ = e(1/3), N²t = 0.1:

| (a, b, d) | n | I_n | A_n(v)/(1 + 2e^{−bNv}) | \|I_n − L_n\| | bound for T_n |
| --- | --- | --- | --- | --- | --- |
| (2, −1, 0) | 4 | −0.035338 − 0.578606i | −0.021065 − 0.563704i | 3.9·10⁻⁸ | 9.6·10⁻⁷ |
| (1, 1, 1) | 7 | 0.038252 + 0.021026i | 0.042359 + 0.023205i | 1.6·10⁻¹⁴ | 9.5·10⁻¹³ |

For (2, −1, 0), n = 5: |I_n − A_n(v)/(1 + 2e^{−bNv})| = 7.2·10⁻⁴ at N²t = 0.02 and 1.8·10⁻⁴ at 0.005.

(b) Theorem 179, N²t = 0.02, 0.01, 0.005, two Richardson steps; errors relative to max(1, |f°|):

| ζ | functions | largest error, extrapolated | at N²t = 0.005 | d900: f°(ζ) | d900, extrapolated |
| --- | --- | --- | --- | --- | --- |
| e(1/3) | 194 | 1.4·10⁻³ | 4.1·10⁻² | 3 + 0.57735i | 2.99996 + 0.57734i |
| e(1/5) | 194 | 1.8·10⁻³ | 5.4·10⁻² | 4.74536 − 0.84088i | 4.74530 − 0.84092i |
| e(2/5) | 36 | 1.3·10⁻³ | 3.5·10⁻² | 3.25464 + 5.61383i | 3.25459 + 5.61379i |
| e(1/7) | 36 | 2.2·10⁻³ | 6.3·10⁻² | 2.99454 − 0.80698i | 2.99448 − 0.80704i |

The 36 functions are the classes (2, −1, 1), (1, 1, 2), (3, 2, 3), (1, −1, 3). f°(e(1/3)) = 3 + i/√3 for d900. The unextrapolated values are several per cent off: the coefficient of t is large, as v159 had found.

(c) Theorem 180, N²t = 0.02, 0.01, 0.005, two Richardson steps:

| ζ | functions | largest relative error of f/E_β against Ω⁻(ζ) | N²t·log\|E_β\| at the three values | k_c(v_c) |
| --- | --- | --- | --- | --- |
| e(1/3) | 194 | 1.5·10⁻³ | 0.1451, 0.1245, 0.1125 (d69, c = 2) | 0.0970 |
| e(2/5) | 35 | 1.0·10⁻³ | 0.1142, 0.0951, 0.0838 (d702, c = 3) | 0.0690 |

The 35 functions are the classes (2, −1, 2), (1, 1, 3), (3, 2, 2), (2, 1, 1). N²t·log|E_β| approaches k_c(v_c) with a difference of the order t·log(1/t), from the factor t^{−1/2} of the sum over the blocks. The smallest |Ω⁻(ζ)| over the 194 functions and the primitive roots of odd order N ≤ 15 is 0.145 (d4219 at e(2/7)).

---

## 5. Remarks

1. **Observation M39, as it stands.** v159 defined f°(ζ) at a root of odd order by continuing the geometric series over the periods, with the factor 1/(1 − 2s) for (−q) and observed numerically that it is the radial limit where the function is bounded. This is now proved for all such functions of sign-twist type in the census (Theorem 156 of v165, Theorem 179). The volume rule (Observation M40 of v159) is a statement about the size of f°(e(1/N)) for N → ∞ and is not touched by this.

2. **What the sign does at odd order.** At a root of odd order a factor (−q)_m grows by 2 from block to block. Without a sign the blocks add up and the function grows (Theorem 166 of v172). With the sign the blocks alternate, since (−1)^N = −1, and their sum is 1/(1 + 2e^{−bNv}) times one block. At a root of even order (−1)^N = 1 and the sign changes nothing in this respect; there the factor (−q)_m has small values instead (v174, Theorem 171).

3. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| powers of q by repeated multiplication of complex balls, q^{i+1} = q^i·q | at ζ = e(1/3) the radius of q^i grew by the factor 1.36 a step and exceeded the value after about 650 steps at 300 bits; products came out as 10^{7424} or NaN | a rotation of a rectangular ball inflates it; the script forms q^k as ζ^{k mod N}·e^{−tk} and sums logarithms for long products. The scripts of v168 to v174 use repeated multiplication at roots of order 3 to 8 with a precision that grows with 1/t; their results agree with the proved limits to the stated digits, and they were not rerun |
| the radial limits with N²t = 0.04, 0.02, 0.01 | extrapolated errors up to 2.5·10⁻² at e(2/5) | the coefficients of t are large, as noted in v159; with N²t down to 0.005 the errors are those of the table |
| two runs of the script writing to the same log | the log was garbled | rerun; the log in the repository is from a single run |

---

## 6. Open

1. A check of this addendum by the second instance.
2. Ω⁻(ζ) ≠ 0 for every odd N (checked for N ≤ 15).
3. The roots of even order for these two families: for (−q)_m, 1/(−q)_n and c = 2 it is Theorem 171 of v174; for c = 1, 3 the census finds them bounded there, and for two factors (−q) it has no cells: done in v180 (Theorems 185, 186 there; bounded, with explicit limits).
4. Open items 3 to 5 of v176.

## Scripts

`psi_star/v177/oddroots.py` with `run_log.txt` (8 minutes; python-flint, scipy; reads `census2/`, writes nothing); `psi_star/v177/README.md`.
