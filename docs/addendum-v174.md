# Mock theta search: addendum v174 (the bound of v173 is attained, with proofs and leading constants, in every class where the census found it attained: at q = 1 by the 194 functions with the factors 1/(−q)_m, (−q)_n and a sign on m, among them the 166 of the class "neither" with the exponents 0.0024569 and 0.0017469; at the roots of even order by the classes (2, ±1, 2) with two factors 1/(−q), among them the sign twist of the class of d1151 and the 15 "neither" functions with the exponent 0.0286958; and at the roots of even order by the seven classes with (−q)_m, 1/(−q)_n, which at q = −1 are f₀ times 1, −φ, 1/φ)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v173.md`. Task: open item 2 of v173, proofs that the termwise bound is attained.

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v174/check_v174.py`, own code from the text; nothing from `attained.py`; 15 seconds). **Lemma P168** on a grid for the seven classes: H_even ≤ π²/15 − U·log(1/U), max of A(V) − V² is π²/15 at log φ, v(s) < w(s) and v(s) ≤ s + 1, Li₂(1/φ) = π²/10 − log²φ. **Theorem 169**: 19 classes, 194 functions, all with s₁ = −1, s₂ = +1, and the hypothesis holds for every class with b = −1; f/ψ^{(c,e)} from the double sums at q = e^{−t} (t = 0.01, 0.005, 0.0025), two Richardson steps, against 1/(1 − s₁y_c^b/2) within 5·10⁻⁶ for all 194 (the errors of the table by row), d63 to the printed digits, the constants of the table (2/(2 + φ) and 2/φ² exactly), and t·log ψ decreasing to k_c(v_c). **Theorem 170**: four classes, 30 functions; Ξ_f(−1) from its definition equals 1 + σ₁r₁ + σ₂r₂ + (−1)^bσ₁σ₂r₁r₂ for all 30; the tables of §3 and §5; f/E₂ at q = −e^{−t} within 2·10⁻⁶ of the constants for all 30, at ζ = i (three classes) within 3·10⁻⁸ and at e(1/6) within 2·10⁻⁷; t·log|E₂| = 0.3138, 0.3020, 0.2943; Remark 2: the relation among the Ξ at N = 2, 4, 6, 8 (all d, e mod 2N, both signs, b = ±1) and the identity between the double sums as series to q⁵⁸ (a control with the wrong power fails). **Theorem 171**: seven classes, 66 functions; Λ_e(−1) = −1.8901, 3.0582, −1.1681 with ratios 1, −φ, 1/φ; f/E within 2·10⁻⁵ of Λ_e(−1) for all 66, and at i and e(1/6) for the samples of §5 with the errors stated there (up to 9·10⁻⁵ at e(1/6)). **Observation M50** (a) for (2, −1, 2) and N ≤ 14, no zero for (2, 1, 2), the nine zeros among the census members for N ≤ 20; (b) f/(t·E₂) → −1.7071 and −2.5607 at q = −1 with the values of the table; (c) the smallest modulus of the 66 constants for N ≤ 20 is |Λ₄(−1)| = 1.1681. **Corollary 39**: 34 + 194 = 228 at q = 1; 96 − 3 = 93 at q = −1; 166 "neither" functions in Theorem 169 (66 with c = 2, 100 with c = 3) and 15 in (2, 1, 2). The census cells of §6 Remark 1 (d1243, d1187 at −1; d1254, d1279 at i; none of d1315 at −1) as stated. The proofs were read: Lemma P167; Theorem 169 (the maximiser for b ≥ 0 and, by concavity with (a − σ(U))(c + σ(V)) > (a − ½)c ≥ b², for b < 0; log(−q)_n between B(nt)/t − log 2 and B(nt)/t; G_w and the uniform limit of the inner sums on 𝒩); Theorem 170 ((∗), the ratio inside a block, the ratio of blocks with Q-difference N²(ab₁ + a/2 + bb₂) a multiple of N, the value at −1; integrality of the exponents forces a, c even there, which the proof uses implicitly); Lemma P168 (the envelope g, the inequality (1 − p + p²) > p(1 − p)², as + A′ ≥ w); Theorem 171 (the three ranges of m, (Nm₀t)^{m₀/N} = O(t⁶)). No gap. A slip of my own: my phase of q^E was ζ^{⌊Q⌋}·ζ^{⌊(dm+en)/2⌋}, which loses 1 when both halves are odd (a, d odd); at q = −1 the affected terms vanish in the limit, so only the checks at i and e(1/6) showed it (recorded in `docs/checking-pitfalls.md`).

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P167**, **Lemma P168**, **Theorem 169** (all 194 functions, max err `3.55·10⁻⁶`), **Theorem 170** (all 30 functions at `ζ = −1`, max err `9.88·10⁻⁶`, Remark 2 `Ξ` recurrence and double-sum identity extended to `q¹²⁰`), **Theorem 171** (all 66 functions at `ζ = −1`, max err `3.81·10⁻⁵`, plus sample at `ζ = i`), and **Corollary 39** confirmed; **Observation M50** (a) extended to **even `N ≤ 16`** for `(2, ±1, 2)`, (b) `d1187, d1315` at `−1`, and (c) all 66 constants non-zero extended to **even `N ≤ 22`** (`min mod = 1.1681`).

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical**.

Notation of v173: f(q) = Σ_{m,n≥0} s₁^m s₂^n q^{(am²+2bmn+cn²+dm+en)/2} F₁(m)F₂(n) with terms term(m, n), a positive definite form Q(u, v) = (au² + 2buv + cv²)/2, F_i = 1/(−q)_n (ε_i = +1) or (−q)_n (ε_i = −1); A(u) = π²/6 − Li₂(e^{−u}), B(u) = Li₂(−e^{−u}) + π²/12; H_even = −Q + ε₁A(u) + ε₂A(v), H_odd = −Q − ε₁B(u) − ε₂B(v); κ_term = max H/(4π²); ζ a primitive root of unity of order N, q = ζe^{−t}, and M = N/2 for even N. Further

- y_c is the root in (0, 1) of y^c(1 + y) = 1, v_c = −log y_c, k_c(v) = −cv²/2 + B(v), and ψ^{(c,e)} = Σ_n q^{(cn²+en)/2}(−q)_n. y₁ = 1/φ, y₂ = 0.75488, y₃ = 0.81917;
- from v168: Φ(e) = Σ_n q^{n²+en/2}/(−q)_n for even e (f₀ = Φ(0) and f₁ = Φ(2) are the fifth-order functions), E = Σ_b q^{(Nb)²}/(−q)_{Nb}, Λ_e(ζ) = Σ_{c<N} ζ^{c²+ec/2}x^{2c+e/2}/(−ζx; ζ)_c with x = φ^{−1/N}, and λ_e = Λ_e for e ≥ 0, λ_e = ζ^{1+e/2}λ_{e+4} − λ_{e+2} below;
- φ is the golden ratio.

---

## 0. Summary

1. **Lemma P167 (proved, given Lemma P162 (d) of v168 and Lemma P166 (a) of v172; §1).** The bound of Theorem 167 by regions: for every K > 0 there is C such that for every set S in the quadrant u, v ≥ 0 and 0 < t ≤ ½

       Σ_{(Nmt, Nnt) ∈ S} |term(m, n)| ≤ (C/t⁴)·exp(max(sup_S H, −K)/(N²t)).

2. **Theorem 169 (proved, given Lemma P167; §2).** Let F₁ = 1/(−q)_m, F₂ = (−q)_n, s₂ = +1, s₁ = ±1, and q = e^{−t}. Suppose b ≥ 0, or b < 0 with (a − ½)c ≥ b² and |b|·v_c < log 2. Then (0, v_c) is the only maximiser of H_odd, c₁·e^{k_c(v_c)/t} ≤ ψ^{(c,e)} ≤ (C/√t)·e^{k_c(v_c)/t}, and

       f/ψ^{(c,e)} → 1/(1 − s₁·y_c^b/2).

   So t·log|f| → k_c(v_c) = 4π²κ_term, and κ(1) = κ_term. The 19 classes of the census with these factors (194 functions, all with s₁ = −1) satisfy the hypothesis.
3. **Theorem 170 (proved, given Lemma P162 (d) of v168; §3).** Let F₁ = F₂ = 1/(−q), d and e even, and N even. H_even has one maximiser (U*, V*), in the interior; put x₁ = e^{−U*/N}, x₂ = e^{−V*/N}, and E₂ = Σ_{b₁,b₂≥0} q^{Q(Nb₁,Nb₂)}/((−q)_{Nb₁}(−q)_{Nb₂}). Then c·t²·e^{4π²κ_term/(N²t)} ≤ |E₂| and

       f/E₂ → x₁^{d/2}x₂^{e/2}·Ξ_f(ζ),    Ξ_f(ζ) = Σ_{c₁,c₂<N} s₁^{c₁}s₂^{c₂}·ζ^{(ac₁²+2bc₁c₂+cc₂²+dc₁+ec₂)/2}·x₁^{ac₁+bc₂}x₂^{bc₁+cc₂}/((−ζx₁; ζ)_{c₁}(−ζx₂; ζ)_{c₂}).

   Where Ξ_f(ζ) ≠ 0, κ(ζ) = κ_term. At ζ = −1: Ξ_f(−1) = 1 + σ₁r₁ + σ₂r₂ + (−1)^b σ₁σ₂r₁r₂ with r_i = ((1 + x_i)/(1 − x_i))^{1/2} > 1, σ₁ = s₁(−1)^{(a+d)/2}, σ₂ = s₂(−1)^{(c+e)/2}; this is 0 exactly when b is odd, σ₁ = σ₂ = 1 and (r₁ − 1)(r₂ − 1) = 2. This is Theorem 165 of v171 for every such form and all signs. In the census it covers the four classes (2, ∓1, 2; ±, +; 1/(−q), 1/(−q)), 30 functions.
4. **Lemma P168 (proved; §4).** For F₁ = (−q)_m, F₂ = 1/(−q)_n, c = 2, a ≥ 1 and b ≥ −1: H_even(U, V) ≤ π²/15 − U·log(1/U) for all U > 0, V ≥ 0, and H_even(U, V) < π²/15 unless (U, V) = (0, log φ). So κ_term = 1/60 at even order for these classes.
5. **Theorem 171 (proved, given Lemmas P167, P168 and Theorem 161 of v168; §4).** Let F₁ = (−q)_m, F₂ = 1/(−q)_n, c = 2, s₂ = +1, s₁ = ±1, a ≥ 1, b ≥ −1, e even. Then f = Σ_m s₁^m q^{(am²+dm)/2}(−q)_m·Φ(e + 2bm), and at q = ζe^{−t}, N = 2M:

       f/E → Σ_{m=0}^{M−1} s₁^m·ζ^{(am²+dm)/2}·(−ζ; ζ)_m·λ_{e+2bm}(ζ).

   Where the limit is not 0, t·log|f| → π²/(15N²) and κ(ζ) = 1/60 = κ_term. At q = −1 the limit is λ_e(−1) for every a, b, d, s₁, so f/f₀ → 1, −φ, 1/φ for e = 0, 2, 4. Corollary 36 of v169 is the case a = b = 1, s₁ = +1.
6. **Corollary 39 (proved, given Theorem 168 of v173, Theorems 169, 170, 171 and Theorem 165 of v171; §5).** In the census:
   - at q = 1, κ(1) = κ_term for all 228 functions for which Observation M49 of v173 found the bound attained: 34 by Theorem 168, 194 by Theorem 169;
   - at q = −1, κ(−1) = κ_term for 93 of the 96 functions for which it found the bound attained at even order: 5 of the class of d1151 (v171), 7 of its sign twist and the 15 of the classes (2, 1, 2) (Theorem 170), and the 66 with (−q)_m, 1/(−q)_n (Theorem 171). For d1243, d1187 and d1315 the constant at q = −1 is 0; for d1243 the next term gives the exponent (Theorem 174 of v175), for d1187 and d1315 only the upper bound is proved;
   - so each of the 181 functions of the class "neither" whose exponent is a dilogarithm value with no rational form of denominator up to 480 (irrationality not proved; v173, §2, Remark 2) now has that exponent proved at one root: 166 at q = 1 (0.0024569 and 0.0017469), 15 at q = −1 (0.0286958). *(Note of 29 Dec 2026: the answer to search request S14 writes the three exponents as Rogers dilogarithm values of elements of the Bloch group that are not torsion, and names a preprint that would give transcendence if it holds; see the note in `docs/addendum-v173.md`, §2, item 2. Irrationality stays not proved.)*
7. **Observation M50 (verified here; proved in part: the zeros of (a) for the form (2, −1, 2) are zeros for every N, by Theorem 173 of v175, and all zeros for N ≤ 120 by Observation M51 there; §5).** (a) For the form (2, −1, 2) and N ≤ 14, as a function of (d, e) mod 2N and with s₁ = s₂ = +1: Ξ(ζ) = 0 exactly for d + e ≡ 0 mod 2N with d ≡ 2 mod 4, and, if 4 | N, for {d, e} ≡ {N, N + 2}; the same set at every primitive ζ of order N. For the form (2, 1, 2) there is no zero. For the census functions and N ≤ 20 this leaves the zeros d1243 at −1; d1187, d1315 at −1; d1254, d1279 at ±i; d1315 at e(±1/6). (b) At these zeros f/E₂ is of order t: f/(t·E₂) → −1.7071 (d1187) and −2.5606 (d1315) at q = −1, numerically −(1 + √2)/√2 and −(3/2)(1 + √2)/√2. (c) The constants of Theorem 171 for the 66 census functions are not 0 at any primitive root of even order N ≤ 20. (d) Numerically the 194 functions of Theorem 169 agree with their constants within 4·10⁻⁶, and the functions of Theorems 170, 171 at ζ = −1, i, e(1/6) within the errors of §5.

With v173 this closes the count for the functions with two factors (−q)_n^{±1}: where the census measured the termwise exponent, it is now the proved exponent with an explicit constant, up to the zeros of (a) and the non-vanishing at the orders above 2.

---

## 1. A bound by regions

**Lemma P167 (proved, given Lemma P162 (d) of v168 and Lemma P166 (a) of v172).** The statement of §0 item 1; C depends on f, N and K, not on S or t.

*Proof.* From the proof of Theorem 167 of v173, with u = mt, v = nt:

    |term(m, n)| ≤ (C₁/t²)·exp(H(Nu, Nv)/(N²t))·e^{(|d|u+|e|v)/2},    H(U, V) ≤ c₀ − λ(U² + V²) with λ > 0.

Choose R with c₀ − λR²/2 ≤ −K − 1 and R ≥ 1. The terms with (Nu)² + (Nv)² ≤ R² and (Nu, Nv) in S number at most C/t², and each is at most (C/t²)·e^{sup_S H/(N²t)}. A term with (Nu)² + (Nv)² > R² is at most (C₁/t²)·e^{−(K+1)/(N²t)}·e^{−λ(m²+n²)t/2}·e^{(|d|m+|e|n)t/2}, and Σ_{m,n} e^{−λ(m²+n²)t/2+(|d|m+|e|n)t/2} ≤ C/t. So these add up to at most (C/t³)·e^{−(K+1)/(N²t)} ≤ (C/t⁴)·e^{−K/(N²t)}. ∎

---

## 2. q = 1: a factor 1/(−q)_m with a sign

**Theorem 169 (proved, given Lemma P167).** The statement of §0 item 2.

*Proof.* Let q = e^{−t}, g(s) = log(1 + e^{−s}) = B′(s) and σ(s) = e^{−s}/(1 + e^{−s}) = −B″(s), so 0 < σ ≤ ½. As in Theorem 163 of v169, log(−q)_m = Σ_{j≤m} g(jt) lies between B(mt)/t − log 2 and B(mt)/t. Write f = Σ_n β_n·I_n with

    β_n = q^{(cn²+en)/2}(−q)_n > 0,    I_n = Σ_m s₁^m q^{(am²+dm)/2+bmn}/(−q)_m,    ψ^{(c,e)} = Σ_n β_n.

*The maximiser.* H_odd(U, V) = −Q(U, V) − B(U) + B(V) and H_odd(0, V) = k_c(V). k_c′(V) = −cV + g(V) is decreasing and vanishes where e^{cV} = 1 + e^{−V}, that is at v_c; k_c″ ≤ −c. If b ≥ 0, then −aU²/2 − bUV − B(U) < 0 for U > 0, so H_odd(U, V) < k_c(V) ≤ k_c(v_c). If b < 0, the Hessian of H_odd is −[[a − σ(U), b], [b, c + σ(V)]], and (a − σ(U))(c + σ(V)) > (a − ½)c ≥ b², so H_odd is strictly concave. At (0, v_c) its gradient is (|b|v_c − log 2, 0), so H_odd(U, V) ≤ k_c(v_c) − (log 2 − |b|v_c)·U, with equality only at (0, v_c).

*ψ.* ½·e^{k_c(nt)/t − ent/2} ≤ β_n ≤ e^{k_c(nt)/t − ent/2} and k_c(v) ≤ k_c(v_c) − c(v − v_c)²/2. So ψ^{(c,e)} ≤ (C/√t)·e^{k_c(v_c)/t}, a term with |nt − v_c| ≤ t is at least c₁·e^{k_c(v_c)/t}, and for ε > 0 the terms with |nt − v_c| > ε add up to at most C_ε·e^{(k_c(v_c) − cε²/4)/t}.

*The inner sums.* Let w = −b·nt and G_w(u) = uw − au²/2 − B(u). The m-th term of I_n has modulus at most 2·exp(G_w(mt)/t + |d|mt/2). G_w(0) = 0, G_w′(0) = w − log 2 and G_w″ = −a + σ < 0, so G_w(u) ≤ −(log 2 − w)u, and the modulus is at most 2·e^{−(log 2 − w − |d|t/2)m}. Put δ₀ = (log 2)/4 if b ≥ 0 and δ₀ = (log 2 − |b|v_c)/4 if b < 0, and let 𝒩 be the set of all n if b ≥ 0, of the n with nt ≤ v_c + δ₀/|b| if b < 0. For n in 𝒩, w ≤ log 2 − 3δ₀, so for |d|t ≤ 2δ₀ the m-th term is at most 2e^{−2δ₀m} and |I_n| ≤ C_I. For fixed m, q^{(am²+dm)/2}/(−q)_m → 2^{−m}, and q^{bmn} = e^{wm}. So I_n − 1/(1 − s₁e^w/2) → 0 uniformly for n in 𝒩 (cut both series at m₀: the tails are at most 2e^{−2δ₀m₀}/(1 − e^{−2δ₀}), and the first m₀ terms converge uniformly, since e^{wm} ≤ 2^{m₀}).

*Together.* Let L = 1/(1 − s₁y_c^b/2) and η > 0. Choose ε < v_c, with ε ≤ δ₀/|b| if b < 0, such that |1/(1 − s₁e^{−bv}/2) − L| ≤ η for |v − v_c| ≤ ε, and let W = {n : |nt − v_c| ≤ ε}. For small t, |Σ_{n∈W} β_nI_n − L·Σ_{n∈W} β_n| ≤ 2η·ψ^{(c,e)}. Outside W: if b ≥ 0, |Σ_{n∉W} β_nI_n| ≤ C_I·C_ε·e^{(k_c(v_c) − cε²/4)/t}. If b < 0, Lemma P167 with N = 1 and S = {|V − v_c| ≥ ε} gives Σ_{n∉W} Σ_m |term(m, n)| ≤ (C/t⁴)·e^{(k_c(v_c) − η′)/t} with η′ > 0, because sup_S H_odd < k_c(v_c). Both are exponentially smaller than ψ^{(c,e)}, and so is Σ_{n∉W} β_n. Hence limsup |f/ψ^{(c,e)} − L| ≤ 2η for every η. L ≠ 0. ∎

In the census the 19 classes with these factors have b in {−1, 1, 2} and c in {1, 2, 3}. For b = −1 the pairs (a, c) are (1, 2), (1, 3), (2, 1), (2, 2), (2, 3), (3, 1), (3, 2), (3, 3), all with (a − ½)c ≥ 1, and v_c ≤ v₁ = log φ = 0.4812 < log 2. The constants 1/(1 + y_c^b/2):

| c | b | a | functions | κ_term = k_c(v_c)/(4π²) | lim f/ψ^{(c,e)} | largest error in `attained.py` |
| --- | --- | --- | --- | --- | --- | --- |
| 1 | −1 | 2, 3 | 6, 8 | 1/240 | 2/(2 + φ) = 0.552786 | 9·10⁻⁸ |
| 1 | 1 | 2, 3 | 6, 8 | 1/240 | 2/φ² = 0.763932 | 3·10⁻⁸ |
| 2 | −1 | 1, 2, 3 | 6, 9, 12 | 0.0024569 | 0.601555 | 3·10⁻⁷ |
| 2 | 1 | 1, 2, 3 | 6, 9, 12 | 0.0024569 | 0.725985 | 2·10⁻⁷ |
| 2 | 2 | 3 | 12 | 0.0024569 | 0.778258 | 3·10⁻⁷ |
| 3 | −1 | 1, 2, 3 | 8, 12, 16 | 0.0017469 | 0.620975 | 2·10⁻⁶ |
| 3 | 1 | 1, 2, 3 | 8, 12, 16 | 0.0017469 | 0.709428 | 2·10⁻⁶ |
| 3 | 2 | 2, 3 | 12, 16 | 0.0017469 | 0.748771 | 4·10⁻⁶ |

The error is that of f/ψ^{(c,e)}, extrapolated from t = 0.01, 0.005, 0.0025 with two Richardson steps, over all functions of the row (194 in all). For example d63 = (1, −1, 2; d, e) = (1, 0): 0.602338, 0.601946, 0.601751, extrapolated 0.601555.

*Remark.* This is Remark 1 of §2 of v173 as a proof: the maximiser sits on the boundary u = 0, the sum over m is a geometric series with ratio s₁·y_c^b/2, and a sign changes 1/(1 − r) into 1/(1 + r). The variable n, which carries (−q)_n, has its maximiser in the interior and no sign.

---

## 3. Even order: two factors 1/(−q)

**Theorem 170 (proved, given Lemma P162 (d) of v168).** The statement of §0 item 3.

*Proof.* The argument of Theorem 165 of v171 for a general form.

*The maximiser.* A′(u) = −log(1 − e^{−u}) > 0, A″ < 0, and A′(u) → +∞ for u → 0. Let λ > 0 be the smaller eigenvalue of [[a, b], [b, c]]. The Hessian of H_even is at most −λ, so H_even is strictly concave with one maximiser on the closed quadrant, and this is not on the boundary, where a partial derivative is +∞. There aU + bV = −log(1 − e^{−U}) and bU + cV = −log(1 − e^{−V}), so

    x₁^{aN}x₂^{bN} = 1 − x₁^N,    x₁^{bN}x₂^{cN} = 1 − x₂^N.        (∗)

Put H_N(u, v) = H_even(Nu, Nv)/N², (u*, v*) = (U*, V*)/N and μ = H_N(u*, v*) = 4π²κ_term/N². Then H_N(u, v) ≤ μ − λ((u − u*)² + (v − v*)²)/2.

*The terms.* Let τ_{m,n} = q^{Q(m,n)}/((−q)_m(−q)_n), so term(m, n) = s₁^m s₂^n q^{(dm+en)/2}·τ_{m,n} and E₂ = Σ τ_{Nb₁,Nb₂}. By Lemma P162 (d), |log|τ_{m,n}| − H_N(mt, nt)/t| ≤ 2C_N + 2·log(1/t).

*Inside a block.* For b₁, b₂ ≥ 0 put y_i = e^{−Nb_it}; then q^{Nb_ik} = y_i^k for every integer k. For 0 ≤ c₁, c₂ < N, term(Nb₁ + c₁, Nb₂ + c₂)/τ_{Nb₁,Nb₂} is

    B_c(y₁, y₂, t) = s₁^{c₁}s₂^{c₂}·y₁^{ac₁+bc₂+d/2}·y₂^{bc₁+cc₂+e/2}·q^{(ac₁²+2bc₁c₂+cc₂²+dc₁+ec₂)/2}/((−y₁q; q)_{c₁}(−y₂q; q)_{c₂}).

Here N even is used for the signs (s_i^{Nb_i} = 1), and d, e even for the integer exponents d/2, e/2 of y_i. Let ε₀ < min(u*, v*)/2. B_c is continuous for |log(y_i/x_i)| ≤ ε₀ and 0 ≤ t ≤ t₁ (the factors 1 + y_iζ^je^{−jt} are bounded away from 0, for j ≡ M because y_i < 1), and Σ_c B_c(x₁, x₂, 0) = x₁^{d/2}x₂^{e/2}·Ξ_f(ζ).

*From block to block.* Q(N(b₁+1), Nb₂) − Q(Nb₁, Nb₂) = N²(ab₁ + a/2 + bb₂) is a multiple of N, so τ_{N(b₁+1),Nb₂}/τ_{Nb₁,Nb₂} = e^{−N²(ab₁+a/2+bb₂)t}/Π_{j=1}^{N}(1 + y₁ζ^je^{−jt}), and the product is 1 − y₁^N + O(t) with 1 − y₁^N ≥ 1 − e^{Nε₀}x₁^N > 0. So the argument of this ratio is O(t), uniformly; the same holds in the second index.

*The window.* Let η > 0. Choose ε ≤ ε₀ such that |Σ_c B_c(y₁, y₂, t) − x₁^{d/2}x₂^{e/2}Ξ_f| ≤ η for |log(y_i/x_i)| ≤ ε and t ≤ ε, and such that the arguments of the τ_{Nb₁,Nb₂} with |Nb₁t − u*| ≤ ε − Nt and |Nb₂t − v*| ≤ ε − Nt lie in an arc of length ϑ ≤ 1 (any two such blocks are joined by at most 4ε/(Nt) steps). Let E_w be the sum of these τ_{Nb₁,Nb₂}. Then |E_w| ≥ cos ϑ·Σ|τ_{Nb₁,Nb₂}|, and the part of f in these blocks differs from x₁^{d/2}x₂^{e/2}Ξ_f·E_w by at most (η/cos ϑ)·|E_w|.

*Outside.* The other terms have |mt − u*| > ε/2 or |nt − v*| > ε/2 (for t ≤ ε/(4N)), and are at most (C/t²)·e^{μ/t}·e^{−λ((mt−u*)²+(nt−v*)²)/(2t)}·e^{(|d|m+|e|n)t/2}; they add up to at most (C_ε/t⁴)·e^{(μ − λε²/16)/t}. One block of the window has |Nb₁t − u*|, |Nb₂t − v*| ≤ Nt, where H_N ≥ μ − Ct², so |E_w| ≥ c·t²·e^{μ/t}. Hence E₂/E_w → 1 and limsup |f/E₂ − x₁^{d/2}x₂^{e/2}Ξ_f| ≤ η/cos ϑ for every η. With Theorem 167 of v173: where Ξ_f(ζ) ≠ 0, t·log|f| → μ.

*ζ = −1.* N = 2 and (−ζx; ζ)₁ = 1 − x. By (∗), (x₁^a x₂^b)² = (1 − x₁)(1 + x₁), so x₁^a x₂^b/(1 − x₁) = r₁, and likewise x₁^b x₂^c/(1 − x₂) = r₂. The four terms of Ξ_f(−1) are 1, s₁(−1)^{(a+d)/2}r₁, s₂(−1)^{(c+e)/2}r₂ and s₁s₂(−1)^{(a+2b+c+d+e)/2}r₁r₂. For even b this is (1 + σ₁r₁)(1 + σ₂r₂) ≠ 0. For odd b it is 2 − (r₁ − 1)(r₂ − 1) if σ₁ = σ₂ = 1, negative if σ₁ = σ₂ = −1, and positive if σ₁ ≠ σ₂. ∎

For a = c = 2 and b = ∓1 the maximiser is symmetric, U* = V* = −log X with X^{2+b} = 1 − X:

| form | X | κ_term | r at N = 2 | Ξ_f(−1) for (σ₁, σ₂) = (−1, −1), (1, −1) or (−1, 1), (1, 1) |
| --- | --- | --- | --- | --- |
| (2, −1, 2) | 1/2 | 1/24 | 1 + √2 | −4r, 2 + 2r, 0 |
| (2, 1, 2) | 0.68233 (X³ + X = 1) | 0.0286958 | 3.23980 | 1 − 2r − r² = −15.976, 1 + r² = 11.496, 1 + 2r − r² = −3.017 |

For the form (2, −1, 2): σ₁ = −s₁·(−1)^{d/2}, σ₂ = −s₂·(−1)^{e/2}, and the zero is at s₁(−1)^{d/2} = s₂(−1)^{e/2} = −1. With s = (+, +) this is d ≡ e ≡ 2 mod 4 (d1243, Corollary 38 of v171); with s = (−, +) it is d ≡ 0, e ≡ 2 mod 4 (d1187, d1315).

*Remarks.* 1. **Why d and e must be even.** For odd d the factor q^{Nb₁d/2} of a block has the sign (−1)^{b₁d}: consecutive blocks alternate, and the leading terms cancel. This is the case of the classes (1, ±1, 2) with two factors 1/(−q) (v166), which stay below the bound at even order (Remark 3 of §2 of v173). It is a description, not a proof of the size of what is left; that is v166 to v168.

2. **Relations among the constants (proved).** For a = c = 2 put v_c = x^{(2+b)c}/(−ζx; ζ)_c, so that Ξ_{d,e} = Σ s₁^{c₁}ζ^{c₁²+bc₁c₂+c₂²+(dc₁+ec₂)/2}·v_{c₁}v_{c₂} (s₂ = +1). By (∗), x^{(2+b)N} = 1 − x^N = Π_{j=1}^{N}(1 + ζ^jx), so v_c has the period N, and Ξ_{d,e} is a sum over (ℤ/N)² that depends on (d, e) mod 2N. From v_c(1 + ζ^cx) = x^{2+b}v_{c−1}, summed against the other factors:

    Ξ_{d,e} + x·Ξ_{d+2,e} = s₁·x^{2+b}·ζ^{1+d/2}·Ξ_{d+4,e+2b}.

It is the limit of the identity 𝔉(d, e) + 𝔉(d+2, e) = 2Φ(e) + s₁q^{1+d/2}·𝔉(d+4, e+2b) between the double sums (from (1 + q^m)/(−q)_m = 1/(−q)_{m−1}; checked as series), in which Φ(e) is of smaller order. Both are checked in `attained.py`.

---

## 4. Even order: the factors (−q)_m and 1/(−q)_n

**Lemma P168 (proved).** Let F₁ = (−q)_m, F₂ = 1/(−q)_n, c = 2, a ≥ 1 and b ≥ −1, so H_even(U, V) = −aU²/2 − bUV − V² − A(U) + A(V). There is an increasing function D on [0, ∞) with D(0) = 0, D(U) > 0 and D(U) ≥ U·log(1/U) for U > 0, such that H_even(U, V) ≤ π²/15 − D(U); and H_even(0, V) < π²/15 for V ≠ log φ.

*Proof.* K(V) = A(V) − V² = H_even(0, V) is strictly concave, K′(V) = −log(1 − e^{−V}) − 2V vanishes where e^{−2V} = 1 − e^{−V}, at V = log φ, and K(log φ) = π²/6 − Li₂(1/φ) − log²φ = π²/15 (Li₂(1/φ) = π²/10 − log²φ, **classical**; checked numerically). Also A(U) = ∫₀^U −log(1 − e^{−s})ds ≥ ∫₀^U −log s ds = U + U·log(1/U).

If b ≥ 0: H_even(U, V) ≤ K(V) − A(U), and D = A will do.

If b = −1: let g(U) = max_V (K(V) + UV). The maximum is at the solution v = v(U) of 2v + log(1 − e^{−v}) = U; the left side is increasing in v, v(0) = log φ, and g′ = v, so g(U) = π²/15 + ∫₀^U v(s)ds. Let w(s) = s − log(1 − e^{−s}) and p = e^{−s}. Then e^{−w} = p(1 − p) and

    2w + log(1 − e^{−w}) − s = log((1 − p + p²)/(p(1 − p)²)) > 0,    since (1 − p + p²) − p(1 − p)² = (1 − p)² + p²(2 − p) > 0.

So v(s) < w(s) for s > 0. In the same way v(s) ≤ s + 1, because 2(s + 1) + log(1 − e^{−s−1}) ≥ s + 2 + log(1 − 1/e) > s. Hence

    H_even(U, V) ≤ g(U) − aU²/2 − A(U) = π²/15 − ∫₀^U (as + A′(s) − v(s))ds ≤ π²/15 − D(U),    D(U) = ∫₀^U (w(s) − v(s))ds,

using as + A′(s) ≥ w(s). D is increasing and positive, and D(U) ≥ ∫₀^U (A′(s) − 1)ds = A(U) − U ≥ U·log(1/U). ∎

**Theorem 171 (proved, given Lemmas P167, P168 and Theorem 161 of v168).** The statement of §0 item 5.

*Proof.* The double series converges absolutely (Theorem 167), and for fixed m the sum over n is Σ_n q^{n²+(e/2+bm)n}/(−q)_n = Φ(e + 2bm). Let m₀ = 6N.

For m < M: q^{(am²+dm)/2}(−q)_m → ζ^{(am²+dm)/2}(−ζ; ζ)_m, and Φ(e + 2bm)/E → λ_{e+2bm} by Theorem 161 (iii).

For M ≤ m < m₀: (−q)_m has the factor 1 + q^M = 1 − e^{−Mt}, so it tends to 0, and Φ(e + 2bm)/E converges.

For m ≥ m₀: Lemma P167 with S = {U ≥ Nm₀t}. By Lemma P168, sup_S H_even ≤ π²/15 − D(Nm₀t) ≤ π²/15 − Nm₀t·log(1/(Nm₀t)), so these terms add up to at most (C/t⁴)·(Nm₀t)^{m₀/N}·e^{π²/(15N²t)} = C′t²·e^{π²/(15N²t)}. By Theorem 161 (i), |E| ≥ c·t·e^{π²/(15N²t)}, so this part of f/E is O(t).

The upper bound |f| ≤ (C/t⁴)·e^{π²/(15N²t)} is Theorem 167 with κ_term = 1/60 (Lemma P168). At ζ = −1, M = 1 and the limit is λ_e(−1) = Λ_e(−1) for e ≥ 0; f₀/E → Λ₀(−1), and Λ_e(−1)/Λ₀(−1) = 1, −φ, 1/φ for e = 0, 2, 4 (Corollary 34 of v167). ∎

*Remarks.* 1. For b ≥ 0 this is the proof of Corollary 36 of v169 with any a, d and a sign. The case b = −1 is new: there Φ(e − 2m) grows with m, and Lemma P168 is what bounds the product (−q)_m·Φ(e − 2m).

2. The theorem needs no sign: it also gives the limit for the class (1, −1, 2; +, +; (−q), 1/(−q)) (d54, d75, d95, d115, d138, d161), which the census probed at q = 1 only. At q = −1 these six tend to f₀ times 1, −φ, 1/φ as well. With a sign on the variable with 1/(−q) the same proof gives the limit with λ⁻ in place of λ (Theorem 187 of v180).

3. At q = −1 the limit does not depend on a, b, d or the sign: the weights (−q)_m are of order t for m ≥ 1, and only the term m = 0, which is Φ(e), is left. All 66 + 12 functions of the nine classes are, to leading order, the fifth-order functions f₀, f₁ and Φ(4) there.

---

## 5. The census

**Corollary 39 (proved, given Theorem 168 of v173, Theorems 169, 170, 171 and Theorem 165 of v171).** The statement of §0 item 6.

*Proof.* At q = 1 the 228 functions are the 34 with positive terms (Theorem 168 of v173) and the 194 of Theorem 169. At q = −1: the class of d1151 has Ξ ≠ 0 for five of its six members (Corollary 38 of v171); by the table of §3 the constant of Theorem 170 is 0 for d1187 and d1315 only, among the 9 + 15 functions of the three other classes; and the constant of Theorem 171 is Λ_e(−1) ≠ 0. The class "neither" contains the 66 + 100 functions of Theorem 169 with c = 2, 3 and the 15 of the classes (2, 1, 2) (`attained.py`, from `report2.json`). ∎

**Observation M50 (verified here; proved in part: Theorem 173 of v175).** The statement of §0 item 7.

`psi_star/v174/attained.py`, parts 3 and 4.

(a), (b) The constants x^{(d+e)/2}Ξ of Theorem 170 at q = −1, and f/E₂ at q = −e^{−t}:

| class | (d, e): constant at q = −1 |
| --- | --- |
| (2, −1, 2; −, +) | d1162 (0,0): 6.8284; d1187 (0,2): 0; d1212 (0,4): 3.4142; d1230 (2,0): −6.8284; d1254 (2,2): 3.4142; d1279 (2,4): −3.4142; d1297 (4,0): 3.4142; d1315 (4,2): 0; d1339 (4,4): 1.7071 |
| (2, 1, 2; +, +) | d1460 (0,0): −15.9759; d1484 (0,2): 9.4963; d1508 (0,4): −10.9008; d1548 (2,2): −2.0584; d1572 (2,4): 6.4796; d1630 (4,4): −7.4379 |
| (2, 1, 2; −, +) | d1469 (0,0): 11.4963; d1493 (0,2): −2.4919; d1517 (0,4): 7.8443; d1535 (2,0): −13.1966; d1557 (2,2): 7.8443; d1581 (2,4): −9.0044; d1599 (4,0): 7.8443; d1617 (4,2): −1.7003; d1639 (4,4): 5.3524 |

| ζ | class | t | largest error of the extrapolated f/E₂ | largest constant |
| --- | --- | --- | --- | --- |
| −1 | (2, −1, 2; −, +) | 0.01, 0.005, 0.0025 | 4·10⁻⁷ | 6.83 |
| −1 | (2, 1, 2; +, +) | same | 1·10⁻⁵ | 15.98 |
| −1 | (2, 1, 2; −, +) | same | 9·10⁻⁶ | 13.20 |
| i | (2, −1, 2; −, +) | 0.002, 0.001, 0.0005 | 2·10⁻⁷ | 20.83 |
| i | (2, 1, 2; +, +) | same | 5·10⁻⁷ | 44.06 |
| i | (2, 1, 2; −, +) | same | 4·10⁻⁷ | 36.39 |
| e(1/6) | (2, 1, 2; +, +) | 0.001, 0.0005, 0.00025 | 2·10⁻⁵ | 113.79 |

t·log|E₂| approaches 4π²κ_term/N² from above with a difference of the order t·log(1/t) (at q = −1 and the form (2, 1, 2): 0.3138, 0.3020, 0.2943 against 0.2832).

The zeros. In the variables (d, e) mod 2N, with s = (+, +): for the form (2, −1, 2) and every primitive ζ of order N ≤ 14, Ξ_{d,e}(ζ) = 0 exactly on

    {d + e ≡ 0 mod 2N, d ≡ 2 mod 4}  ∪  {(N, N + 2), (N + 2, N)} if 4 | N,

and for the form (2, 1, 2) nowhere. A sign s₁ = −1 is the shift d → d + N in the exponent of ζ. For the members of the census (d, e in {0, 2, 4}) and N ≤ 20 this gives the zeros of §0 item 7 (a) and no others. Where the constant is 0, f/(t·E₂) at the three values of t:

| function | ζ | f/(t·E₂) | extrapolated | equal, to the digits shown, to |
| --- | --- | --- | --- | --- |
| d1187 (0, 2) | −1 | −1.7131, −1.7101, −1.7086 | −1.7071 | −(1 + √2)/√2, which is ζ times the constant of d1339 |
| d1315 (4, 2) | −1 | −2.6018, −2.5812, −2.5709 | −2.5606 | (3/2)·ζ times the constant of d1339 (−2.5607) |
| d1254 (2, 2) | i | −4.4140 − 14.0864i, −4.4287 − 14.0636i, −4.4360 − 14.0522i | −4.4434 − 14.0409i | ζ times the constant of d1187 at i (−14.0409 + 4.4433i) |
| d1279 (2, 4) | i | 9.2926 + 4.8228i, 9.2673 + 4.8108i, 9.2547 + 4.8048i | 9.2421 + 4.7988i | ζ times the constant of d1339 at i (4.7988 − 9.2421i) |

So at a zero the function is smaller by a factor of order t, as d1243 at q = −1 (Observation M47 of v171; proved in Theorem 174 of v175), and the exponent is still κ_term numerically; the coefficient of t looks like another constant of the same class. For the four functions of this table neither is proved.

(c), (d) Theorem 171: the constants at q = −1 are Λ_e(−1) = −1.8901, 3.0582, −1.1681 for e = 0, 2, 4 (the values of §3 of v169). f/E, extrapolated with two Richardson steps, against the constant, relative:

| ζ | t | classes (a, b, 2; −, +), all d of the class and e = 0, 2, 4 | largest error |
| --- | --- | --- | --- |
| −1 | 0.004, 0.002, 0.001 | (1, 1), (2, 1), (3, 1), (3, 2) | 3·10⁻⁶ |
| −1 | same | (1, −1), (2, −1), (3, −1) | 2·10⁻⁵ |
| i | 0.001, 0.0005, 0.00025 | (2, 1) with d = 2, (3, 2) with d = −1 | 6·10⁻⁷ |
| i | same | (1, −1) with d = 1, (2, −1) with d = 0 | 7·10⁻⁶ |
| e(1/6) | same | (1, −1) with d = 3 | 9·10⁻⁵ |

The sum over m was cut at m = 30N, where the terms are below 10⁻¹³·|E|. The 66 constants have modulus at least 1.168 at every primitive root of even order N ≤ 20; the smallest is |Λ₄(−1)|.

---

## 6. Remarks

1. **What is proved now.** For the 916 functions with two factors (−q)_n^{±1}, the census found the termwise exponent in 420 cells with κ_term > 0 (Observation M49). The 228 cells at q = 1 are proved. Of the 192 cells at even order (orders 2 and 4, for the class of d1151 up to 14), four have the constant 0: d1243 and d1187 at q = −1, d1254 and d1279 at q = i (d1315 has no cell at −1 or e(1/6)). For d1243 the exponent is proved from the next term (Theorem 174 of v175); for the other three only the upper bound. The other cells at q = −1 are proved. At the higher orders the limit is proved, and that the constant is not 0 rests on the numerical value of an explicit finite sum (moduli at least 1.17 for N ≤ 20).

2. **The three mechanisms.** (i) A maximiser on the boundary and a geometric inner sum (Theorem 169, q = 1). (ii) A maximiser in the interior and blocks of N² terms with equal phases (Theorem 170, even order; needs d, e even). (iii) A maximiser on the boundary u = 0 where the weights (−q)_m themselves vanish at ζ for m ≥ M (Theorem 171); the sum over m is finite in the limit. The classes that stay below the bound have an interior maximiser with alternating blocks or alternating terms.

3. **What did not work.**

| what was tried | test and outcome | what it means |
| --- | --- | --- |
| a proof of the pattern of zeros of Ξ for the form (2, −1, 2) from a symmetry of the sum over (ℤ/N)²: the shift (c₁, c₂) → (c₁ + M, c₂ + M) | for d + e ≡ 0 mod 2N the phases change by (−1)^{c₁+c₂+M}, but the weights v_c are not invariant under c → c + M; no cancellation term by term follows | the zeros use the values of the weights (at N = 2: r² = 2r + 1), not only the phases; (a) stays an observation |
| the expectation that the sign twist of the class of d1151 has zeros only at q = −1, like d1243 | the scan over N ≤ 20 found zeros also at ±i (d1254, d1279) and e(±1/6) (d1315) | the twist moves d by N, so the set of zeros in (d, e) mod 2N reaches the census members at N = 4, 6 too |
| the numerics of Theorem 171 for b = −1 with the same t as for b ≥ 0 | at ζ = e(1/6) and t from 0.002 the extrapolated value was off by 5·10⁻⁴ (relative); with t from 0.001 by 9·10⁻⁵, and the successive differences have the ratio 1.86, not 2 | the corrections for b = −1 are not a power series in t with a small second term; the limit is approached, but two Richardson steps gain less there |
| the test "t·log\|E₂\| within 0.012 of its limit at t = 0.0025" | failed at q = −1 for the form (2, −1, 2): 0.4234 against 0.4112 | the difference is of the order t·log(1/t), from the factor t^{−1} of the single terms; the script now tests against 3t·log(1/t) |

---

## 7. Open

1. A check of this addendum by the second instance.
2. For the form (2, −1, 2), v175 has the constants in closed form, the two families of zeros for every N, and d1243 at q = −1 (Theorems 172 to 174 there). Open: the order t at the zeros of the sign twist with its coefficient (M50 (b)), and whether there are further zeros for N > 120.
3. Ξ_f(ζ) ≠ 0 for the classes (2, 1, 2) and the non-vanishing of the constants of Theorem 171, for all even N (checked for N ≤ 20). For d1151 itself it is proved (Theorem 173 (i) of v175).
4. Open items 3 and 4 of v173: the functions that grow below the bound (at q = 1 done in v176, at the roots of even order in v178), and the functions with a factor 1/(q)_n or the coupling factor.
5. An asymptotic formula for ψ^{(c,e)} and E₂ themselves (the saddle point with its prefactor), which would turn the limits of Theorems 169, 170 into asymptotic formulas for f.

## Scripts

`psi_star/v174/attained.py` with `run_log.txt` (4 minutes; python-flint, numpy, scipy; reads `census2/`, writes nothing); `psi_star/v174/README.md`.
