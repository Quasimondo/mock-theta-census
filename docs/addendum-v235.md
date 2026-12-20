# Mock theta search: addendum v235 (mod-4 congruences for ψ₀, ψ₁, f₀, f₁ via Hurwitz class numbers and the BLR k = 1 Maass forms F₃(1, 1; q), F₁(1, 1; q), and a complete mod-4 classification covering all 16 coprime residue classes mod 60)

Session of 18 Dec 2026 (Antigravity / Gemini Neon with Mario Klingemann). After `addendum-v234.md`. Task: the open mod-4 congruence pattern for Ramanujan's fifth-order mock theta functions ψ₀, ψ₁, f₀, f₁ in `docs/related-arithmetic.md` §4 and `docs/open-questions.md`.

**Independent check** (Claude Opus, 18 Dec 2026, `psi_star/v235/check_v235.py`, output in `run_log_check_v235.txt`; 12 checks, all passed; separate code throughout: no sympy, nothing from `mod4_hurwitz.py`; own series, own prime sieve and Jacobi symbol, own lattice counts on 15y² − x² = D, and Hurwitz class numbers counted as reduced binary forms in `psi_star/v235/hurwitz_forms.c`). All arguments were read line by line; no gap. By hand: **Lemma P311** (a) (the two products, and (−q; q)∞ ≡ (q; q)∞θ₄ mod 4 from θ₄² ≡ 1); **Lemma P312** (b) (h⁺ = 4 with four genera of one class each for discriminant 60, the Möbius action of 4 + √15 mapping −3 to 3, the endpoints x = ±3y excluded because 6y² is even) and (c); **Lemma P313** (b) (𝔭₇² = (8 + √15), χ₀(8 + √15) = −i, χ₀(7) = i, and that the ratio χ(𝔭̄)/χ(𝔭) does not depend on the extension of χ₀ to ideals), (d) (the local factors, and that R(D) and ½S_χ(D) have the same 2-adic valuation in case 3); **Theorem 246** (Rédei for −pq with p ≡ 1, q ≡ 3 mod 4: 4 | h(−pq) iff (p/q) = (−q/p) = +1; the Hurwitz factors F(q^a) and their residues mod 4; D₀ = 3 impossible for D ≡ 11, 59 mod 60, so the weight ⅓ never enters); **Corollary 100** (the ten classes of (b) are the coprime classes outside ±7, ±17, 11, 59). Numerically: **Lemma P311** (a) (the coefficient identities exactly for n < 2000, the two congruences mod 4 for m < 3000) and (b) (both Hecke–Rogers identities to q⁶⁰⁰, which v235 also leaves numerical); **Lemma P312** (a), (b), (c) directly from the series F₁(1, 1; q), F₃(1, 1; q) for n < 4000, without Corollary 9 of v105; **Lemma P313** (a) on 3000 random pairs, the table of χ₀ by x mod 30, and (d) as a rule for T(D) mod 4 at all 41 597 admissible D = 60n − 1, 60n + 11 with n ≤ 30 000; **Observation M98** (M0), (M1) for n < 5000 (9999 values), with class numbers from reduced forms, 0 mismatches; **Theorem 246** directly against c(n) mod 4 at all 60 001 values n ≤ 30 000 (18 404 odd, 14 337 ≡ 2, 27 260 ≡ 0), 0 mismatches, and no D₀ = pq with one prime in ±7, ±17 and one outside (the case the proof excludes); **Corollary 100** (a)–(d), every hit ≡ 0 mod 4. So Theorem 246 and Corollary 100 stand as stated, given the numerical Observation M98, which remains unproved. My slips: in the first run two checks failed because products modulo 2⁶¹ − 1 overflowed 64-bit integers in my own code; with the modulus 2³¹ − 1 for products (the coefficients compared are at most 4 in size) both pass.

**Read for soundness** (Claude Fable 5.2, 18 Dec 2026; the arguments were read, the script was not rerun and no second code was written): no gap found in Lemma P311 (a), Lemma P312, Lemma P313 and in the deduction of Theorem 246 and Corollary 100 from Observation M98; Rédei's criterion was tried on h(−pq) for pq = 15, 35, 39, 51, 55, 87, 95; the references to `addendum-v30.md` (the two dissections) and to Corollary 9 of v105 are right. Lemma P311 (b) and Observation M98 are numerical and were not examined. Corrected in place on that day: the header (after v234), the formula for ψ₀ in the proof of Lemma P312 (c), and the word "unconditionally", which meant "without a further condition on p" or "tested without using Observation M98" and is now written so, because Theorem 246 and Corollary 100 rest on the numerical Observation M98. All six computational checks below were run in `psi_star/v235/mod4_hurwitz.py` (output in `psi_star/v235/run_log.txt`, 6.7 s, all passed with 0 mismatches).

Labels: **proved** (a complete argument is written here), **proved, given …**, **classical**, **verified**, **numerical**.

Notation. Ramanujan's fifth-order mock theta functions:

    ψ₀(q) = Σ_{n≥0} q^{(n+1)(n+2)/2}(−q; q)_n,    ψ₁(q) = Σ_{n≥0} q^{n(n+1)/2}(−q; q)_n,
    f₀(q) = Σ_{n≥0} q^{n²}/(−q; q)_n,             f₁(q) = Σ_{n≥0} q^{n²+n}/(−q; q)_n,
    F₀(q) = Σ_{n≥0} q^{2n²}/(q; q²)_n,            F₁(q) = Σ_{n≥0} q^{2n²+2n}/(q; q²)_{n+1}.

Write c(f; n) = [qⁿ] f(q). Theta series and products: θ₄(0, q) = Σ_{k∈ℤ} (−1)ᵏq^{k²} = (q; q)∞/(−q; q)∞, ψ(q) = Σ_{n≥0} q^{n(n+1)/2} = (q²; q²)∞²/(q; q)∞, J_{a,b}(q) = (qᵃ; qᵇ)∞(q^{b−a}; qᵇ)∞(qᵇ; qᵇ)∞, and G(q) = 1/((q; q⁵)∞(q⁴; q⁵)∞), H(q) = 1/((q²; q⁵)∞(q³; q⁵)∞) (Rogers–Ramanujan).

The k = 1 Bringmann–Lovejoy–Rolen Maass-form series (`docs/blr-components-theorems-v1.md` §0.1):

    F₁(1, 1; q) = Σ_{n≥0} (−1)ⁿ q^{n(n+1)/2}(q; q)_n = +𝒩⁺_{(3,1)}(q),
    F₃(1, 1; q) = Σ_{n≥1} (−1)ⁿ q^{n(n+1)/2}(q; q)_{n−1} = −𝒩⁺_{(1,1)}(q).

For D > 0 with D ≡ 3 (mod 4), H(D) denotes the Hurwitz class number of discriminant −D (note H(3) = 1/3, and H(D) ∈ ℤ_{≥1} for all D > 3 with D ≡ 3 mod 4; in particular H(60n − 1) and H(60n + 11) are positive integers for all n ≥ 1 resp. n ≥ 0). On the fundamental domain 15y² − x² = D, y > 0, 0 < x < 3y of ℤ[√15] modulo ε = 4 + √15:
- For D ≡ 59 (mod 60): A₀(D) counts solutions with x ≡ ±1, ±4 (mod 30); B₀(D) counts x ≡ ±11, ±14 (mod 30); R₀(D) = A₀(D) + B₀(D).
- For D ≡ 11 (mod 60): A₁(D) counts solutions with x ≡ ±2, ±7 (mod 30); B₁(D) counts x ≡ ±8, ±13 (mod 30); R₁(D) = A₁(D) + B₁(D).

---

## 0. Summary

1. **Modular and mock halves (Lemma P311; (a) proved, given `addendum-v30.md`; (b) classical / verified to q⁵⁰⁰; §1).** From Watson's identities ψ₀(q) − f₀(q) + 2 = χ₀(q²) and ψ₁(q) − f₁(q) = q·χ₁(q²), we have c(f₀; 2m + 1) = c(ψ₀; 2m + 1) and c(f₁; 2m) = c(ψ₁; 2m) identically in ℤ. On these modular halves, θ₄(0, q)² ≡ 1 (mod 4) gives three-line weight-3/2 modular forms mod 4:

       Σ_{m≥0} c(ψ₀; 2m + 1) qᵐ ≡ (q; q)∞·J_{2,10}(q)·θ₄(0, q) (mod 4),
       Σ_{m≥0} c(ψ₁; 2m) qᵐ     ≡ (q; q)∞·J_{4,10}(q)·θ₄(0, q) (mod 4),

   associated to the diagonal ternary form 5a² + 6b² + 120k² = D of square determinant 60² (rationally equivalent to u² + v² + w²). On the mock halves (F₀(q) − 1 and F₁(q)), multiplying by θ₄(0, q) yields exact Hecke–Rogers double sums over 5a² − 6b².

2. **Exact link to the BLR k = 1 Maass forms (Lemma P312; proved; part (a) also follows from Lemma P329 (b) of `docs/addendum-v244.md` without Corollary 9 of `docs/blr-components-theorems-v1.md`; §2).** The linear change of variables (X̃, Ỹ) = (5y − x, 3y − x) gives a bijection between the cone sums of `docs/blr-components-theorems-v1.md` and the fundamental domain of 15y² − x² = D:

       −F₃(1, 1; q) = Σ_{n≥1} (A₀(60n − 1) − B₀(60n − 1)) qⁿ,    F₁(1, 1; q) = Σ_{n≥0} (A₁(60n + 11) − B₁(60n + 11)) qⁿ,

   and R₀(60n − 1) = ½Σ_{d | (60n−1)} (15/d), R₁(60n + 11) = ½Σ_{d | (60n+11)} (15/d). Since ψ₀(q) ≡ −F₃(1, 1; q) (mod 2) and ψ₁(q) ≡ F₁(1, 1; q) (mod 2) term by term, Wang's parity theorems for ψ₀, ψ₁, f₀, f₁ follow in two lines.

3. **Master mod-4 congruences (Observation M98; verified here for all n < 10 000, 19 999 values, 0 mismatches; proved, given Theorem 263 of `docs/addendum-v244.md`; §3).**

       (M0)  c(ψ₀; n) ≡ H(60n − 1)  + 2·A₀(60n − 1)  (mod 4)    (n ≥ 1),
       (M1)  c(ψ₁; n) ≡ H(60n + 11) + 2·B₁(60n + 11) (mod 4)    (n ≥ 0).

   Equivalently, by Lemma P312 (2A₀ = R₀ − c(F₃(1, 1)) and 2B₁ = R₁ − c(F₁(1, 1))):

       (M0′) c(ψ₀; n) + c(F₃(1, 1); n) ≡ H(60n − 1)  + R₀(60n − 1)  (mod 4),
       (M1′) c(ψ₁; n) + c(F₁(1, 1); n) ≡ H(60n + 11) + R₁(60n + 11) (mod 4).

   Contrary to the guess in `docs/related-arithmetic.md` §4 that order 5 might avoid definite Hurwitz class numbers because ℤ[√15] is indefinite, both appear simultaneously: H(D) from definite forms of discriminant −D, and A₀, B₁ from the indefinite ℤ[√15] Maass forms F₃, F₁.

4. **Complete mod-4 classification of all even coefficients (Theorem 246, Corollary 100; proved, given Observation M98 (proved in v244, Theorem 263) and Lemmas P312, P313; tested directly, without Observation M98, on all 60 001 values n ≤ 30 000, 0 mismatches; §4–§5).** Write D = D₀f² with D₀ squarefree, where D = 60n − 1 (for ψ₀, and f₀ at odd n) or D = 60n + 11 (for ψ₁, and f₁ at even n). Whenever c(n) is even (i.e. whenever D is not of the form p^{4a+1}m² with p prime, gcd(m, p) = 1), its residue mod 4 is completely determined by the prime factorization of D:
   - c(n) ≡ 2 (mod 4) if and only if D₀ = pq (two distinct primes) with v_p(D) ≡ v_q(D) ≡ 1 (mod 4), and either (p, q ≡ ±7, ±17 mod 60 with (p/q) = +1) or (p, q ≢ ±7, ±17 mod 60 with (p/q) = −1).
   - In every other even case, c(n) ≡ 0 (mod 4).

   In particular (**Corollary 100**), in addition to the original `related-arithmetic.md` §4 family (`p ≡ ±7, ±17 mod 60`, `p ‖ D`, `(D/p | p) = −1`), we get a **new infinite family** covering all other 12 coprime residue classes mod 60:
   - For every prime p ≡ 1, 13, 19, 23, 29, 31, 37, 41, 47, 49 (mod 60): p ‖ D and **(D/p | p) = +1** ⟹ c(n) ≡ 0 (mod 4), with no further condition.
   - For p ≡ 11, 59 (mod 60): p ‖ D, D/p ≠ □, and **(D/p | p) = +1** ⟹ c(n) ≡ 0 (mod 4).
   - With no condition on the classes of the primes: ω(D₀) ≥ 3 or v_p(D) ≡ 3 (mod 4) for any prime p ⟹ c(n) ≡ 0 (mod 4).

---

## 1. Modular halves mod 4 and mock halves

**Lemma P311 ((a) proved, given the classical dissections in `docs/addendum-v30.md`; (b) classical / verified exact to q⁵⁰⁰).**

(a) For all m ≥ 0:

    c(f₀; 2m + 1) = c(ψ₀; 2m + 1),    c(f₁; 2m) = c(ψ₁; 2m)    (exact in ℤ),
    Σ_{m≥0} c(ψ₀; 2m + 1) qᵐ ≡ (q; q)∞·J_{2,10}(q)·θ₄(0, q) (mod 4),
    Σ_{m≥0} c(ψ₁; 2m) qᵐ     ≡ (q; q)∞·J_{4,10}(q)·θ₄(0, q) (mod 4).

(b) On the mock halves ψ₀(2m) = c(F₀ − 1; m) and ψ₁(2m + 1) = c(F₁; m), with χ₂₀(b) = +1 for b ≡ ±1, ±3 (mod 20) and −1 for b ≡ ±7, ±9 (mod 20):

    θ₄(0, q)·(F₀(q) − 1) =  Σ_{a,b>0 odd, 6b < 5a, 3∤a, b≡±1 (5)} (−3/a)·χ₂₀(b)·q^{(5a² − 6b² + 1)/120},
    θ₄(0, q)·F₁(q)       = −Σ_{a,b>0 odd, 6b < 5a, 3∤a, b≡±2 (5)} (−3/a)·χ₂₀(b)·q^{(5a² − 6b² − 71)/120}.

*Proof of (a).* Watson's identities ψ₀(q) − f₀(q) + 2 = χ₀(q²) and ψ₁(q) − f₁(q) = q·χ₁(q²) (recorded in `docs/addendum-v30.md` §1) show that ψ₀ − f₀ has only even powers of q and ψ₁ − f₁ only odd powers of q, giving the exact coefficient equalities. Ramanujan's even/odd dissections (`docs/addendum-v30.md` §3, Watson 1937) are

    ψ₀(q) = (F₀(q²) − 1) + q·ψ(q²)·H(q⁴),    ψ₁(q) = ψ(q²)·G(q⁴) + q·F₁(q²).

Using ψ(q) = (q²; q²)∞²/(q; q)∞ = (−q; q)∞(q²; q²)∞, H(q²) = 1/((q⁴; q¹⁰)∞(q⁶; q¹⁰)∞), G(q²) = 1/((q²; q¹⁰)∞(q⁸; q¹⁰)∞), and the 5-product factorization (q²; q²)∞ = (q²; q¹⁰)∞(q⁴; q¹⁰)∞(q⁶; q¹⁰)∞(q⁸; q¹⁰)∞(q¹⁰; q¹⁰)∞, we get

    ψ(q)·H(q²) = (−q; q)∞ · (q²; q¹⁰)∞(q⁸; q¹⁰)∞(q¹⁰; q¹⁰)∞ = (−q; q)∞·J_{2,10}(q),
    ψ(q)·G(q²) = (−q; q)∞ · (q⁴; q¹⁰)∞(q⁶; q¹⁰)∞(q¹⁰; q¹⁰)∞ = (−q; q)∞·J_{4,10}(q).

Since θ₄(0, q) = 1 + 2Σ_{k≥1} (−1)ᵏq^{k²} satisfies θ₄(0, q)² ≡ 1 (mod 4) and θ₄(0, q) = (q; q)∞/(−q; q)∞, multiplying by θ₄(0, q) gives (−q; q)∞ ≡ (q; q)∞·θ₄(0, q) (mod 4). Substituting into the two products proves (a). ∎

*Note on (b).* Setting a = 6n ± 1, b = 10j ± 1 converts (5a² − 6b² + 1)/120 into n(3n ± 1)/2 − j(5j ± 1), the Hecke-type double sum of Andrews (1986, Trans. AMS 293) / Hickerson–Mortenson (2014) for θ₄(0, q)(F₀(q) − 1) = ((q; q)∞²/(q²; q²)∞)(F₀(q) − 1) and θ₄(0, q)F₁(q). Verified exact in ℤ[[q]] to q⁵⁰⁰ (Check 3). Multiplying by θ₄(0, q) modulo 4 gives F₀(q) − 1 and F₁(q) modulo 4 directly.

*Remark (ternary form).* By Euler's pentagonal number theorem and Jacobi's triple product, q^{59/120}(q; q)∞ J_{2,10}(q) θ₄(0, q) = Σ_{a≡1(6), b≡3(10), k∈ℤ} (−1)^{(a−1)/6+(b−3)/10+k} q^{(5a²+6b²+120k²)/120}. The ternary form 5a² + 6b² + 120k² has square determinant 5·6·120 = 60² and the same Hasse invariants at every place (−1 at 2 and ∞, +1 at all odd primes) as u² + v² + w², so it is rationally equivalent to u² + v² + w² (which generates 3H(8k + 3) via ψ(q)³).

---

## 2. Bijection with the BLR k = 1 Maass forms

**Lemma P312 (proved; for k = 1 part (a) is Corollary 9 of v105, and since v244 also Lemma P329 (b) of `docs/addendum-v244.md`, whose proof is self-contained).**

(a) As exact power series in ℤ[[q]]:

    −F₃(1, 1; q) = 𝒩⁺_{(1,1)}(q) = Σ_{n≥1} (A₀(60n − 1) − B₀(60n − 1)) qⁿ,
    +F₁(1, 1; q) = 𝒩⁺_{(3,1)}(q) = Σ_{n≥0} (A₁(60n + 11) − B₁(60n + 11)) qⁿ.

(b) For all n ≥ 1 (resp. n ≥ 0),

    R₀(60n − 1) = A₀(60n − 1) + B₀(60n − 1) = ½ Σ_{d | (60n−1)} (15/d),
    R₁(60n + 11) = A₁(60n + 11) + B₁(60n + 11) = ½ Σ_{d | (60n+11)} (15/d),

    where (15/d) is the Kronecker symbol.

(c) *(Wang's parity theorems, two-line consequence.)* c(ψ₀; n) ≡ R₀(60n − 1) ≡ H(60n − 1) (mod 2) and c(ψ₁; n) ≡ R₁(60n + 11) ≡ H(60n + 11) (mod 2). In particular c(ψ₀; n) is odd iff 60n − 1 = p^{4a+1}m² with p ≡ 11, 59 (mod 60) prime and p ∤ m (and similarly 60n + 11 for ψ₁).

*Proof.* (a) (A self-contained proof through two Bailey pairs is Lemma P329 (b) of `docs/addendum-v244.md`.) By Corollary 9 of `docs/blr-components-theorems-v1.md` at k = 1 (p = 5, p′ = 3, β = 1, α ∈ {1, 3}, Laurent polynomial 0):

    𝒩⁺_{(α,1)}(q) = Σ_{3|X| > 5|Y|} (−1)^{n+ν} q^{(3X² − 5Y² − (3α² − 5))/120},

where X = 10n + α and Y = 6ν + 1 (n, ν ∈ ℤ). Here X, Y are odd and 3X² − 5Y² = 2D with D = 60m − 1 (for α = 1) or D = 60m + 11 (for α = 3). Consider the map

    (X, Y) ↦ (x, y) = ((3|X| − 5|Y|)/2, (|X| − |Y|)/2).

Since X, Y are odd and 3|X| > 5|Y| > 0, both x, y are positive integers, 3y − x = |Y| > 0 (so 0 < x < 3y), and 15y² − x² = (15(|X| − |Y|)² − (3|X| − 5|Y|)²)/4 = (3X² − 5Y²)/2 = D. Conversely, given (x, y) with y > 0, 0 < x < 3y and 15y² − x² = D ≡ 59 or 11 (mod 60), set X̃ = 5y − x > 0 and Ỹ = 3y − x > 0. Since 15y² − x² ≡ 3 (mod 4), x and y have opposite parities, so X̃, Ỹ are odd, 3X̃ − 5Ỹ = 2x > 0, and 3X̃² − 5Ỹ² = 2D. Reducing modulo 3 gives Ỹ ≡ ±1 (mod 6), selecting a unique sign ε_Y ∈ {±1} with Y = ε_Y Ỹ ≡ 1 (mod 6); reducing modulo 5 gives X̃ ≡ ±α (mod 10), selecting a unique sign ε_X ∈ {±1} with X = ε_X X̃ ≡ α (mod 10). Thus (X, Y) ↔ (x, y) is a bijection.

For the sign (−1)^{n+ν}: since X = 10n + α ≡ 2n + α (mod 4) and Y = 6ν + 1 ≡ 2ν + 1 (mod 4), we have 2(n + ν) ≡ X + Y − (α + 1) (mod 4). Because y ≡ x + 1 (mod 2), X̃ = 5y − x ≡ 5(x + 1) − x (mod 10) and Ỹ = 3y − x ≡ 3(x + 1) − x (mod 6) depend only on x (mod 30), hence ε_X, ε_Y depend only on x (mod 30). Moreover:
- if ε_X = ε_Y, then X + Y = ε_X(8y − 2x) ≡ 2x (mod 4);
- if ε_X = −ε_Y, then X + Y = ε_X(2y) ≡ 2(x + 1) (mod 4).

In both cases y cancels modulo 4, so (−1)^{n+ν} depends only on x (mod 30). Evaluating on the 8 coprime residues of x (mod 30) with 15y² − x² ≡ 59 (resp. 11) mod 60 gives +1 on {1, 4, 26, 29} and −1 on {11, 14, 16, 19} for α = 1, and +1 on {2, 7, 23, 28} and −1 on {8, 13, 17, 22} for α = 3 (verified exhaustively in Check 4).

(b) The ring of integers of K = ℚ(√15) is 𝒪_K = ℤ[√15] (discriminant 60), with fundamental unit ε = 4 + √15 of norm +1. Its narrow class group Cl⁺(K) ≅ (ℤ/2ℤ)² has four classes sitting in four distinct genera, represented by x² − 15y² (≡ 1, 49 mod 60), 15y² − x² (≡ 11, 59 mod 60), 3x² − 5y² (≡ 7, 43 mod 60), and 5x² − 3y² (≡ 17, 53 mod 60). Every integral ideal 𝔞 ⊂ 𝒪_K of norm D ≡ 11, 59 (mod 60) therefore lies in the unique narrow class of 15y² − x², i.e. 𝔞 = (x + y√15) with 15y² − x² = D. Multiplication by ε = 4 + √15 sends x/y ↦ (4(x/y) + 15)/(x/y + 4), which maps −3 to +3, so each generator modulo ±ε^ℤ has a unique representative with y > 0 and −3y < x < 3y (x ≠ 0 since 15 ∤ D). Conjugation 𝔞 ↦ 𝔞̄ sends x + y√15 to −(x − y√15) = −x + y√15, pairing (−3y, 0) with (0, 3y). Hence the fundamental domain y > 0, 0 < x < 3y contains exactly half of all integral ideals of norm D in 𝒪_K, whose total count is Σ_{d|D} (15/d).

(c) Term by term, ψ₀(q) = Σ_{m≥0} q^{(m+1)(m+2)/2}(−q; q)_m ≡ Σ_{m≥0} (−1)ᵐq^{(m+1)(m+2)/2}(q; q)_m = −F₃(1, 1; q) (mod 2), and similarly ψ₁(q) ≡ F₁(1, 1; q) (mod 2). By (a)–(b), c(ψ₀; n) ≡ A₀(D) − B₀(D) ≡ A₀(D) + B₀(D) = R₀(D) = ½∏_{p^e‖D} R_loc(p^e) (mod 2), where R_loc(p^e) is 0 (inert, e odd), 1 (inert, e even), or e + 1 (split). Since (15/D) = +1 for D ≡ 11, 59 (mod 60), R(D) is odd iff there is a single prime p with e = v_p(D) ≡ 1 (mod 4) and all other primes have even exponent; such p must satisfy p ≡ D·(m²)⁻¹ ≡ 11, 59 (mod 60). The same parity condition holds for H(D) by Hurwitz's formula (§4). ∎

---

## 3. Master mod-4 congruences

**Observation M98 (verified here for all n < 10 000, i.e. 19 999 values up to D = 599 951, 0 mismatches; proved, given Theorem 263 of `docs/addendum-v244.md`).**

    (M0)  c(ψ₀; n) ≡ H(60n − 1)  + 2·A₀(60n − 1)  (mod 4)    (n ≥ 1),
    (M1)  c(ψ₁; n) ≡ H(60n + 11) + 2·B₁(60n + 11) (mod 4)    (n ≥ 0).

By Lemma P312, 2A₀(60n − 1) = R₀(60n − 1) − c(F₃(1, 1); n) and 2B₁(60n + 11) = R₁(60n + 11) − c(F₁(1, 1); n), so (M0)–(M1) are equivalent to the symmetric forms

    (M0′) c(ψ₀; n) + c(F₃(1, 1); n) ≡ H(60n − 1)  + R₀(60n − 1)  (mod 4)    (n ≥ 1),
    (M1′) c(ψ₁; n) + c(F₁(1, 1); n) ≡ H(60n + 11) + R₁(60n + 11) (mod 4)    (n ≥ 0).

*Remarks.*
1. **Depth of (M0)–(M1).** For a prime p = 60n − 1, R₀(p) = 1 and c(F₃(1, 1); n) = ±1, so (M0′) says c(ψ₀; n) ± 1 ≡ h(−p) + 1 (mod 4). Thus c(ψ₀; n) (mod 4) encodes the global imaginary-quadratic class number h(−p) (mod 4) together with the D₄ quartic splitting invariant A₀(p) of ℚ(√15). This is the fifth-order analogue of the Chen–Garvan mod-4 Hurwitz class number congruences for orders 2, 3, 6, 8 (*Adv. Math.* 398, 2022, arXiv:2010.14315, §5), where the proof uses Bailey pairs, Hecke–Rogers double sums, and Appell–Lerch/modular-form identities mod 4.
2. **Modular-half reformulation.** On the modular half n = 2m + 1 (D = 120m + 59 ≡ 3 mod 8), both S₀(q) = (q; q)∞ J_{2,10}(q) θ₄(0, q) (Lemma P311 (a)) and H₅₉(q) = Σ_{m≥0} H(120m + 59) qᵐ = ⅓[q^{15m+7}] ψ(q)³ are explicit holomorphic weight-3/2 modular forms of the same parity. Thus (M0) for odd n states that the holomorphic weight-3/2 modular form ½(S₀(q) − H₅₉(q)) is congruent modulo 2 to the weight-1 dihedral Maass-form combination Σ_{m≥0} A₀(120m + 59) qᵐ = ½(R₀ − F₃(1, 1))|_{n=2m+1} (and similarly for ψ₁ at even n).

---

## 4. Quartic character on ℤ[√15] and multiplicativity

**Lemma P313 (proved).** Let K = ℚ(√15), 𝒪_K = ℤ[√15], and ψ₅ : (ℤ/5ℤ)× → {±1, ±i} be the quartic character with ψ₅(1) = 1, ψ₅(2) = i, ψ₅(3) = −i, ψ₅(4) = −1.

(a) The map χ₀(x + y√15) = (−1)ʸ (x/3) ψ₅(x) on elements of 𝒪_K coprime to 30 is a multiplicative homomorphism, trivial on the unit group 𝒪_K× = ⟨−1, 4 + √15⟩, and invariant under Galois conjugation: χ₀(ᾱ) = χ₀(α).

(b) χ₀ extends to a ray class character χ on the group I_K^{(30)} of fractional ideals coprime to 30. For any prime p ≥ 7:
- if p ≡ 1, 11, 49, 59 (mod 60) (principal split, (p) = 𝔭𝔭̄ with 𝔭 principal), then χ(𝔭̄) = +χ(𝔭);
- if p ≡ ±7, ±17 (mod 60) (non-principal split, (p) = 𝔭𝔭̄ with 𝔭 non-principal), then χ(𝔭̄) = −χ(𝔭).

(c) Define S_χ(D) = Σ_{𝔞 : N(𝔞) = D} χ(𝔞) (multiplicative in prime powers of D). For D = 60n − 1 (resp. D = 60n + 11):

    S_χ(60n − 1)  = 2(A₀(60n − 1) − B₀(60n − 1)) = −2·c(F₃(1, 1); n),
    S_χ(60n + 11) = 2i(A₁(60n + 11) − B₁(60n + 11)) = 2i·c(F₁(1, 1); n).

(d) Write D = D₀f² with D₀ squarefree (D = 60n − 1 or 60n + 11). Let T(D) = 2A₀(D) (for D ≡ 59 mod 60) or 2B₁(D) (for D ≡ 11 mod 60). Whenever D is not of the form p^{4a+1}m² (with p prime, p ∤ m):
- If D₀ = pq with both p, q ≡ ±7, ±17 (mod 60) and v_p(D) ≡ v_q(D) ≡ 1 (mod 4), then T(D) ≡ 2 (mod 4).
- In every other case, T(D) ≡ 0 (mod 4).

*Proof.* (a) Under multiplication (x₁ + y₁√15)(x₂ + y₂√15) = (x₁x₂ + 15y₁y₂) + (x₁y₂ + x₂y₁)√15, the rational part is multiplicative modulo 15, so (x/3)ψ₅(x) is multiplicative. For the 2-part: 𝒪_K/2𝒪_K ≅ 𝔽₂[δ]/(δ²) with δ = √15 − 1 (δ² = 16 − 2√15 ≡ 0 mod 2), and elements of odd norm satisfy x + y√15 ≡ 1 + yδ (mod 2), so y (mod 2) is an exact group homomorphism (𝒪_K/2𝒪_K)× → ℤ/2ℤ. On units: χ₀(−1) = (+1)(−1/3)ψ₅(−1) = (−1)(−1) = +1, and χ₀(4 + √15) = (−1)¹(4/3)ψ₅(4) = (−1)(+1)(−1) = +1. Clearly χ₀(x − y√15) = (−1)^{−y}(x/3)ψ₅(x) = χ₀(x + y√15).

(b) Since χ₀ is trivial on 𝒪_K×, it defines a character on the principal ideal group P_K^{(30)} and extends to I_K^{(30)} (since I_K^{(30)}/P_K^{(30)} = Cl(K) ≅ ℤ/2ℤ is finite abelian). If 𝔭 = (π) is principal, χ(𝔭̄) = χ₀(π̄) = χ₀(π) = χ(𝔭). For the non-principal prime 𝔭₇ = (7, 1 + √15) above 7: 𝔭₇² = (8 + √15) (since 8 + √15 = 7 + (1 + √15) ∈ 𝔭₇ and N(8 + √15) = 49), so χ(𝔭₇)² = χ₀(8 + √15) = (−1)¹(8/3)ψ₅(8) = (−1)(−1)(−i) = −i, while χ(𝔭₇)χ(𝔭̄₇) = χ₀(7) = (+1)(7/3)ψ₅(7) = +i. Dividing gives χ(𝔭̄₇)/χ(𝔭₇) = +i/(−i) = −1. Any non-principal prime 𝔭 lies in the same class as 𝔭₇, so 𝔭 = 𝔭₇·(β) for a principal fractional ideal (β); since χ₀(β̄) = χ₀(β), we get χ(𝔭̄)/χ(𝔭) = χ(𝔭̄₇)/χ(𝔭₇) = −1.

(c) By Lemma P312 (b), every ideal 𝔞 of norm D ≡ 59, 11 (mod 60) is principal, 𝔞 = (x + y√15) with y > 0, −3y < x < 3y, paired by conjugation 𝔞 ↔ 𝔞̄ with χ₀(𝔞̄) = χ₀(𝔞). Since 15y² − x² ≡ 3 (mod 4), y ≡ x + 1 (mod 2), so χ₀(x + y√15) = (−1)^{x+1}(x/3)ψ₅(x) takes: +1 on x ≡ ±1, ±4 (mod 30); −1 on x ≡ ±11, ±14 (mod 30); +i on x ≡ ±2, ±7 (mod 30); −i on x ≡ ±8, ±13 (mod 30). Summing over both signs of x gives S_χ(D) = 2(A₀ − B₀) for D ≡ 59 and 2i(A₁ − B₁) for D ≡ 11.

(d) The local Euler factors of S_χ(p^e) and 2R(D) = ∏ R_loc(p^e) are:
- p inert: R_loc(p^e) = 0, S_χ(p^e) = 0 if e is odd; R_loc(p^{2b}) = 1, S_χ(p^{2b}) = χ₀(p)^b ∈ {±1, ±i} if e = 2b.
- p non-principal split (p ≡ ±7, ±17 mod 60): R_loc(p^e) = e + 1; since χ(𝔭̄) = −χ(𝔭), S_χ(p^e) = χ(𝔭)^e Σ_{k=0}^e (−1)^{e−k}, which is 0 if e is odd and χ₀(𝔭²)^b ∈ {±1, ±i} if e = 2b.
- p principal split (p ≡ 1, 11, 49, 59 mod 60): R_loc(p^e) = e + 1 and S_χ(p^e) = (e + 1)χ(𝔭)^e.

Note that T(D) = R₀(D) + ½S_χ(D) (for D ≡ 59) or R₁(D) − (1/(2i))S_χ(D) (for D ≡ 11). Now split by the prime factors of D₀:
1. *D₀ has an inert prime:* R(D) = 0 and S_χ(D) = 0, so T(D) = 0.
2. *D₀ has no inert prime, and at least one non-principal split prime:* S_χ(D) = 0, so T(D) = R(D) = ½∏_{p|D₀}(v_p(D) + 1)·(odd). Since every prime of D₀ is split, v₂(T(D)) = (Σ_{p|D₀} v₂(v_p(D) + 1)) − 1. Notice ω(D₀) ≥ 2 (a single non-principal prime cannot be ≡ 11 or 59 mod 60). Hence T(D) ≡ 2 (mod 4) iff ω(D₀) = 2 and both primes have v_p(D) ≡ 1 (mod 4) — in which case, since D₀ ≡ 11, 59 (mod 60) and one prime is non-principal split, the product of two primes in {±7, ±17} vs {1, 11, 49, 59} forces the second prime to be non-principal split too (the four narrow classes form (ℤ/2ℤ)²). Otherwise v₂(T(D)) ≥ 2, so T(D) ≡ 0 (mod 4).
3. *Every prime of D₀ is principal split:* For every p | D₀, R_loc(p^e) = e + 1 and S_χ(p^e) = (e + 1)χ(𝔭)^e have the same factor (e + 1); for every q ∤ D₀ (e = 2b even), R_loc(q^{2b}) ∈ {1, 2b + 1} is odd and S_χ(q^{2b}) is an odd multiple of a 4th root of unity. Since T(D) ∈ ℤ, both R(D) and ½S_χ(D) (resp. (1/(2i))S_χ(D)) are integers with the exact same 2-adic valuation v = (Σ_{p|D₀} v₂(v_p(D) + 1)) − 1. Because we excluded ω(D₀) = 1 with v_p(D) ≡ 1 (mod 4), we have v ≥ 1 in all remaining cases:
   - if v = 1 (i.e. ω(D₀) = 1 with v_p(D) ≡ 3 mod 4, or ω(D₀) = 2 with v_p(D) ≡ v_q(D) ≡ 1 mod 4), both terms are ≡ 2 (mod 4), so their sum/difference T(D) ≡ 2 ± 2 ≡ 0 (mod 4);
   - if v ≥ 2, both terms are ≡ 0 (mod 4), so T(D) ≡ 0 (mod 4). ∎

---

## 5. Complete mod-4 classification and congruence families

**Theorem 246 (proved, given Theorem 263 of v244 (= Observation M98) and Lemmas P312, P313; tested directly, without Observation M98, for all n ≤ 30 000, 60 001 values, 0 mismatches).** Let D = 60n − 1 (c(n) = c(ψ₀; n), n ≥ 1; also c(f₀; n) for odd n) or D = 60n + 11 (c(n) = c(ψ₁; n), n ≥ 0; also c(f₁; n) for even n). Write D = D₀f² with D₀ squarefree. Then:

1. c(n) is odd if and only if D₀ = p is prime (necessarily p ≡ 11, 59 mod 60) and v_p(D) ≡ 1 (mod 4).
2. In every other case c(n) is even, and:
   - **c(n) ≡ 2 (mod 4)** if and only if D₀ = pq (two distinct primes) with v_p(D) ≡ v_q(D) ≡ 1 (mod 4), and either
     - p, q ≡ ±7, ±17 (mod 60) with (p/q) = +1, or
     - p, q ≢ ±7, ±17 (mod 60) with (p/q) = −1.
   - **c(n) ≡ 0 (mod 4)** in all other even cases.

*Proof.* Part 1 is Lemma P312 (c). For Part 2, by Observation M98, c(n) ≡ H(D) + T(D) (mod 4), where T(D) is determined modulo 4 by Lemma P313 (d). It remains to determine H(D₀f²) (mod 4).

By the classical Hurwitz–Dirichlet formula for odd D = D₀f² (D₀ ≡ 3 mod 4 squarefree, D₀ > 3):

    H(D₀f²) = h(−D₀) · ∏_{q^a ‖ f} F(q^a),    F(q^a) = 1 + Σ_{k=1}^{a} q^{k−1}(q − (−D₀/q)).

- If q ∤ D₀, then (−D₀/q) = ±1, so q − (−D₀/q) is even and F(q^a) is always odd.
- If q | D₀, then (−D₀/q) = 0, so F(q^a) = 1 + q + … + q^a, where v_q(D) = 2a + 1.
  - If q ≡ 3 (mod 4) and a is odd (v_q(D) ≡ 3 mod 4), then 1 + q ≡ 0 (mod 4) divides F(q^a), so F(q^a) ≡ 0 (mod 4).
  - If q ≡ 1 (mod 4) and a is odd (v_q(D) ≡ 3 mod 4), then F(q^a) ≡ a + 1 ≡ 0 (mod 2) is even.
  - If a is even (v_q(D) ≡ 1 mod 4), then F(q^a) is odd.

By Gauss's genus theory, 2^{ω(D₀)−1} | h(−D₀):
- **ω(D₀) ≥ 3:** 4 | h(−D₀), so H(D) ≡ 0 (mod 4), and T(D) ≡ 0 (mod 4) by Lemma P313 (d); hence c(n) ≡ 0 (mod 4).
- **ω(D₀) = 1 (D₀ = p ≡ 11, 59 mod 60, v_p(D) ≡ 3 mod 4):** Since p ≡ 3 (mod 4), F(p^a) ≡ 0 (mod 4), so H(D) ≡ 0 (mod 4), and T(D) ≡ 0 (mod 4) by Lemma P313 (d); hence c(n) ≡ 0 (mod 4).
- **ω(D₀) = 2 (D₀ = pq):** Since D₀ ≡ 3 (mod 4), exactly one of p, q is ≡ 1 (mod 4) and the other is ≡ 3 (mod 4), so (p/q) = (q/p) by quadratic reciprocity. Since (15/D₀) = +1 and D₀ ≡ 11, 59 (mod 60), either both p, q are inert, or both are principal split, or both are non-principal split (≡ ±7, ±17 mod 60).
  - If v_p(D) ≡ 3 (mod 4) or v_q(D) ≡ 3 (mod 4): 2 | h(−pq) and 2 | F(p^{a_p})F(q^{a_q}), so H(D) ≡ 0 (mod 4), and T(D) ≡ 0 (mod 4) by Lemma P313 (d); hence c(n) ≡ 0 (mod 4).
  - If v_p(D) ≡ v_q(D) ≡ 1 (mod 4): all F(q^a) are odd, so H(D) ≡ h(−pq) (mod 4). By Rédei's theorem (1934) for the 4-rank of Cl(−pq) with p ≡ 1 (mod 4), q ≡ 3 (mod 4): h(−pq) ≡ 0 (mod 4) if (p/q) = +1, and h(−pq) ≡ 2 (mod 4) if (p/q) = −1. Combining with Lemma P313 (d):
    - *p, q ≡ ±7, ±17 (mod 60):* T(D) ≡ 2 (mod 4), so H(D) + T(D) ≡ 0 (mod 4) if (p/q) = −1 and ≡ 2 (mod 4) if (p/q) = +1.
    - *p, q ≢ ±7, ±17 (mod 60):* T(D) ≡ 0 (mod 4), so H(D) + T(D) ≡ 0 (mod 4) if (p/q) = +1 and ≡ 2 (mod 4) if (p/q) = −1. ∎

**Corollary 100 (proved, given Theorem 246; tested directly for all n ≤ 30 000, 0 mismatches).** Let D(n) = 60n − 1 (for ψ₀, and f₀ at odd n) or 60n + 11 (for ψ₁, and f₁ at even n), and p ≥ 7 prime.

(a) *(Original pattern of `docs/related-arithmetic.md` §4.)* If p ≡ ±7, ±17 (mod 60), p ‖ D(n), and (D(n)/p | p) = −1, then c(n) ≡ 0 (mod 4).

(b) *(New family, with no further condition — 10 residue classes mod 60.)* If p ≡ 1, 13, 19, 23, 29, 31, 37, 41, 47, 49 (mod 60), p ‖ D(n), and **(D(n)/p | p) = +1**, then c(n) ≡ 0 (mod 4).

(c) *(Remaining 2 residue classes mod 60.)* If p ≡ 11, 59 (mod 60), p ‖ D(n), D(n)/p is not a square, and **(D(n)/p | p) = +1**, then c(n) ≡ 0 (mod 4).

(d) *(Vanishing for cubes and for three or more primes, for all classes.)* If ω(D₀(n)) ≥ 3, or if v_p(D(n)) ≡ 3 (mod 4) for any prime p, then c(n) ≡ 0 (mod 4).

*Proof.* When p ‖ D(n) and D(n)/p ≠ □, we have ω(D₀) ≥ 2. If ω(D₀) ≥ 3 then c(n) ≡ 0 (mod 4) by Theorem 246. If ω(D₀) = 2 with D₀ = pq, then D(n)/p = q·m² (p ∤ m), so (D(n)/p | p) = (q/p) = (p/q), and Theorem 246 gives c(n) ≡ 0 (mod 4) in (a), (b), (c). In (a) and (b), D(n)/p = □ is impossible modulo 60 because p ≢ 11, 59 (mod 60) whereas m² ≡ 1, 49 (mod 60) for gcd(m, 60) = 1. Part (d) is immediate from Theorem 246. ∎

*Why `related-arithmetic.md` §4 missed (b)–(c).* The script `psi_star/arith/mod4.py` only scanned the non-residue condition `(D(n)/p | p) = −1` (which succeeds on `p ≡ ±7, ±17` and fails with `v₂ = 1` on the other 12 classes, precisely because `c(n) ≡ 2 mod 4` there when D₀ = pq) and ran its residue-cofactor control only on `p = 7` (where `(D/p | p) = +1` gives `0` and `2 mod 4`). Flipping the Legendre symbol to `+1` on the other 12 residue classes immediately yields the complementary family (b)–(c), covering all 16 coprime classes mod 60.

---

## 6. Numerics

`psi_star/v235/mod4_hurwitz.py` (6.7 seconds; `sympy`). Output in `psi_star/v235/run_log.txt`. All 6 checks passed with 0 mismatches:

| check | statement tested | range | result |
|---|---|---|---|
| 1 | f₀(2m+1) = ψ₀(2m+1), f₁(2m) = ψ₁(2m) exact in ℤ | n < 1000 | 0 mismatches |
| 2 | Lemma P311 (a): modular halves ≡ (q)∞ J_{2,10} θ₄, (q)∞ J_{4,10} θ₄ (mod 4) | m < 500 | 0 mismatches |
| 3 | Lemma P311 (b): exact 5a² − 6b² Hecke–Rogers for θ₄(F₀ − 1), θ₄F₁ | m < 500 | 0 mismatches |
| 4 | Lemma P312: sign rule mod 30; exact −F₃(1,1;q), F₁(1,1;q) and R₀, R₁ | n < 2000 | 0 mismatches |
| 5 | Observation M98: (M0) and (M1) via exact Hurwitz class numbers | n < 10 000 (19 999 values) | 0 mismatches |
| 6 | Theorem 246 & Corollary 100: full even classification + all 4 families | n ≤ 30 000 (60 001 values) | 0 mismatches (15 119 + 27 736 + 5 356 + 249 hits) |

**What did not work (during exploration):**

| what was tried | outcome | what it means |
|---|---|---|
| matching ψ₀(2m) mod 4 to q(q)∞ J_{2,10} ψ(q²) or 15y² − x² | failed (39 nonzero mismatches) | the mock half θ₄(F₀ − 1) lives over 5a² − 6b² (discriminant 120), not 15y² − x² |
| matching the Kronecker–Hurwitz Lambert series for H(8m+7) in ℤ to F₀(m) | impossible in ℤ (pole at q = −1 gives e^{π√(15m/2)} vs e^{π√(2m/15)}) | the bridge to H(D) holds modulo 4 only, not as an exact ℤ identity |
| checking χ₀, χ₁ for analogous mod-4 congruences | χ₀(q) ≡ φ₀(q) (mod 2) is not sparse mod 2 | no analogous sparse parity/mod-4 pattern for χ₀, χ₁ |
| testing the sign twists ψ₀\*, ψ₁\* (z = −1) | keeps parity, destroys mod-4 structure (`related-arithmetic.md` §4) | (M0)–(M1) are specific to Ramanujan's z = 1 functions |

---

## 7. Open

1. **Prove Observation M98 ((M0) and (M1)).** Done in `docs/addendum-v244.md` (Theorem 263, 20 Dec 2026), by the unified route below: Bailey pairs for θ₄ψ₀, θ₄ψ₁ and the holomorphic projection of θ₄(15τ)ℋ̂(τ). The two routes as first written:
   - *Modular halves (n = 2m + 1 for ψ₀, n = 2m for ψ₁):* prove the mod-2 congruence between the explicit weight-3/2 holomorphic modular form ½((q; q)∞ J_{2,10}(q) θ₄(0, q) − H₅₉(q)) and the weight-1 dihedral Maass form ½(R₀ − F₃(1, 1))|_{n=2m+1} (and similarly for ψ₁).
   - *Mock halves (or unified):* adapt the Chen–Garvan (2022) / Chen–Chen (*Ramanujan J.*) Bailey-pair and Hecke–Rogers framework from the exact 5a² − 6b² sums of Lemma P311 (b) and the proved Kronecker–Hurwitz congruence (q; q)∞³ Σ_{m≥0} H(8m + 7) q^{m+1} ≡ Σ_{j≥0} q^{(2j+1)(j+1)}/(1 + q^{2j+1}) (mod 4).
2. **Independent second-instance review** of Lemmas P311–P313, Observation M98, Theorem 246, and Corollary 100. Done on 18 Dec 2026 (`psi_star/v235/check_v235.py`; note on line 5); the proof of Observation M98 in v244 was checked on 20 Dec (`psi_star/v244/check_v244.py`).

## Scripts

`psi_star/v235/`: `mod4_hurwitz.py` (6.7 seconds; `sympy`) with `run_log.txt` (6 checks, all passed) and `README.md`.
