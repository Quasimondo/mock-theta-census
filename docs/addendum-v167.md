# Mock theta search: addendum v167 (the fifth-order mock theta functions at q = −1 by elementary means: f₁/f₀ → −φ and |f₀| ≥ c·t^{1/2}e^{π²/(60t)}; with v166 this proves the exponent 1/60 and the leading constant, one of ±2, ±2φ, ±2φ², ±2/φ, for each of the twelve census functions of the classes (1, 1, 2) and (1, −1, 2), among them d259/f₀ → 3 + √5)

Session of 7 Dec 2026 (Claude Fable 5.2 with Mario Klingemann). After `addendum-v166.md`. Task: the hypothesis (H) of Corollary 33 of v166 (open item 2 there).

**Independent check** (Claude Opus, 7 Dec 2026, `psi_star/v165/check_v165_168.py`, one script for v165 to v168, own code from the texts; nothing from `cells.py`, `ratio.py`, `shifted.py`, `limits.py`, `evenroots.py`; 6 minutes). **Lemma P161** (c) at t = 0.01 for p < 100. **Theorem 159**: f₁/f₀ = −1.62127, −1.61965, −1.61884 at t = 0.01, 0.005, 0.0025, extrapolated −1.61803 = −φ; f₀ < 0; |f₀|·t^{1/2}e^{−π²/(60t)} = 0.932 at all three. **Corollary 34**: the twelve census functions from their double sums (ids checked in `census2/cands2.json`), F/f₀ extrapolated with two Richardson steps, agree with 2(−1)^r λ(e − 2) and 2(−1)^{k₀−1} λ(e + 2) to 2·10⁻⁴. The proofs were read: P161 (b) (∫₀^t f ≤ t·log(2e/t)), (c), (d), (e); Theorem 159 (the window, K bounding −h″ near u*, the limits of the two intervals, and x*(φ − x*) + φ(2 − φ − x*) = 0); Corollary 34 (the recursion for λ, the twelve signs). No gap.

**Stress test (round 21)** (Gemini Neon (high), 11 Dec 2026; `docs/psi-star-stress-test-v21_neon.md`, standalone script `psi_star/v175/stress_v21_neon.py`): nothing violated, no gap in any proof. **Lemma P161** (a)–(e) (`a_{2p+1}/a_{2p}` to `< 10⁻⁴⁵`, bounds and tail at `t = 0.01`), **Theorem 159** (`f₁/f₀ → −1.618034`, `|f₀| t^{1/2} e^{−π²/(60t)} ≈ 0.932`), and **Corollary 34** across all 12 census functions (`t = 0.01, 0.005, 0.0025`, max extrapolated error `7.64·10⁻⁴`) confirmed.

Labels: **proved** (a complete argument is written here), **proved, given …**, **verified** (numerically, no proof), **classical** (from memory, not looked up).

Notation of v166: Φ(e) = Σ_n T_n(e), T_n(e) = q^{n²+en/2}/(−q)_n, f₀ = Φ(0), f₁ = Φ(2); 𝔉_B(2r − 1, e), 𝔉_A(2k₀ − 1, e); q = −e^{−t}, 0 < t ≤ 1; h(u) = −u² + (π²/6 − Li₂(e^{−2u}))/4; φ = (1 + √5)/2. Here also a_n = |T_n(0)|, x_n = e^{−nt}, u* = (log φ)/2, x* = e^{−u*} = φ^{−1/2} = 0.78615, R(y) = y²/(1 − y), R* = R(x*) = 2.89005.

---

## 0. Summary

1. **Lemma P161 (proved; §1).** At q = −e^{−t}: (a) T_n(e) = (−1)^{n(1+e/2)}·a_n·x_n^{e/2}; so f₀ = Σ (−1)^n a_n and f₁ = Σ a_n x_n > 0. (b) (t/2e)^{1/2}·e^{h(nt)/t} ≤ a_n ≤ (4/t)·e^{h(nt)/t}. (c) a_{2p+1}/a_{2p} = e^t·R(x_{2p+1}). (d) h″ ≤ −2, so h(u) ≤ π²/60 − (u − u*)². (e) The terms with |nt − u*| > ε add up to at most (8/(εt))·e^{(π²/60 − ε²)/t}.
2. **Theorem 159 (proved, given Lemma P161 and Lemma P160 (c) of v166; §2).** At q = −e^{−t}, t → 0: (i) f₁/f₀ → −φ. (ii) f₀ < 0 for small t, and c·t^{1/2}·e^{π²/(60t)} ≤ |f₀| ≤ (13/t²)·e^{π²/(60t)}.
3. **Corollary 34 (proved, given Theorems 157, 158 of v166 and Theorem 159; §3).** (i) d259/f₀ → 3 + √5, and (d259 − 2f₀ + 2f₁)/(t·f₀) → 6φ + 4. (ii) With λ(e) = lim Φ(e)/f₀ (λ(−2) = −φ², λ(0) = 1, λ(2) = −φ, λ(4) = 1/φ, λ(6) = −1):

       𝔉_B(2r − 1, e)/f₀ → 2·(−1)^r·λ(e − 2)   (r ≥ 1, e ≥ 0),        𝔉_A(2k₀ − 1, e)/f₀ → 2·(−1)^{k₀−1}·λ(e + 2)   (e ≥ 0).

   For the census: d259, d287, d316 → 2φ², −2, 2φ; d346, d376, d404 → −2φ², 2, −2φ; d61, d81, d101 → −2φ, 2/φ, −2; d124, d147, d170 → 2φ, −2/φ, 2. (iii) t·log|𝔉| → π²/60 for these twelve functions. In the normalisation of the census this is the exponent 1/60 at q = −1.

So Observation M42 (d) of v164 and Observation M43 of v165 are proved, and the hypothesis (H) of Corollary 33 of v166 holds.

Numerical side (`psi_star/v167/limits.py`): f₁/f₀ = −1.62127, −1.61965, −1.61884 at t = 0.01, 0.005, 0.0025, extrapolated −1.61803 = −φ. The twelve ratios 𝔉/f₀, extrapolated from the same three values of t, agree with the limits to between 10⁻⁵ and 8·10⁻⁴.

---

## 1. The terms of f₀ at q = −1

**Lemma P161 (proved).** The statements of §0 item 1; in (e), 0 < ε ≤ ½.

*Proof.* (a) (−q)_n = Π_{j≤n}(1 + (−1)^j e^{−jt}) > 0, and q^{n²+en/2} = (−1)^{n²+en/2}e^{−(n²+en/2)t} with n² ≡ n mod 2.

(b) The upper bound is Lemma P160 (c) of v166. For the lower bound, with f(s) = −log(1 − e^{−s}) and g(s) = log(1 + e^{−s}) as there: Σ_{j odd ≤ n} f(jt) ≥ (1/2t)∫_t^{nt} f, and ∫₀^t f ≤ ∫₀^t −log(s/2)ds = t·log(2e/t); Σ_{j even ≤ n} g(jt) ≤ (1/2t)∫₀^{nt} g. So log(1/(−q)_n) ≥ (1/2t)∫₀^{nt}(f − g) − ½·log(2e/t).

(c) a_{2p+1}/a_{2p} = e^{−(4p+1)t}/(1 − e^{−(2p+1)t}).

(d) h′(u) = −2u − ½·log(1 − e^{−2u}), h″(u) = −2 − e^{−2u}/(1 − e^{−2u}), and h′(u*) = 0, h(u*) = π²/60 (v166).

(e) By (b) and (d), a_n ≤ (4/t)·e^{π²/(60t)}·e^{−(nt−u*)²/t}. The k-th n on either side has |nt − u*| ≥ ε + kt, so e^{−(nt−u*)²/t} ≤ e^{−ε²/t}·e^{−2εk}, and 2/(1 − e^{−2ε}) ≤ 2/ε. ∎

---

## 2. f₀ and f₁

**Theorem 159 (proved, given Lemma P161 and Lemma P160 (c) of v166).** The statement of §0 item 2.

*Proof.* Let 0 < η < (R* − 1)/2. Choose ε in (0, u*/2) with e^ε ≤ 1 + η and |e^s·R(x*e^{s′}) − R*| ≤ η for |s|, |s′| ≤ ε. Let t ≤ ε/4 and 𝒫 = {p ≥ 0 : |2pt − u*| ≤ ε − t}; for p in 𝒫 both n = 2p and n = 2p + 1 have |nt − u*| ≤ ε. Put E = Σ_{p∈𝒫} a_{2p} and O = Σ_{p∈𝒫} a_{2p+1}. By Lemma P161 (c), |O − R*·E| ≤ η·E.

Every n outside these pairs has |nt − u*| > ε − 2t ≥ ε/2. So, by (a) and (e),

    f₀ = E − O + ρ₀,        f₁ = Σ_{p∈𝒫}(a_{2p}x_{2p} + a_{2p+1}x_{2p+1}) + ρ₁,        |ρ₀|, |ρ₁| ≤ S = (16/(εt))·e^{(π²/60 − ε²/4)/t},

and the sum in f₁ lies between x*e^{−ε}(E + O) and x*e^{ε}(E + O). There is p* with |2p*t − u*| ≤ t, and p* is in 𝒫. With K = 1 + x*/(2(1 − x*)), h(u) ≥ π²/60 − K(u − u*)² for |u − u*| ≤ u*/2, so by (b) E ≥ a_{2p*} ≥ (t/2e)^{1/2}e^{−K}·e^{π²/(60t)}. Hence S/E ≤ C·t^{−3/2}e^{−ε²/(4t)} → 0.

So f₀/E lies in [1 − R* − η − S/E, 1 − R* + η + S/E] and f₁/E in [x*e^{−ε}(1 + R* − η), x*e^{ε}(1 + R* + η) + S/E]. Since R* − 1 − η > (R* − 1)/2, f₀/E ≤ −(R* − 1)/4 for small t; with the bound for E this is the lower bound in (ii), and the upper bound is Σ|T_n(0)| ≤ (13/t²)e^{π²/(60t)} from the proof of Theorem 158. All limit points of f₁/f₀ lie between the extreme quotients of the two intervals, and for η → 0 these tend to x*(1 + R*)/(1 − R*) = x*(1 − x* + x*²)/(1 − x* − x*²). With x*² = φ − 1 this is x*(φ − x*)/(2 − φ − x*), and x*(φ − x*) + φ(2 − φ − x*) = −x*² + 2φ − φ² = 0. So the limit is −φ. ∎

*Remarks.* 1. The mechanism: at q = −1 the terms of f₀ alternate, but an odd term is R* = 2.89 times its even neighbour at the maximum, which sits at e^{−2nt} = 1/φ. f₀ is (1 − R*) times the sum of the even terms, f₁ is x*(1 + R*) times it.

2. The true size is |f₀| ∼ 0.93·t^{−1/2}e^{π²/(60t)} (v164; here |f₀|·t^{1/2}e^{−π²/(60t)} = 0.932, 0.932, 0.932 at the three values of t). The bounds of (ii) lose a power of t on each side; a sharp constant needs the second-order term of log a_n, which was not done.

3. The asymptotics of f₀, f₁ at roots of unity should be classical, through the mock theta conjectures (**classical**, from memory; not looked up). The proof here uses only the series.

---

## 3. The twelve functions

**Corollary 34 (proved, given Theorems 157, 158 of v166 and Theorem 159).** The statement of §0 item 3.

*Proof.* Φ(e) + Φ(e + 2) = 2 + q^{1+e/2}Φ(e + 4) (Lemma P156) and Theorem 159 give, since 1/f₀ → 0, λ(e + 4) = (−1)^{1+e/2}(λ(e) + λ(e + 2)) and, read downwards, λ(e) = (−1)^{1+e/2}λ(e + 4) − λ(e + 2). From λ(0) = 1, λ(2) = −φ: λ(4) = −(1 − φ) = 1/φ, λ(6) = −φ + 1/φ = −1, λ(−2) = λ(2) − λ(0) = −φ². In particular Φ(e)/f₀ is bounded near q = −1 for every even e.

(i) Theorem 159 is the hypothesis (H) of Corollary 33 of v166, with a = ½. So d259/f₀ = 2 − 2ρ + (4 − 6ρ)t + O(t²) with ρ = f₁/f₀ → −φ.

(ii) Take J = 9 in Theorem 158. The errors are O(t^{3}e^{π²/(60t)}) and O(t^{2}e^{π²/(60t)}), which is O(t^{3/2})·|f₀| by Theorem 159 (ii). The terms with 2 ≤ j ≤ 9 contain (−q)_{j−1} = O(t) and a function Φ(e ∓ 2j), or Φ(e + 2j) minus k₀ terms T_n with |T_n| ≤ (2/t)^n; divided by f₀ they are O(t). The first sum in the formula for 𝔉_A has k₀ terms, each at most (2/t)^n·(9/t) by Lemma P160 (a) of v166; divided by f₀ it tends to 0. What is left is the term j = 1: −2q^{1−r}Φ(e − 2) for 𝔉_B and 2q^{1−k₀}Φ(e + 2), up to k₀ terms T_n, for 𝔉_A.

(iii) The limits in (ii) are not 0 for the twelve functions, and t·log|f₀| → π²/60 by Theorem 159 (ii). ∎

Numerics (`limits.py`; 𝔉/f₀):

| function | t = 0.01 | 0.005 | 0.0025 | extrapolated | limit |
| --- | --- | --- | --- | --- | --- |
| d259 = 𝔉_B(1, 0) | 5.39523 | 5.31138 | 5.27280 | 5.23646 | 2φ² = 5.23607 |
| d287 = 𝔉_B(1, 2) | −2.01252 | −2.00622 | −2.00310 | −2.00000 | −2 |
| d316 = 𝔉_B(1, 4) | 3.33548 | 3.28353 | 3.25931 | 3.23627 | 2φ = 3.23607 |
| d346 = 𝔉_B(3, 0) | −5.52649 | −5.37312 | −5.30284 | −5.23683 | −2φ² |
| d376 = 𝔉_B(3, 2) | 2.15268 | 2.07207 | 2.03512 | 2.00039 | 2 |
| d404 = 𝔉_B(3, 4) | −3.41671 | −3.32173 | −3.27789 | −3.23648 | −2φ |
| d61 = 𝔉_A(1, 0) | −3.29704 | −3.26600 | −3.25090 | −3.23608 | −2φ |
| d81 = 𝔉_A(1, 2) | 1.29232 | 1.26364 | 1.24972 | 1.23608 | 2/φ = 1.23607 |
| d101 = 𝔉_A(1, 4) | −2.06215 | −2.03052 | −2.01513 | −2.00001 | −2 |
| d124 = 𝔉_A(3, 0) | 3.30469 | 3.26983 | 3.25281 | 3.23608 | 2φ |
| d147 = 𝔉_A(3, 2) | −1.26305 | −1.24943 | −1.24272 | −1.23607 | −2/φ |
| d170 = 𝔉_A(3, 4) | 2.06670 | 2.03284 | 2.01630 | 2.00001 | 2 |

(extrapolation: two Richardson steps, assuming an expansion in powers of t).

*Remarks.* 1. The constants are those of the term j = 1. The next terms give the corrections in t, as in Corollary 33 of v166 for d259.

2. **What did not work:** nothing was tried that failed. A first comparison with a linear extrapolation gave differences up to 3.5·10⁻³ (d346); with the second step they are below 8·10⁻⁴.

---

## 4. Open

1. A check of this addendum by the second instance.
2. The same at the other roots of even order is done in v168 (Theorems 160, 161, Corollary 35): the maximum of the terms is e^{π²/(15N²t)} at a root of order N, and the limits are finite sums Λ_e(ζ).
3. The sharp constant in |f₀| ∼ C·t^{−1/2}e^{π²/(60t)}, and the literature on f₀, f₁ at roots of unity.
4. The class of d1151 and the fourth class without saddle volume by the same method.

## Scripts

`psi_star/v167/limits.py` with `run_log.txt` (10 seconds; python-flint, mpmath; reads `census2/cands2.json`, writes nothing); `psi_star/v167/README.md`.
