# Stress test, round 26b: the Bringmann–Lovejoy–Rolen block (v251 Theorem 278, v271, M11–M14, v128)

24 Dec 2026. **Tester: Claude Opus 5.5**, the session that ran rounds 15–26a. Brief: `docs/psi-star-stress-test-brief-v26b.md`. Scripts: `psi_star/stress26b/` (README there). Output: `psi_star/stress26b/run_log.txt`. Branch: `stress-test-v26b`.

**Own code.** Nothing from `psi_star/v94` … `v141`, `v154`, `v251`, `v271` (including their check scripts) or `psi_star/stress25b` was imported, copied or opened. No earlier stress code was reused.

**Tools.** python-flint (fmpz_poly, nmod_poly), sympy (primes only).

## Summary

- **Nothing is violated.** All of Priority 1 was done, apart from M13 (k = 4, 5) at the full Q¹²⁰⁰, which was run only to Q³⁰⁰ (see below). Of Priority 2, v128 was done; M17, M23, M24 and M27 were not. Priority 3 was not done.
- **v251 Theorem 278**, all four families F₁, F₃, F₂, F₄:
  - 240 cases for k ≤ 4 (all ℓ, M ≤ 6), and 240 more for k = 5 and k ≤ 4 with M ≤ 4.
  - In every case each inner j-sum numerator is exactly divisible by (q)_c, and the congruence holds modulo (q)_M resp. (q²; q²)_M.
  - The truncated lattice values were built from their definitions: 2u^{(L)}_{−κ} from v154 Corollary 29 truncated, 2V^{(L)}_{−κ} from σ\*, σ and the recurrence. Theorems 276 (1) and 277 (1) hold for κ < 12, M < 8.
  - Two controls with the wrong factor 2 (F₁ compared with 2F₁; 2·rule(F₄) against F₄) fail in all 12 cases each.
- **v271, beyond the text's ranges:**
  - Lemma P366, (1.3) of BLR against a direct count of the Gordon-type partitions: 208 cases, k = 2 … 6, n ≤ 5 (text: k ≤ 4, n ≤ 3).
  - Lemma P367: 4491 (K, i, i′, L, P) cases, K ≤ 5, L ≤ 10 (text: K ≤ 3, L ≤ 7).
  - Corollary 138: 1602 cases, 674 non-zero, k ≤ 6, n ≤ 4 (text: k ≤ 5, n ≤ 3).
  - Observation M112 (a): 1632 cases, ν ≤ 4, L ≤ 14 (text: ν ≤ 3, L ≤ 7). M112 (b): 1472 cases.
  - Observation M113 (a): 1350 cases, k ≤ 6, L ≤ 14. M113 (b) together with Lemma P368: 1565 cases, 772 non-zero, s, κ ≤ 12.
  - No failure anywhere.
- **Observations M11, M13 (the rule of v101 against the negative cone sums), M12, M14:**
  - **M11** (k = 2, 3; F₁ and F₃; all ℓ; 10 identities) holds **to Q¹²⁰⁰** modulo a 62-bit prime, and to Q⁴⁰⁰ modulo two.
  - **M13** (k = 4, 5; 18 identities) holds to Q³⁰⁰ modulo one prime and to Q¹⁵⁰ modulo two. That is the text's range only; Q¹²⁰⁰ for k = 5 is several hours here.
  - **M12** holds exactly in ℤ to q¹²⁰⁰.
  - **M14** (the eight theta series of modulus 35) holds to Q¹²⁰⁰ modulo two primes. The control (the first entry without its second theta series) fails.
- **v128 Lemma P104:** the closed forms of φ_{2j+3} and ψ_m satisfy their defining equations 𝒯₁φ = x^{−j}(1 + x^{2j+3})/(1 + x) and 𝒯₂ψ = x^{1−m}(1 − q^m x^{2m})/(1 − qx²) exactly for j ≤ 30, m ≤ 30 (the 6 Dec check: j ≤ 7, m ≤ 8). A control with one power of q changed fails.

## Table

| # | item | test | label |
|---|---|---|---|
| 1 | v251 Theorem 278 (F₁ … F₄) | exact, k ≤ 4 (M ≤ 6), k = 5 (M ≤ 4) | **holds** |
| 2 | v251 Theorems 276 (1), 277 (1) | exact, κ < 12, M < 8 | **holds** |
| 3 | v271 Lemma P366 | against a partition count, k ≤ 6, n ≤ 5 | **holds** |
| 4 | v271 Lemma P367 | K ≤ 5, L ≤ 10 | **holds** |
| 5 | v271 Corollary 138 | k ≤ 6, n ≤ 4 | **holds** |
| 6 | v271 Observation M112 (a), (b) | Bressoud paths, ν ≤ 4, L ≤ 14 | **holds** |
| 7 | v271 Observation M113 (a), (b), Lemma P368 | k ≤ 6, L ≤ 14; s, κ ≤ 12 | **holds** |
| 8 | v101 Observation M11 | to Q¹²⁰⁰ mod p | **holds** |
| 9 | v102 Observation M13 | to Q³⁰⁰ mod p (text: Q³⁰⁰) | **holds** |
| 10 | v101 Observation M12 | exact to q¹²⁰⁰ | **holds** |
| 11 | v103 Observation M14 | to Q¹²⁰⁰ mod two primes | **holds** |
| 12 | v128 Lemma P104 | j, m ≤ 30 | **holds** |
| 13 | M17, M23, M24, M27; v100 | — | **could not test** (not run) |

## Details

**Theorem 278** (`p1_thm278.py`). Laurent polynomials in q over ℤ.
- H_n(k, ℓ; b; q) is taken from (1.1) of BLR (as in v101 §1), with [A; B] = 0 unless 0 ≤ B ≤ A.
- F_j^{(M)}(k, ℓ; q^{−1}) and the four truncated rules are taken as written in v251 §4. The rules are evaluated with 2u^{(M+c)}_{j−c} resp. 2V^{(M+c)}, and e₀, e₀′ as in v101 §1.
- Divisibility by (q)_c is tested by exact division, the congruences by exact division by (q)_M resp. (q²; q²)_M.

**v271** (`p1_v271.py`, `p1_v271b.py`).
- G_{K,i,i′;L} is counted by a transfer over the part sizes with the state f_j, by size and number of parts.
- Bressoud's paths are counted by a transfer over x with the state (height, last step NE), by number of horizontal steps and peaks.
- X^{(k)}_L(r, s) is from v143 §0; T_ℓ[s, κ] from v143 §0; F̃_{s,b}(L) and F_{s,b}(L, M) from Berkovich–Paule (3.3)–(3.7), (3.14) as quoted in v271 §3a (with n_ν ≥ −1).
- In Corollary 138 the parity condition ρ ≡ κ + 1 (mod 2) is automatic: X_s(ℓ, ρ)X̃_κ(1, ρ) vanishes otherwise. So the control "ρ ≡ κ" of the 23 Dec check can only produce zeros. It is not a sharp control, and I did not repeat it.

**M11, M13** (`p1_M11.py`).
- *Cone side:* the points X = 2pn + α, Y = 2p′ν + β with |X| ≤ |Y| (weight ½ on the diagonal), exponent Q(a) − Q(r). The enumeration bounds were checked against a plain box count for exponents ≤ 60, for k = 2 … 5, both α, all β.
- *Rule side:* the lattice values are 2u₀ and 2u₋₁ from v154 Corollary 29 (the series Σ_l (Q)_l Q^{l+1}H_{κ+l}(1; Q), with the Galois numbers H_n(1; Q) by their recurrence), then the three-term relation downwards. 2u₀ agrees with (Q;Q)_∞Σ_{a,b≥1}Q^{ab}/(Q;Q)_{a+b−1}.
- A tuple is used if e₀ + min_j(exponent of the j-sum) ≤ N. The largest n_{k−1} needed is 48–50 at N = 1200 (k = 2, 3) and 24–26 at N = 300 (k = 4, 5).

**M14** (`p1_M14.py`). The split of v103 §1 (a_κ, b_κ by x_{κ+2} = Q^{κ+2}x_κ + Qx_{κ+1}) is inserted into the same rule. All eight entries agree with f(a) = Σ_s(−1)^sQ^{(35s²+as)/2}, with the shifts of the table, to Q¹²⁰⁰.

**My slip.** The first version of `p1_M11.py` computed all series to Q^N only. A term Q^{−d}·(series known to Q^N) is then known only to Q^{N−d}, and the rule has such terms with d up to about N. All 28 identities then failed beyond about 0.6 N, with large coefficients. With a working precision of N + d_max, every identity holds. The cone side was right from the start.

## Readings

- **v251 §4, the proof of Theorem 278** (c ≥ m, the q-binomial theorem in the inner sum, (q)_{M+c} = (q)_M(q)_c[M + c; M]): read; it is what the computation confirms.
- **v271 §1, Lemma P366:** the exponent identity redone by hand; right.
- **v271 Observation M112 (b), a precision about its last sentence.** "With both ends above the axis (b) fails in the cases where a summand with n_ν = −1 occurs." In my range it fails only in such cases (4 of 368 pairs (ν, s, b, L) with s, b < ν). It does not fail in all of them: 166 cases with a non-zero summand with n_ν = −1 still agree. Read as "only where", the sentence is right.

## Not tested

- **M13** to Q¹²⁰⁰ (k = 4, 5): only to Q³⁰⁰ here (the text's range), because of the run time of my implementation (k = 5 at N = 1200 would take several hours).
- **Priority 2:** M24 (v119), M23 (v116), M17 (v109), M27 (v136): not run; they need U, V of v117–v119.
- **Priority 3:** the v100 search in a wider space.
